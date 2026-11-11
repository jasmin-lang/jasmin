open Utils
open Prog
open Glob_options

let preprocess pd msfsize asmOp p =
  let p =
    p |> Subst.remove_params |> Insert_copy_and_fix_length.doit pd msfsize asmOp
  in
  Typing.check_prog pd msfsize asmOp p;
  p

(* -------------------------------------------------------------------- *)

let parse_jasmin_path s =
  s |> String.split_on_char ':' |> List.map (String.split ~by:"=")

let get_jasminpath () =
  match Sys.getenv "JASMINPATH" with
  | exception Not_found -> []
  | path ->
  try parse_jasmin_path path with
  | Not_found ->
  warning Always Location.i_dummy "ill-formed value for the JASMINPATH environment variable";
  []

let parse_file arch_info ?(idirs=[]) fname =
  let idirs = idirs @ get_jasminpath () in
  let env = List.fold_left Pretyping.Env.add_from Pretyping.Env.empty idirs in
  Pretyping.tt_program arch_info env fname

(* -------------------------------------------------------------------- *)
let rec warn_extra_i pd msfsize asmOp i =
  match i.i_desc with
  | Cassgn (_, tag, _, _) | Copn (_, tag, _, _) -> (
      match tag with
      | AT_rename ->
          warning ExtraAssignment i.i_loc
            "@[<v>extra assignment introduced:@;<0 2>%a@]"
            (Printer.pp_instr ~debug:false pd msfsize asmOp)
            i
      | AT_inline ->
          hierror ~loc:(Lmore i.i_loc) ~kind:"compilation error" ~internal:true
            "@[<v>AT_inline flag remains in instruction:@;<0 2>@[%a@]@]"
            (Printer.pp_instr ~debug:false pd msfsize asmOp)
            i
      | _ -> ())
  | Cif (_, c1, c2) | Cwhile (_, c1, _, _, c2) ->
      List.iter (warn_extra_i pd msfsize asmOp) c1;
      List.iter (warn_extra_i pd msfsize asmOp) c2
  | Cfor _ ->
      hierror ~loc:(Lmore i.i_loc) ~kind:"compilation error" ~internal:true
        "for loop remains"
  | Ccall _ | Csyscall _ | Cassert _ -> ()

let warn_extra_fd pd msfsize asmOp (_, fd) = List.iter (warn_extra_i pd msfsize asmOp) fd.f_body

(* -------------------------------------------------------------------- *)
let spill_to_mmx x = spill_to_mmx x.Var0.Var.vname

let do_spill_unspill asmop ?(debug = false) cp =
  let p = Conv.cuprog_of_prog cp in
  match Lower_spill.spill_uprog asmop Compiler.default_LoopCounter Conv.fresh_var_ident spill_to_mmx p with
  | Utils0.Error msg -> Error (Conv.error_of_cerror (Printer.pp_err ~debug) msg)
  | Utils0.Ok p -> Ok (Conv.prog_of_cuprog p)

let catch_error cp =
  match cp with
  | Utils0.Ok cp -> cp
  | Utils0.Error e ->
    let e = Conv.error_of_cerror (Printer.pp_err ~debug:false) e in
    raise (HiError e)

(* The oracle of [Wint_int.wi2i_prog], which starts the extractions: each
   machine-word variable annotated [wint] gets a fresh integer variable of
   the same name, without the annotation. The map from these word variables
   to their signedness and integer variable is also returned. *)
let toec_wint_info ((_, fds) : ('info, 'asm) prog) =
  let fv = List.fold_left (fun fv fd -> Sv.union fv (vars_fc_contract fd)) Sv.empty fds in
  let m =
    Sv.fold (fun x m ->
        match x.v_ty with
        | Bty (U _) ->
          begin match Annotations.has_wint x.v_annot with
          | None -> m
          | Some sg ->
            let annot = Annotations.remove_wint x.v_annot in
            let xi = V.mk x.v_name x.v_kind tint x.v_dloc annot in
            Mv.add x (sg, xi) m
          end
        | _ -> m)
      fv Mv.empty in
  let info cx =
    Option.map (fun (sg, xi) -> (sg, Conv.cvar_of_var xi))
      (Mv.find_opt (Conv.var_of_cvar cx) m) in
  let cfv = Conv.csv_of_sv fv in
  (m, fun _ -> (cfv, info))

(* The oracle of the extractions: [wi2i_prog] runs when [wi2i] holds;
   otherwise, the program must have no machine word annotated [wint], which
   the printer to EasyCrypt does not handle. *)
let toec_get_info wi2i prog =
  let wint, get_info = toec_wint_info prog in
  if not (wi2i || Mv.is_empty wint) then
    hierror ~loc:Lnone ~kind:"extraction error"
      "the variables of the types siN and uiN must be turned into integers \
       (wint_int) or into words (wint_word, as after --after=wintword)";
  get_info

(* -------------------------------------------------------------------- *)
let toec_freshvar vk ii = Conv.fresh_var_ident vk ii (Uint63.of_int 0)

let do_toec
   (type reg regx xreg rflag cond asm_op extra_op)
    (module Arch : Arch_full.Arch
      with type reg = reg
       and type regx = regx
       and type xreg = xreg
       and type rflag = rflag
       and type cond = cond
       and type asm_op = asm_op
       and type extra_op = extra_op) ?(wi2i = true) prog =
  let get_info = toec_get_info wi2i prog in
  let cp = Conv.cuprog_of_prog prog in
  let cp =
    Toec_prog.toec_uprog Arch.asmOp Arch.pointer_data Arch.msf_size
      toec_freshvar get_info wi2i cp in
  let cp = catch_error cp in
  Conv.prog_of_cuprog cp

(* The functions that EasyCrypt may call, whose signature the extraction
   keeps: the export functions, the functions with a contract (their
   specification is printed from their signature), the functions that no
   function of the program calls and those named in [fnames]. *)
let toec_entries fnames (fds : ('info, 'asm) func list) =
  let rec called_i s i =
    match i.i_desc with
    | Ccall (_, f, _) -> Sf.add f s
    | Cif (_, c1, c2) | Cwhile (_, c1, _, _, c2) -> called_c (called_c s c1) c2
    | Cfor (_, _, c) -> called_c s c
    | Cassgn _ | Copn _ | Csyscall _ | Cassert _ -> s
  and called_c s c = List.fold_left called_i s c in
  let called = List.fold_left (fun s fd -> called_c s fd.f_body) Sf.empty fds in
  fun fd ->
    FInfo.is_export fd.f_cc
    || Option.is_some fd.f_contract
    || not (Sf.mem fd.f_name called)
    || List.mem fd.f_name.fn_name fnames

(* The variables that the extraction for safety introduces: the copies that
   [contracts_to_asserts] introduces, named by [fresh_copy], a generator of
   their own, and the masks of [explicit_init], given by [mask]. The mask of
   an array is an array of the same type, the mask of a scalar is a
   boolean. *)
let toec_safety_vars () =
  let fresh_copy =
    let fresh = Conv.fresh_var_ident_gen () in
    fun vk ii -> fresh vk ii (Uint63.of_int 0)
  in
  let masks = Hv.create 101 in
  let mask cx =
    let x = Conv.var_of_cvar cx in
    let m =
      match Hv.find masks x with
      | m -> m
      | exception Not_found ->
        let ty = match x.v_ty with Arr _ -> x.v_ty | _ -> tbool in
        let m = V.mk ("b_" ^ x.v_name) x.v_kind ty x.v_dloc [] in
        Hv.add masks x m;
        m
    in
    Conv.cvar_of_var m
  in
  (fresh_copy, mask)

(* The default contract of a function: each array parameter is initialised
   on entry and each array result on return, on all their bytes. Nothing is
   required of the scalars: the semantics of the calls initialises them. The
   variables of the contract are named and annotated as the parameters and
   the results, with the types of the signature, which a result may not have
   (an array returned at another element size). *)
let default_contract (fd : ('info, 'asm) func) : 'len gfcontract =
  let arr_init (x : var_i) =
    match (L.unloc x).v_ty with
    | Arr (ws, len) ->
      let n = arr_size ws len in
      [ ("safety",
         PappN_safety (Operators.Ois_arr_init (Conv.cz_of_int n),
                       [ Pvar (gkvar x); Pconst Z.zero; Pconst (Z.of_int n) ])) ]
    | Bty _ -> []
  in
  let mk loc x ty = L.mk_loc loc (V.mk x.v_name x.v_kind ty x.v_dloc x.v_annot) in
  let f_iparams = List.map2 (fun x ty -> mk x.v_dloc x ty) fd.f_args fd.f_tyin in
  let f_ires = List.map2 (fun x ty -> mk (L.loc x) (L.unloc x) ty) fd.f_ret fd.f_tyout in
  { f_iparams; f_ires;
    f_pre = List.concat_map arr_init f_iparams;
    f_post = List.concat_map arr_init f_ires }

(* The functions without a contract get the default one. *)
let add_default_contracts ((globs, fds) : ('info, 'asm) prog) : ('info, 'asm) prog =
  let add fd =
    if Option.is_some fd.f_contract then fd
    else { fd with f_contract = Some (default_contract fd) }
  in
  (globs, List.map add fds)

let do_toec_safety
   (type asm_op extra_op)
    (module Arch : Arch_full.Arch
       with type asm_op = asm_op
       and type extra_op = extra_op) ?(wi2i = true) ?(fnames = [])
    ?(default_contracts = true) prog =
  let prog = if default_contracts then add_default_contracts prog else prog in
  let _, fds = prog in
  let fresh_copy, mask = toec_safety_vars () in
  (* The parameters and results kept by [Dead_args]: those of the entries; the
     dead ones are computed by [DeadArgs]. *)
  let is_entry = toec_entries fnames fds in
  let entries = Hf.create 17 in
  List.iter (fun fd -> if is_entry fd then Hf.add entries fd.f_name ()) fds;
  let protect fn _ = Hf.mem entries fn in
  let dead_info protect cp =
    let _, fds = Conv.prog_of_cuprog cp in
    DeadArgs.analyse
      ~protect:(fun fd x -> protect fd.f_name (Conv.cvar_of_var x))
      fds
  in
  let get_info = toec_get_info wi2i prog in
  let cp = Conv.cuprog_of_prog prog in
  let cp =
    Toec_prog.toec_uprog_safety Arch.asmOp Arch.pointer_data Arch.msf_size
      toec_freshvar get_info fresh_copy wi2i mask protect dead_info cp in
  Conv.prog_of_cuprog (catch_error cp)

(*--------------------------------------------------------------------- *)

let compile (type reg regx xreg rflag cond asm_op extra_op)
    (module Arch : Arch_full.Arch
      with type reg = reg
       and type regx = regx
       and type xreg = xreg
       and type rflag = rflag
       and type cond = cond
       and type asm_op = asm_op
       and type extra_op = extra_op)
    visit_prog_after_pass
    ?(callee_saved_strategy = !Glob_options.callee_saved_strategy)
    prog cprog =
  if callee_saved_strategy <> CSS_Tight then
    warning Experimental L.i_dummy
      "heuristics for callee-saved registers are experimental";
  let module RA = Regalloc.Regalloc (Arch) in
  let module SA = StackAlloc.StackAlloc (Arch) in
  let fdef_of_cufdef fn cfd = Conv.fdef_of_cufdef (fn, cfd) in
  let cufdef_of_fdef fd = snd (Conv.cufdef_of_fdef fd) in

  let apply msg trans fn cfd =
    if !debug then Format.eprintf "START %s@." msg;
    let fd = fdef_of_cufdef fn cfd in
    if !debug then Format.eprintf "back to ocaml@.";
    let fd = trans fd in
    cufdef_of_fdef fd
  in

  (* Kind of duplicate of pp_sub_region... *)
  let pp_sr sr =
    let open Compiler_util in
    pp_vbox [
      pp_nobox [
        PPEstring "{ region = ";
        PPEstring (Format.asprintf "%a" (Pp_stack_alloc.pp_region ~debug:!debug) sr.Stack_alloc.sr_region);
        PPEstring ";"];
      pp_nobox [
        PPEstring "  zone = ";
        PPEstring (Format.asprintf "%a" (Pp_stack_alloc.pp_symbolic_zone ~debug:!debug) sr.Stack_alloc.sr_zone);
        PPEstring " }"]];
  in

  let memory_analysis up : Compiler.stack_alloc_oracles =
    SA.memory_analysis
      pp_sr
      (Printer.pp_err ~debug:!debug)
      ~debug:!debug
      callee_saved_strategy
      up
  in

  let global_regalloc fds =
    if !debug then Format.eprintf "START regalloc@.";
    let fds = List.map Conv.fdef_of_csfdef fds in

    CheckAnnot.check_stack_size fds;


    let return_addresses =
      let ra = Hf.create 17 in
      List.iter (fun (extra, fd) ->
          let conv = Conv.var_of_cvar in
          let oconv = Option.map conv in
          let r =
          match extra.Expr.sf_return_address with
          | RAstack (None, _, _, _)
          | RAnone -> Regalloc.StackDirect
          | RAreg (r, tmp) -> ByReg (conv r, oconv tmp)
          | RAstack (Some call, return, _, tmp) -> StackByReg (conv call, oconv return, oconv tmp)
          in Hf.add ra fd.f_name r
          ) fds;
      ra
    in

    let callee_saved_error fd n =
      hierror ~loc:(Lone fd.f_loc) ~funname:fd.f_name.fn_name ~kind:"programming error"
        "Not enough slots for saving callee-saved registers; annotate the function with “callee_saved = %d”"
        (n + 1)
    in

    (* A register takes the slot planned for it, if any: that slot has the
       size of the register. The other registers take the remaining slots in
       order. *)
    let fixup_to_save fd names slots =
      let mem x = List.exists (V.equal x) in
      let planned = List.map (fun (x, _) -> Conv.var_of_cvar x) slots in
      let others = List.filter (fun x -> not (mem x planned)) names in
      let fixup others (x, ofs) =
        if mem (Conv.var_of_cvar x) names then others, Either.Left (x, ofs)
        else match others with
          | y :: others -> others, Either.Left (Conv.cvar_of_var y, ofs)
          | [] -> [], Either.Right ofs
      in
      let others, slots = List.fold_left_map fixup others slots in
      if others <> [] then callee_saved_error fd (List.length names);
      let to_save, unused = List.partition_map Fun.id slots in
      if unused <> [] then
        warning CalleeSavedNotTight (L.i_loc0 fd.f_loc) "unused slots: %a"
          (pp_list ", " (fun fmt ofs -> Format.fprintf fmt "%a" Z.pp_print (Conv.z_of_cz ofs))) unused;
      to_save
    in

    let subst, killed, fds = RA.alloc_prog return_addresses fds in
    let subst_sf_return_address fd : Expr.stk_fun_extra -> Expr.stk_fun_extra =
      let csubst x = x |> Conv.var_of_cvar |> subst |> Conv.cvar_of_var in
      let osubst = Option.map csubst in
      fun fe ->
      match fe.Expr.sf_return_address with
      | RAreg (ret, tmp) -> { fe with Expr.sf_return_address = RAreg (csubst ret, osubst tmp) }
      | RAstack (c, r, n, t) -> { fe with Expr.sf_return_address = RAstack (osubst c, osubst r, n, osubst t) }
      | RAnone ->
         let ro = RA.get_reg_oracle (fun _ -> true) killed fd in
         { fe with
           Expr.sf_save_stack =
             (match fe.Expr.sf_save_stack with
             | (SavedStackNone | SavedStackStk _) as s -> s
             | SavedStackReg _ ->
                match ro.ro_rsp with
                | Some r -> SavedStackReg (Conv.cvar_of_var r)
                | None -> callee_saved_error fd 0)
         ; Expr.sf_to_save = fixup_to_save fd ro.ro_to_save fe.Expr.sf_to_save
         }
    in
    let fds = List.map (fun (e, fd) -> subst_sf_return_address fd e, fd) fds in
    let fds = List.map Conv.csfdef_of_fdef fds in
    fds
  in

  let pp_cuprog s cp =
    Conv.prog_of_cuprog cp |> visit_prog_after_pass ~debug:true s
  in

  let pp_csprog fmt cp =
    let p = Conv.prog_of_csprog cp in
    Printer.pp_sprog ~debug:true Arch.pointer_data Arch.msf_size Arch.asmOp fmt p
  in

  let pp_linear fmt lp = PrintLinear.pp_prog Arch.pointer_data Arch.msf_size Arch.asmOp fmt lp in

  let extend_iinfo ii1 ii2 =
    let l1 =
      let ii1, _ = ii1 in
      let { L.base_loc = b1; L.stack_loc = l1 } = ii1 in
      b1 :: l1
    in
    let ii2, annot2 = ii2 in
    let ii2 =
      let { L.base_loc = b2; L.stack_loc = l2 } = ii2 in
      L.i_loc b2 (l2 @ l1)
    in
    ii2, annot2
  in

  let expand_fd fn cfd =
    let fd = Conv.fdef_of_cufdef (fn, cfd) in
    let vars, harrs = Array_expand.init_tbl fd in
    let cvar = Conv.cvar_of_var in
    let vars = List.map cvar (Sv.elements vars) in
    let arrs = ref [] in
    let doarr x (ws, xs) =
      arrs :=
        Array_expansion.
          {
            vi_v = cvar x;
            vi_s = ws;
            vi_n =
              List.map (fun x -> (cvar x).Var0.Var.vname) (Array.to_list xs);
          }
        :: !arrs
    in
    Hv.iter doarr harrs;

    let do_outannot x a =
      try
        let (_, va) = Hv.find harrs (L.unloc x) in
        List.init (Array.length va) (fun _ -> [])
      with Not_found -> [a] in
    let ret_annot = List.flatten (List.map2 do_outannot fd.f_ret fd.f_ret_info.ret_annot) in
    let finfo = fd.f_loc, fd.f_annot, fd.f_cc, { fd.f_ret_info with ret_annot } in
    { Array_expansion.vars; arrs = !arrs; finfo }
  in

  let refresh_instr_info fn f =
    (fn, f) |> Conv.fdef_of_cufdef |> refresh_i_loc_f |> Conv.cufdef_of_fdef |> snd
  in

  let warning ii msg =
    (let loc, _ = ii in
     warning UseLea loc "%a" Printer.pp_warning_msg msg);
    ii
  in

  let split_live_ranges_fd fd = Ssa.split_live_ranges true fd in
  let renaming_fd fd = RA.renaming fd in
  let remove_phi_nodes_fd fd = Ssa.remove_phi_nodes fd in

  let removereturn sp =
    sp.E.p_funcs
    |> List.map (fun fd -> snd (Conv.fdef_of_csfdef fd))
    |> RemoveUnusedResults.analyse
  in

  let remove_wint_annot fd =
    let vars = Prog.vars_fc fd in
    let subst =
      Sv.fold (fun x s ->
          if Annotations.has_wint x.v_annot = None then s
          else
            let annot = Annotations.remove_wint x.v_annot in
            let x' = V.mk x.v_name x.v_kind x.v_ty x.v_dloc annot in
            Mv.add x x' s)
        vars Mv.empty in
    Subst.vsubst_func subst fd
  in

  let warn_extra s p =
    if s = Compiler.DeadCode_RegAllocation then
      let fds, _ = Conv.prog_of_csprog p in
      List.iter (warn_extra_fd Arch.pointer_data Arch.msf_size Arch.asmOp) fds
  in

  let slh_info up =
    let p = Conv.prog_of_cuprog up in
    let ttbl = Sct_checker_forward.compile_infer_msf p in
    fun fn ->
      try Hf.find ttbl fn with Not_found -> assert false
  in

  let tbl_annot =
    let tbl = Hf.create 17 in
    let add (fn, cfd) =
      let fd = fdef_of_cufdef fn cfd in
      Hf.add tbl fn fd.f_annot
    in
    List.iter add cprog.Expr.p_funcs;
    tbl
  in

  let get_annot fn =
    try Hf.find tbl_annot fn
    with Not_found ->
           hierror
             ~loc:Lnone
             ~funname:fn.fn_name
             ~kind:"compiler error"
             ~internal:true
             "invalid annotation table."
  in

  let szs_of_fn fn =
    match (get_annot fn).stack_zero_strategy with
    | Some (szs, None) when wsize_lt Arch.max_store_size Arch.sp_min_align ->
        (* The default clear step is the frame alignment, which
           [sp_min_align] may raise beyond the widest store the
           architecture can perform in one instruction (u128 vs u64 on
           armv8a): cap the default at that width. *)
        Some (szs, Some Arch.max_store_size)
    | szs -> szs
  in

  (* This implements an analysis returning the set of variables becoming dead
     after each instruction. It is based on the liveness analysis available
     in Liveness. *)
  let dead_vars_fd (f : _ func) =
    let hvars = Hashtbl.create 97 in
    let live = Liveness.live_fd false f in
    let rec analyze (i : _ ginstr) =
      begin match i.i_desc with
      | Cif (_, c1, c2) -> List.iter analyze c1; List.iter analyze c2
      | Cfor (_, _, c) -> List.iter analyze c
      | Cwhile (_, c, _, _, c') -> List.iter analyze c; List.iter analyze c'
      | _ -> ()
      end;
      let (in_set, out_set) = i.i_info in
      let s = Conv.csv_of_sv (Sv.diff in_set out_set) in
      if Hashtbl.mem hvars i.i_loc then begin
          (* If there is an entry already, the i_locs have duplicates:
             this should not happen, hence the warning, but we can safely continue by
             assuming that no variable dies here *)
          Utils.warning Always i.i_loc "Bug! Please report.";
          Hashtbl.replace hvars i.i_loc Var0.SvExtra.Sv.empty
      end else
        Hashtbl.add hvars i.i_loc s
    in
    List.iter analyze live.f_body;

    fun ii ->
      let loc, _ = ii in
      try Hashtbl.find hvars loc with
      | Not_found ->
          hierror ~loc:(Lmore loc) ~kind:"compilation error" ~internal:true
            "dead_vars_fd: location not found"
  in

  (* We expose a version of dead_vars_fd for _ufun_decl. *)
  let dead_vars_ufd (f : _ Expr._ufun_decl) =
    let f = Conv.fdef_of_cufdef f in
    dead_vars_fd f
  in

  (* We expose a version of dead_vars_fd for _sfun_decl. *)
  let dead_vars_sfd (f : _ Expr._sfun_decl) =
    let _, f = Conv.fdef_of_csfdef f in
    dead_vars_fd f
  in

  let fill_in_missing_names fd =
    fd
    |> Regalloc.fill_in_missing_names
         (Sopn.get_instr_desc Arch.pointer_data Arch.msf_size Arch.asmOp)
    |> Prog.refresh_i_loc_f
  in

  let fill_in_missing_names_sfd fn fd =
    let extra, fd = Conv.fdef_of_csfdef (fn, fd) in
    let fd = Regalloc.fill_in_missing_names (Sopn.get_instr_desc Arch.pointer_data Arch.msf_size Arch.asmOp) fd in
    snd (Conv.csfdef_of_fdef (extra, fd))
  in

  let cparams =
    {
      Compiler.extend_iinfo;
      Compiler.expand_fd;
      Compiler.split_live_ranges_fd =
        apply "split live ranges" split_live_ranges_fd;
      Compiler.renaming_fd = apply "alloc inline assgn" renaming_fd;
      Compiler.remove_phi_nodes_fd =
        apply "remove phi nodes" remove_phi_nodes_fd;
      Compiler.stack_register_symbol =
        Var0.Var.vname (Conv.cvar_of_var Arch.rsp_var);
      Compiler.global_static_data_symbol =
        Var0.Var.vname (Conv.cvar_of_var Arch.rip);
      Compiler.stackalloc = memory_analysis;
      Compiler.removereturn;
      Compiler.insert_renaming =
        if !Glob_options.introduce_export_renaming then
          fun (_, _, cc, _) -> FInfo.is_export cc
        else Fun.const false;
      Compiler.remove_wint_annot =
        apply "remove wint annot" remove_wint_annot;
      Compiler.regalloc = global_regalloc;
      Compiler.print_uprog =
        (fun s p ->
          pp_cuprog s p;
          Utils0.Ok ());
      Compiler.print_sprog =
        (fun s p ->
          warn_extra s p;
          eprint s pp_csprog p;
          Utils0.Ok ());
      Compiler.print_linear =
        (fun s p ->
          eprint s pp_linear p;
          Utils0.Ok ());
      Compiler.refresh_instr_info;
      Compiler.warning;
      Compiler.fresh_var_ident = Conv.fresh_var_ident;
      Compiler.spill_to_mmx;
      Compiler.slh_info;
      Compiler.stack_zero_info = szs_of_fn;
      Compiler.dead_vars_ufd;
      Compiler.dead_vars_sfd;
      Compiler.pp_sr;
      Compiler.apply_ret_annot = StackAlloc.apply_ret_annot;
      Compiler.fill_in_missing_names_ufd = apply "fill-in missing names" fill_in_missing_names;
      Compiler.fill_in_missing_names_sfd;
    }
  in

  let export_functions =
    let conv fd = fd.f_name in
    List.fold_right
      (fun fd acc ->
        match fd.f_cc with
        | Export -> conv fd :: acc
        | Internal | Subroutine -> acc)
      (snd prog) []
  in

  (* The registers a linker-inserted veneer may destroy in front of a call
     internal to the unit.  A veneer is only possible when the caller and the
     callee may be placed far apart, which is the case exactly when the
     functions are laid out in sections of their own; the verified pipeline
     then treats those registers as undefined at the entry of every internal
     call (it derives one_varmap.call_kill from this very list, see
     asm_gen.veneer_i) and its checker rejects an allocation that depends on
     them there.  Off, the list is empty and no register is constrained at a
     call: the functions then share one section and no veneer is synthesised
     as long as the unit stays within the range of a direct branch (see
     [veneer_regs_info] in arch_decl.v). *)
  let veneer_registers =
    if Glob_options.use_function_sections () then Arch.veneer_registers else []
  in

  Compiler.compile_prog_to_asm Arch.asm_e Arch.call_conv Arch.aparams cparams
    veneer_registers export_functions
    (Expr.to_uprog Arch.asmOp cprog)
