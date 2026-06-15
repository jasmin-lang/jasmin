open Jasmin
open Cmdliner
open Utils

let arch =
  let alts = Architecture.architectures in
  let doc =
    Format.asprintf "The target architecture (%s)" (Arg.doc_alts_enum alts)
  in
  let parse s =
    match Architecture.architecture_of_string s with
    | Some arch -> Ok arch
    | None ->
        Error
          (`Msg
             (Format.asprintf "invalid value '%s', expected one of %s" s
                (String.concat ", " (List.map fst alts))))
  in
  let print fmt arch =
    Format.pp_print_string fmt (Architecture.architecture_to_string arch)
  in
  let arch = Arg.conv (parse, print) in
  Arg.(value & opt arch Architecture.X86_64 & info [ "arch" ] ~doc)

let call_conv =
  let alts =
    [ ("linux", Glob_options.Linux); ("windows", Glob_options.Windows) ]
  in
  let doc = Format.asprintf "Undocumented (%s)" (Arg.doc_alts_enum alts) in
  let call_conv = Arg.enum alts in
  Arg.(
    value
    & opt call_conv Glob_options.Linux
    & info [ "call-conv"; "cc" ] ~docv:"OS" ~doc)

let idirs =
  let doc = "Bind ident to path for 'from ident require ...'" in
  let info = Arg.info [ "I"; "include" ] ~docv:"ident=path" ~doc in
  let conv = Arg.pair ~sep:'=' Arg.string Arg.dir in
  Arg.value (Arg.opt_all conv [] info)

let warn =
  let doc = "Print warnings" in
  Arg.(value & flag & info [ "warn" ] ~doc)

let after_pass =
  let alts =
    List.map
      (fun s -> (fst (Glob_options.print_strings s), s))
      Compiler.(List.filter (( > ) StackAllocation) compiler_step_list)
  in
  let doc =
    Format.asprintf "Run after the given compilation pass (%s)."
      (Arg.doc_alts_enum alts)
  in

  let passes = Arg.enum alts in
  Arg.(value & opt passes Typing & info [ "compile"; "after" ] ~doc)

let parse_and_compile (type asm_op extra_op)
    (module Arch : Arch_full.Arch
      with type asm_op = asm_op
       and type extra_op = extra_op) ?(slice = []) ~wi2i pass file idirs =
  let _depends, _to_exec, pprog, _mprog =
    try Compile.parse_file Arch.arch_info ~idirs file with
    | Annot.AnnotationError (loc, code) ->
        hierror ~loc:(Lone loc) ~kind:"annotation error" "%t" code
    | Pretyping.TyError (loc, code) ->
        hierror ~loc:(Lone loc) ~kind:"typing error" "%a" Pretyping.pp_tyerror
          code
    | Pretyping_mjazz.TyError (loc, code) ->
        hierror ~loc:(Lone loc) ~kind:"typing error" "%a" Pretyping_mjazz.pp_tyerror
          code
    | Proc_mjazz.MJazzError (loc, code) ->
        hierror ~loc:(Lone loc) ~kind:"modules error" "%a" Proc_mjazz.pp_mjazzerror
          code
    | Syntax.ParseError (loc, msg) ->
        hierror ~loc:(Lone loc) ~kind:"parse error" "%s" (Option.default "" msg)
  in
  let prog =
    try Compile.preprocess Arch.pointer_data Arch.msf_size Arch.asmOp pprog
    with Typing.TyError (loc, code) ->
      hierror ~loc:(Lmore loc) ~kind:"typing error" "%s" code
  in

  let prog = if slice = [] then prog else Slicing.slice slice prog in

  let prog =
    if not wi2i then prog else Compile.do_wint_int (module Arch) prog
  in

  let prog =
    if pass <= Compiler.ParamsExpansion then prog
    else
      let exception Found in
      let res = ref prog in
      let stop ~debug:_ step prog =
        if step = pass then (
          res := prog;
          raise Found)
      in
      let cp = Conv.cuprog_of_prog prog in
      (* We need to avoid catching compilation errors. *)
      match Compile.compile (module Arch) stop prog cp with
      | Utils0.Ok _ -> assert false
      | Utils0.Error e ->
          let e = Conv.error_of_cerror (Printer.pp_err ~debug:false) e in
          raise (HiError e)
      | exception Found -> !res
  in
  prog,_mprog
