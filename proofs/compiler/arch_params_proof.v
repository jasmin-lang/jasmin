From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype.
Require Import
  compiler_util
  expr
  psem.
Require Import
  label
  arch_decl
  arch_extra
  arch_sem
  asm_gen
  asm_gen_proof
  sem_params_of_arch_extra.
Require
  it_linearization_proof
  lowering
  stack_alloc_params_proof
  stack_zeroization_proof
  slh_lowering_proof.
Require Export arch_params.

#[local] Existing Instance withsubword.
#[local] Existing Instance direct_c.

Record h_lowering_params
  {syscall_state : Type} {sc_sem : syscall.syscall_sem syscall_state}
  `{asm_e : asm_extra}
  (loparams : lowering_params) :=
  {
    hlop_lower_callP :
      forall
        {pT : progT}
        {sCP : semCallParams}
        {E E0: Type -> Type}
        {wE : with_Error E E0}
        {sD : Declassify_subevent E0}
        {rE : EventRels E0}
        {rE_decl_eq : EventRels_decl_eq rE}
        {p : prog}
        {ev : extra_val_t}
        (warning : instr_info -> warning_msg -> instr_info)
        {fv : lowering.fresh_vars}
        {fn : funname},
        let: p' :=
          lowering.lower_prog (lop_lower_i loparams) warning fv p
        in
        lop_fvars_correct loparams fv (p_funcs p) ->
        wiequiv_f p p' ev ev pre_eq fn fn post_eq
  }.

(* Lowering of addressing modes: complex addressing on RISC-V, loads from a
   global on ARM and ARMv8-A. It is the identity on x86-64. *)
Record h_lower_addressing_params
  {syscall_state : Type} {sc_sem : syscall.syscall_sem syscall_state}
  `{asm_e : asm_extra}
  (laparams : lower_addressing_params) :=
  {
    hlap_lower_address_prog_invariants :
      forall fresh_reg p p',
      lap_lower_address laparams fresh_reg p = ok p' ->
      p.(p_globs) = p'.(p_globs) /\ p.(p_extra) = p'.(p_extra);

    hlap_lower_address_fd_invariants :
      forall fresh_reg p p',
      lap_lower_address laparams fresh_reg p = ok p' ->
      forall fn fd,
      get_fundef p.(p_funcs) fn = Some fd ->
      exists2 fd',
        get_fundef p'.(p_funcs) fn = Some fd' &
        [/\ fd.(f_info) = fd'.(f_info),
            fd.(f_tyin) = fd'.(f_tyin),
            fd.(f_params) = fd'.(f_params),
            fd.(f_tyout) = fd'.(f_tyout),
            fd.(f_res) = fd'.(f_res) &
            fd.(f_extra) = fd'.(f_extra)];

    hlap_lower_addressP :
      forall
        {E E0: Type -> Type}
        {wE : with_Error E E0}
        {sD : Declassify_subevent E0}
        {rE : EventRels E0}
        {rE_decl_eq : EventRels_decl_eq rE}
        {fresh_reg}
        {p p' : sprog}
        {ev fn},
        lap_lower_address laparams fresh_reg p = ok p' ->
        wiequiv_f (scP1 := sCP_stack) (scP2 := sCP_stack)
          p p' ev ev pre_eq fn fn post_eq;
  }.

Record h_architecture_params
  {syscall_state : Type} {sc_sem : syscall.syscall_sem syscall_state}
  `{asm_e : asm_extra} {call_conv:calling_convention}
  {vinfo : one_varmap.veneer_info} {lbll: label_layout}
  (aparams : architecture_params) :=
  {
    (* Stack alloc hypotheses. See [stack_alloc_params_proof.v]. *)
    hap_hsap :
        stack_alloc_params_proof.h_stack_alloc_params (ap_sap aparams);

    (* Linearization hypotheses. See [it_linearization_proof.v]. *)
    hap_hlip :
      it_linearization_proof.h_linearization_params
        (ap_lip aparams);

    (* The scratch registers in linearize_params must be a register.
       Needed for the compiler proof. *)
    ok_lip_tmp :
      exists r : reg_t,
        of_ident (linearization.lip_tmp (ap_lip aparams)) = Some r;

    ok_lip_tmp2 :
      exists r : reg_t,
        of_ident (linearization.lip_tmp2 (ap_lip aparams)) = Some r;

    (* Lowering hypotheses. Defined above. *)
    hap_hlop : h_lowering_params (ap_lop aparams);

    (* Lowering of addressing modes. Defined above. *)
    hap_hlap : h_lower_addressing_params (ap_lap aparams);

    (* Assembly generation hypotheses. See [asm_gen_proof.v]. *)
    hap_hagp : h_asm_gen_params (ap_agp aparams);

    (* Speculative execution lowering hypothesis *)
    hap_hshp : slh_lowering_proof.h_sh_params (ap_shp aparams);

    (* Stack zeroization hypotheses. See [stack_zeroization_proof.v]. *)
    hap_hszp :
      stack_zeroization_proof.h_stack_zeroization_params (ap_szp aparams);

    (* ------------------------------------------------------------------------ *)
    (* Shared across multiple passes. *)

    hap_is_move_opP :
      forall op vx v,
        ap_is_move_op aparams op
        -> exec_sopn (Oasm op) [:: vx ] = ok v
        -> values_uincl v [:: vx ];
  }.

