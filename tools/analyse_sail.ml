(* Analysis of the (rewritten) Sail AST: per-function information about
   arguments, calls, register reads and writes (directly and transitively),
   and side effects. *)

open Libsail
open Ast
open Ast_defs
open Ast_util
open Ast_compare
open Rewriter

type fun_info = {
  typquant : typquant;
  args : (id * typ) list;
  ret_typ : typ;
  effects : Effects.EffectSet.t;
  calls : IdSet.t;
  regs_read : IdSet.t;
  regs_read_no_exc : IdSet.t;
  regs_written : IdSet.t;
  regs_written_no_exc : IdSet.t;
  trans_calls : IdSet.t;
  trans_regs_read : IdSet.t;
  trans_regs_read_no_exc : IdSet.t;
  trans_regs_written : IdSet.t;
  trans_regs_written_no_exc : IdSet.t;
}

let called_funs_in_exp exp =
  fold_exp
    {
      (pure_exp_alg IdSet.empty IdSet.union) with
      e_app = (fun (id, ids) -> List.fold_left IdSet.union (IdSet.singleton id) ids);
    }
    exp

let regs_read_in_exp exp =
  let e_id id =
    match Type_check.Env.lookup_id id (Type_check.env_of exp) with
    | Register _ -> IdSet.singleton id
    | _ ->
        (* TODO Handle register references *)
        IdSet.empty
  in
  fold_exp { (pure_exp_alg IdSet.empty IdSet.union) with e_id; e_ref = e_id } exp

let regs_written_in_exp exp =
  let open Type_check in
  let reg_idset id = if Env.is_register id (env_of exp) then IdSet.singleton id else IdSet.empty in
  fold_exp
    {
      (pure_exp_alg IdSet.empty IdSet.union) with
      e_ref = reg_idset;
      le_id = reg_idset;
      le_typ = (fun (_, id) -> reg_idset id);
      le_field = (fun (ids, id) -> IdSet.union ids (reg_idset id));
    }
    exp

(* Whether an expression always fails (throws an exception, exits, or fails an
   assertion), given a set of functions that always fail. *)
let exp_fails exception_funs exp =
  (* First replace assert(false) with a more obviously failing expression
     so that we can then use pure_exp_alg below *)
  let is_false_exp = function E_aux (E_lit (L_aux (L_false, _)), _) -> true | _ -> false in
  let exp =
    fold_exp
      { id_exp_alg with e_assert = (fun (e, msg) -> if is_false_exp e then E_throw e else E_assert (e, msg)) }
      exp
  in
  fold_exp
    {
      (pure_exp_alg false ( || )) with
      e_throw = (fun _ -> true);
      e_exit = (fun _ -> true);
      e_app = (fun (id, es) -> List.fold_left ( || ) (IdSet.mem id exception_funs) es);
      e_if = (fun (c, e1, e2) -> c || (e1 && e2));
      e_case = (fun (e, cases) -> e || (cases <> [] && List.fold_left ( && ) true cases));
      (* try-catch might or might not fail, but for our analysis non-failure is the conservative answer *)
      e_try = (fun _ -> false);
    }
    exp

let funcls_of_def = function
  | Def_aux (Def_fundef (FD_aux (FD_function (_, _, funcls), _) as fd), _) -> Some (fd, funcls)
  | _ -> None

let exp_of_funcl (FCL_aux (FCL_funcl (_, pexp), _)) =
  let _, _, exp, _ = destruct_pexp pexp in
  exp

let add_exception_fun exception_funs def =
  match funcls_of_def def with
  | Some (fd, funcls) ->
      let id = id_of_fundef fd in
      let pexp_fails pexp =
        let _, guard, exp, _ = destruct_pexp pexp in
        exp_fails exception_funs exp || match guard with Some exp -> exp_fails exception_funs exp | _ -> false
      in
      let funcl_fails (FCL_aux (FCL_funcl (_, p), _)) = pexp_fails p in
      if List.for_all funcl_fails funcls then IdSet.add id exception_funs else exception_funs
  | None -> exception_funs

let exception_funs (ast : ('a, 'b) ast) = List.fold_left add_exception_fun IdSet.empty ast.defs

let add_fun_infos_of_def env effect_info exception_funs fun_infos def =
  match def with
  | Def_aux (Def_internal_mutrec _, _) ->
      raise (Reporting.err_todo Parse_ast.Unknown "Analysis of mutually recursive functions not implemented")
  | _ -> (
      match funcls_of_def def with
      | None -> fun_infos
      | Some (fd, funcls) ->
          let id = id_of_fundef fd in
          let arg_ids =
            match funcls with
            | [FCL_aux (FCL_funcl (_, pexp), _)] -> (
                let pat, _, _, _ = destruct_pexp pexp in
                (* Enum members in argument patterns are not argument names *)
                let rec get_id p =
                  match unaux_pat p with
                  | P_id id when not (Type_check.is_enum_member id env) -> Some id
                  | P_typ (_, p) -> get_id p
                  | _ -> None
                in
                match unaux_pat pat with
                | P_tuple pats -> Util.option_all (List.map get_id pats)
                | _ -> Option.map (fun id -> [id]) (get_id pat)
              )
            | _ -> None
          in
          let exps = List.map exp_of_funcl funcls in
          let merge = List.fold_left IdSet.union IdSet.empty in
          let calls = merge (List.map called_funs_in_exp exps) in
          let calls_infos = Bindings.filter (fun id _ -> IdSet.mem id calls) fun_infos |> Bindings.bindings in
          let fails = IdSet.mem id exception_funs in
          let regs_read = merge (List.map regs_read_in_exp exps) in
          let regs_read_no_exc = if fails then IdSet.empty else regs_read in
          let regs_written = merge (List.map regs_written_in_exp exps) in
          let regs_written_no_exc = if fails then IdSet.empty else regs_written in
          let trans field init =
            List.map (fun (_, info) -> field info) calls_infos |> List.fold_left IdSet.union init
          in
          let trans_no_exc field init = if fails then IdSet.empty else trans field init in
          let typquant, arg_typs, ret_typ =
            match Type_check.Env.get_val_spec_orig id env with
            | typquant, Typ_aux (Typ_fn (arg_typs, ret_typ), _) -> (typquant, arg_typs, ret_typ)
            | _ ->
                raise
                  (Reporting.err_unreachable Parse_ast.Unknown __POS__
                     ("Function " ^ string_of_id id ^ " does not have function type")
                  )
          in
          let args =
            match arg_ids with
            | Some ids when List.length ids = List.length arg_typs -> List.combine ids arg_typs
            | _ -> List.mapi (fun i typ -> (mk_id ("arg" ^ string_of_int i), typ)) arg_typs
          in
          let effects =
            Option.value ~default:Effects.EffectSet.empty (Bindings.find_opt id effect_info.Effects.functions)
          in
          Bindings.add id
            {
              typquant;
              args;
              ret_typ;
              effects;
              calls;
              regs_read;
              regs_read_no_exc;
              regs_written;
              regs_written_no_exc;
              trans_calls = trans (fun i -> i.trans_calls) calls;
              trans_regs_read = trans (fun i -> i.trans_regs_read) regs_read;
              trans_regs_read_no_exc = trans_no_exc (fun i -> i.trans_regs_read_no_exc) regs_read;
              trans_regs_written = trans (fun i -> i.trans_regs_written) regs_written;
              trans_regs_written_no_exc = trans_no_exc (fun i -> i.trans_regs_written_no_exc) regs_written;
            }
            fun_infos
    )

let fun_ids (ast : ('a, 'b) ast) =
  List.concat_map (fun def -> match funcls_of_def def with Some (fd, _) -> [id_of_fundef fd] | None -> []) ast.defs

(* Function infos, assuming that the definitions are topologically sorted
   (callees before callers), as is the case after the Lem rewrites. *)
let fun_infos_of_ast env effect_info ast =
  let exc_funs = exception_funs ast in
  List.fold_left (add_fun_infos_of_def env effect_info exc_funs) Bindings.empty ast.defs
