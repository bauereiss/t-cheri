(* Generation of Isabelle lemma templates for the t-cheri instantiation of an
   ISA model, from the Sail AST after the Lem backend's rewrites (see
   sail_plugin_gen_lemmas.ml). *)

open Libsail
open Ast_util
open Ast_compare
open Arch
open Analyse_sail
open Lemma

(* Memory accesses are calls of the memory outcomes of the concurrency
   interface (versions 1 and 2). *)
let mem_outcomes =
  List.map mk_id ["sail_mem_read"; "sail_mem_write"; "sail_mem_address_announce"; "sail_mem_write_announce_address"]

let has_mem_eff f = List.exists (fun o -> Effects.has_outcome o f.effects) mem_outcomes

(* Functions are monadic in the Lem output iff they have side effects. *)
let effectful f = Effects.effectful f.effects
let effectful_funs isa =
  Bindings.filter (fun _ f -> effectful f) isa.fun_infos |> Bindings.bindings |> List.map fst |> IdSet.of_list

let ids_overlap x y = not (IdSet.disjoint x y)
let reads rs f = ids_overlap rs f.trans_regs_read
let writes rs f = ids_overlap rs f.trans_regs_written
let uses rs f = reads rs f || writes rs f

let is_cap_typ isa typ =
  let open Type_check in
  try
    let typ = Env.expand_synonyms isa.type_env typ in
    List.exists (alpha_equivalent isa.type_env typ) isa.cap_types
  with _ -> false

let base_typ_of isa typ = try Type_check.Env.base_typ_of isa.type_env typ with _ -> typ
let get_fun_env isa id =
  try
    let f = Bindings.find id isa.fun_infos in
    Type_check.Env.add_typquant Parse_ast.Unknown f.typquant isa.type_env
  with _ -> isa.type_env
let try_destruct_bitvector env typ = try Type_check.destruct_bitvector env typ with _ -> None
let bitvector_kid env typ =
  match try_destruct_bitvector env typ with Some (Ast.Nexp_aux (Ast.Nexp_var kid, _)) -> Some kid | _ -> None

let returns_cap isa f = is_cap_typ isa f.ret_typ
let is_cap_fun isa f =
  has_mem_eff f || uses isa.cap_regs f || reads isa.read_privileged_regs f || writes isa.write_privileged_regs f
  || writes isa.tracked_regs f
let cap_funs isa =
  Bindings.filter (fun _ f -> is_cap_fun isa f) isa.fun_infos |> Bindings.bindings |> List.map fst |> IdSet.of_list

let arg_typs f = List.map snd f.args
let has_ref_args f = List.exists is_ref_typ (arg_typs f)

let mangle_name renames n = try Bindings.find n renames with Not_found -> isa_name n

let union_bindings b1 b2 = Bindings.union (fun k x y -> Some y) b1 b2
let mangle_fun_name ?(extra_renames = Bindings.empty) arch = mangle_name (union_bindings arch.fun_renames extra_renames)

(* The name of argument arg of function fid in the generated theory, if known,
   otherwise an approximation; extra_renames avoids clashes with variables
   used in the lemma statements. *)
let mangle_arg_name ?(extra_renames = Bindings.empty) arch fid arg =
  let default () =
    let n = mangle_name (union_bindings arch.arg_renames extra_renames) arg in
    (* Names that cannot be used as variables in Isabelle *)
    if List.mem n ["o"; "O"; "op"] then n ^ "__arg" else n
  in
  match (Bindings.find_opt fid arch.isa_args, Bindings.find_opt fid arch.fun_infos) with
  | Some names, Some f when List.length names = List.length f.args -> (
      match List.find_index (fun (a, _) -> Id.compare a arg = 0) f.args with
      | Some i ->
          let n = List.nth names i in
          if Bindings.mem (mk_id n) extra_renames then n ^ "__arg" else n
      | None -> default ()
    )
  | _ -> default ()
let mangle_reg_ref ?(extra_renames = Bindings.empty) arch n =
  match Bindings.find_opt n arch.reg_ref_renames with Some name -> name | None -> lem_name n ^ "_ref"

let arg_renames ids = List.fold_left (fun rs id -> Bindings.add (mk_id id) (id ^ "__arg") rs) Bindings.empty ids

let get_kid_itself typ =
  match unaux_typ typ with
  | Typ_app (itself, [Ast.A_aux (Ast.A_nexp (Nexp_aux (Nexp_var kid, _)), _)]) when string_of_id itself = "itself" ->
      Some kid
  | _ -> None

let format_fun_name arch id = mangle_fun_name arch id
let format_fun_args ?(annot_kids = false) ?(extra_renames = Bindings.empty) arch fid f =
  let format_arg i (id, typ) =
    let arg = mangle_arg_name ~extra_renames arch fid id in
    match get_kid_itself typ with Some kid -> "(" ^ arg ^ " :: " ^ string_of_kid kid ^ "::len itself)" | None -> arg
  in
  String.concat " " (List.mapi format_arg f.args)
let format_fun_call ?(annot_kids = false) ?(extra_renames = Bindings.empty) arch id f =
  let tannot =
    match bitvector_kid (get_fun_env arch id) f.ret_typ with
    | Some kid when annot_kids -> " :: " ^ string_of_kid kid ^ "::len word M"
    | _ -> ""
  in
  format_fun_name arch id ^ " " ^ format_fun_args ~annot_kids ~extra_renames arch id f ^ tannot

(* A proof method unfolding the definition of function id (plus extra facts).  Functions
   defined with "fun" in the generated theory (because of pattern matching in their
   arguments) have no _def theorem; their arguments are split according to the patterns
   first, so that the equations apply.  The method following the unfolding has to be
   combined with ";", so that it applies to all cases. *)
let unfold_method ?(extra_renames = Bindings.empty) isa id name extra =
  if IdSet.mem id isa.fun_defs then (
    let args =
      match Bindings.find_opt id isa.fun_infos with
      | Some f -> List.map (fun (a, _) -> mangle_arg_name ~extra_renames isa id a) f.args
      | None -> []
    in
    let simps = "unfold " ^ String.concat " " ((name ^ ".simps") :: extra) in
    match args with
    | [] -> simps
    | [a] -> "cases " ^ a ^ " rule: " ^ name ^ ".cases; (hypsubst_thin | clarify); " ^ simps
    | _ -> "cases \"(" ^ String.concat ", " args ^ ")\" rule: " ^ name ^ ".cases; (hypsubst_thin | clarify); " ^ simps
  )
  else "unfold " ^ String.concat " " ((name ^ "_def") :: extra)

let apply_lemma_override arch id lemma_type lemma =
  match Bindings.find_opt id arch.lemma_overrides with
  | Some overrides -> (
      match StringMap.find_opt lemma_type overrides with
      | Some override -> apply_override override lemma
      | None -> lemma
    )
  | None -> lemma

let get_fun_info ?(annot_kids = false) ?(extra_renames = Bindings.empty) isa id =
  let f = Bindings.find id isa.fun_infos in
  (f, format_fun_name isa id, format_fun_call ~annot_kids ~extra_renames isa id f)

let non_cap_exp_lemma isa id : lemma =
  let f, name, call = get_fun_info isa id in
  let get_arg_assm i (arg, r) =
    if is_ref_typ r && not (is_cap_typ isa (base_typ_of isa r)) then
      ["non_cap_reg " ^ mangle_arg_name isa id arg; "name " ^ mangle_arg_name isa id arg ^ " \\<notin> privileged_regs"]
    else []
  in
  let assms = List.concat (List.mapi get_arg_assm f.args) in
  let using = if assms = [] then [] else ["assms"] in
  {
    name = "non_cap_exp_" ^ name;
    attrs = "[non_cap_expI]";
    assms;
    stmts = ["non_cap_exp (" ^ call ^ ")"];
    proof = "(" ^ unfold_method isa id name [] ^ "; non_cap_expI)";
    using;
    unfolding = [];
  }
  |> apply_lemma_override isa id "non_cap_exp"

let non_mem_exp_lemma isa id =
  let f, name, call = get_fun_info isa id in
  {
    name = "non_mem_exp_" ^ name;
    attrs = "[non_mem_expI]";
    assms = [];
    stmts = ["non_mem_exp (" ^ call ^ ")"];
    proof = "(" ^ unfold_method isa id name [] ^ "; non_mem_expI)";
    using = [];
    unfolding = [];
  }
  |> apply_lemma_override isa id "non_mem_exp"

let no_reg_writes_to_lemma no_exc isa id =
  let extra_renames = arg_renames ["Rs"] in
  let f, name, call = get_fun_info isa ~extra_renames id in
  (* Restricting attention to special capability registers for now *)
  let regs_written = if no_exc then f.trans_regs_written_no_exc else f.trans_regs_written in
  let regs = IdSet.elements (IdSet.diff (write_checked_regs isa) regs_written) in
  let reg_names = List.map (fun r -> "''" ^ string_of_id r ^ "''") regs in
  (* let get_arg_assm i r = if (is_ref_typ r && not (is_cap_typ isa (base_typ_of isa r))) then ["name arg" ^ string_of_int i ^ " \\<notin> Rs"] else [] in *)
  let assm =
    if IdSet.is_empty regs_written then ""
    else "Rs \\<subseteq> {" ^ String.concat ", " reg_names ^ "} \\<Longrightarrow> "
    (* @ List.concat (List.mapi get_arg_assm f.arg_typs) *)
  in
  let exc_prefix = if no_exc then "runs_" else "" in
  {
    name = exc_prefix ^ "no_reg_writes_to_" ^ name;
    attrs = "[" ^ exc_prefix ^ "no_reg_writes_toI, simp]";
    assms = [];
    stmts = [assm ^ exc_prefix ^ "no_reg_writes_to Rs (" ^ call ^ ")"];
    unfolding = [];
    using = [];
    proof = "(" ^ unfold_method ~extra_renames isa id name ["bind_assoc"] ^ "; no_reg_writes_toI)";
  }
  |> apply_lemma_override isa id (exc_prefix ^ "no_reg_writes_to")

(* We (currently) only need register write footprints of functions that have
   some capability effects and are called in a block before reads of specific
   registers *)

type footprint_requirements = { needed_footprints : IdSet.t; called_cap_funs : IdSet.t; checked_reads : IdSet.t }

let no_requirements = { needed_footprints = IdSet.empty; called_cap_funs = IdSet.empty; checked_reads = IdSet.empty }

let join_requirements r1 r2 =
  {
    needed_footprints = IdSet.union r1.needed_footprints r2.needed_footprints;
    called_cap_funs = IdSet.union r1.called_cap_funs r2.called_cap_funs;
    checked_reads = IdSet.union r1.checked_reads r2.checked_reads;
  }

let fun_requirements isa id =
  if Bindings.mem id isa.fun_infos then (
    let f, _, _ = get_fun_info isa id in
    {
      needed_footprints = IdSet.empty;
      called_cap_funs = (if effectful f then IdSet.singleton id else IdSet.empty);
      checked_reads = IdSet.inter (write_checked_regs isa) f.trans_regs_read;
    }
  )
  else no_requirements

(* Always generate footprints for effectful functions used in loops (the
 * algorithm below that checks sequences of statements inside blocks for
 * required footprints might otherwise miss those) *)
let loop_requirements r = { r with needed_footprints = IdSet.union r.needed_footprints r.called_cap_funs }

let is_loop_combinator id =
  let combinators = IdSet.of_list (List.map mk_id ["foreach#"; "while#"; "until#"; "while#t"; "until#t"]) in
  IdSet.mem id combinators

let join_fun_arg_requirements isa id rs =
  let r = List.fold_left join_requirements (fun_requirements isa id) rs in
  if is_loop_combinator id then loop_requirements r else r

let reg_requirements isa id =
  { no_requirements with checked_reads = IdSet.inter (write_checked_regs isa) (IdSet.singleton id) }

let check_requirements left right =
  let needed_footprints = if IdSet.is_empty right.checked_reads then IdSet.empty else left.called_cap_funs in
  let r = join_requirements left right in
  { r with needed_footprints = IdSet.union r.needed_footprints needed_footprints }

let requirements_alg isa =
  {
    (Rewriter.pure_exp_alg no_requirements join_requirements) with
    e_id = reg_requirements isa;
    e_app = (fun (id, rs) -> join_fun_arg_requirements isa id rs);
    e_block = (fun rs -> List.fold_right check_requirements rs no_requirements);
    e_loop = (fun (_, _, r_cond, r_body) -> join_requirements r_cond (loop_requirements r_body));
    e_for = (fun (_, r1, r2, r3, _, r_body) -> List.fold_left join_requirements (loop_requirements r_body) [r1; r2; r3]);
    e_let = (fun (_, r1, r2) -> check_requirements r1 r2);
    e_internal_plet = (fun (r1, r2, r3) -> List.fold_right check_requirements [r1; r2; r3] no_requirements);
    pat_when = (fun (r1, r2, r3) -> List.fold_right check_requirements [r1; r2; r3] no_requirements);
  }

let exp_requirements isa = Rewriter.fold_exp (requirements_alg isa)
let pexp_requirements isa = Rewriter.fold_pexp (requirements_alg isa)
let funcl_requirements isa = function Ast.FCL_aux (Ast.FCL_funcl (_, funcl), _) -> pexp_requirements isa funcl

let add_needed_footprints isa needed_funs def =
  match funcls_of_def def with
  | Some (_, funcls) ->
      let rs = List.map (funcl_requirements isa) funcls in
      let r = List.fold_left join_requirements no_requirements rs in
      IdSet.union needed_funs r.needed_footprints
  | None -> needed_funs

let needed_footprints isa =
  let ids = List.fold_left (add_needed_footprints isa) isa.needed_footprints isa.ast.defs in
  (* Add dependencies *)
  let open Callgraph in
  let nodes = List.map (fun id -> Function id) (IdSet.elements ids) in
  let g = graph_of_ast isa.ast in
  let nodes' = G.reachable (NodeSet.of_list nodes) NodeSet.empty g in
  let ids_of_node = function Function id -> [id] | _ -> [] in
  let ids' = List.concat (List.map ids_of_node (NodeSet.elements nodes')) in
  IdSet.union ids (IdSet.inter (IdSet.of_list ids') (effectful_funs isa))

let has_override isa id l =
  match Bindings.find_opt id isa.lemma_overrides with Some overrides -> StringMap.mem l overrides | None -> false

let has_system_access_checks isa f = ids_overlap isa.system_access_checks f.trans_calls

let return_caps_derivable_lemma for_fetch isa id =
  let extra_renames = arg_renames ["s"; "t"; "c"] in
  let f, name, call = get_fun_info ~extra_renames isa id in
  let priv_cap_regs_read =
    if ids_overlap isa.system_access_checks f.trans_calls then IdSet.empty
    else IdSet.inter isa.read_privileged_regs f.trans_regs_read_no_exc
  in
  let nonpriv_cap_regs_read = IdSet.inter (IdSet.diff (special_regs isa) (privileged_regs isa)) f.trans_regs_read in
  let cap_regs_read = IdSet.union priv_cap_regs_read nonpriv_cap_regs_read in
  let cap_reg_names = List.map (fun r -> "''" ^ string_of_id r ^ "''") (IdSet.elements cap_regs_read) in
  let get_arg_assm i (arg, r) =
    if is_cap_typ isa (base_typ_of isa r) then
      [mangle_arg_name ~extra_renames isa id arg ^ " \\<in> derivable_caps s \\<Longrightarrow> "]
    else []
  in
  let arg_assm = String.concat "" (List.concat (List.mapi get_arg_assm f.args)) in
  let access_assm =
    if IdSet.is_empty cap_regs_read then ""
    else "{" ^ String.concat ", " cap_reg_names ^ "} \\<subseteq> accessible_regs s \\<Longrightarrow> "
  in
  let sysreg_assms = if has_system_access_checks isa f then "sysreg_trace_assms s t \\<Longrightarrow> " else "" in
  let next_state, next_stateI =
    if is_cap_fun isa f then ("(run s t)", "") else ("s", "non_cap_exp_derivable_insert_run, ")
  in
  {
    name = name ^ "_derivable";
    attrs = "[derivable_capsE]";
    assms = [];
    stmts =
      [
        "Run (" ^ call ^ ") t c \\<Longrightarrow> " ^ arg_assm ^ access_assm ^ sysreg_assms
        ^ "c \\<in> derivable_caps " ^ next_state;
      ];
    unfolding = [];
    using = [];
    proof = "(" ^ next_stateI ^ unfold_method ~extra_renames isa id name [] ^ "; derivable_capsI)";
  }
  |> apply_lemma_override isa id
       (if for_fetch && has_override isa id "derivable_caps_fetch" then "derivable_caps_fetch" else "derivable_caps")

let rec arg_assms_of_nc arg_kids nc =
  let open Ast in
  let opt_binop l op r = match (l, r) with Some l, Some r -> Some (l ^ " " ^ op ^ " " ^ r) | _, _ -> None in
  let rec arg_nexp nexp =
    match unaux_nexp nexp with
    | Nexp_var kid when KBindings.mem kid arg_kids -> Some (KBindings.find kid arg_kids)
    | Nexp_constant i -> Some (Nat_big_num.to_string i)
    | Nexp_times (n1, n2) -> opt_binop (arg_nexp n1) "*" (arg_nexp n2)
    | Nexp_sum (n1, n2) -> opt_binop (arg_nexp n1) "+" (arg_nexp n2)
    | Nexp_minus (n1, n2) -> opt_binop (arg_nexp n1) "-" (arg_nexp n2)
    | _ -> None
  in
  let arg_typ_arg = function A_aux (A_nexp n, _) -> arg_nexp n | _ -> None in
  match unaux_constraint nc with
  | NC_equal (a1, a2) -> opt_binop (arg_typ_arg a1) "=" (arg_typ_arg a2)
  | NC_not_equal (a1, a2) -> opt_binop (arg_typ_arg a1) "\\<noteq>" (arg_typ_arg a2)
  | NC_ge (n1, n2) -> opt_binop (arg_nexp n1) "\\<ge>" (arg_nexp n2)
  | NC_gt (n1, n2) -> opt_binop (arg_nexp n1) ">" (arg_nexp n2)
  | NC_le (n1, n2) -> opt_binop (arg_nexp n1) "\\<le>" (arg_nexp n2)
  | NC_lt (n1, n2) -> opt_binop (arg_nexp n1) "<" (arg_nexp n2)
  | NC_set (n, nums) ->
      let set = "{" ^ String.concat ", " (List.map Nat_big_num.to_string nums) ^ "}" in
      Option.map (fun n -> n ^ " \\<in> " ^ set) (arg_nexp n)
  | NC_or (nc1, nc2) -> opt_binop (arg_assms_of_nc arg_kids nc1) "\\<or>" (arg_assms_of_nc arg_kids nc2)
  | NC_and (nc1, nc2) -> opt_binop (arg_assms_of_nc arg_kids nc1) "\\<and>" (arg_assms_of_nc arg_kids nc2)
  | _ -> None

let arg_assms_of_typquant env arg_kids tq =
  snd (quant_split tq)
  |> List.map (Type_check.Env.expand_constraint_synonyms env)
  |> List.concat_map constraint_conj
  |> List.filter_map (arg_assms_of_nc arg_kids)

(* Expressions for the type-level integer variables of the arguments of a function (and
   equations between them), and the resulting assumptions from its type quantifier *)
let arg_kids_assms ?(extra_renames = Bindings.empty) isa id env f =
  let add_arg_kid (i, arg_kids, kid_eqs) (arg_id, arg_typ) =
    let new_kid =
      match Type_check.destruct_numeric arg_typ with
      | Some ([], _, Ast.Nexp_aux (Ast.Nexp_var kid, _)) -> Some (kid, mangle_arg_name ~extra_renames isa id arg_id)
      | _ -> (
          match get_kid_itself arg_typ with
          | Some kid -> Some (kid, "int LENGTH(" ^ string_of_kid kid ^ ")")
          | _ -> (
              match bitvector_kid env arg_typ with
              | Some kid -> Some (kid, "int (size " ^ mangle_arg_name ~extra_renames isa id arg_id ^ ")")
              | _ -> None
            )
        )
    in
    match new_kid with
    | Some (kid, exp) when KBindings.mem kid arg_kids ->
        let assm = exp ^ " = " ^ KBindings.find kid arg_kids in
        (i + 1, arg_kids, assm :: kid_eqs)
    | Some (kid, exp) -> (i + 1, KBindings.add kid exp arg_kids, kid_eqs)
    | _ -> (i + 1, arg_kids, kid_eqs)
  in
  let _, arg_kids, eq_assms = List.fold_left add_arg_kid (0, KBindings.empty, []) f.args in
  (arg_kids, eq_assms, arg_assms_of_typquant env arg_kids f.typquant)

let traces_enabled_lemma mem for_fetch isa id =
  let extra_renames = arg_renames ["s"] in
  let env = get_fun_env isa id in
  let f, name, call = get_fun_info ~annot_kids:true ~extra_renames isa id in
  let priv_cap_regs_read =
    if ids_overlap isa.system_access_checks f.trans_calls then IdSet.empty
    else
      IdSet.union
        (IdSet.inter isa.read_privileged_regs f.trans_regs_read_no_exc)
        (IdSet.inter (IdSet.diff isa.read_privileged_regs isa.read_exception_regs) f.trans_regs_read)
  in
  let priv_regs_written =
    if ids_overlap isa.system_access_checks f.trans_calls then IdSet.empty
    else
      IdSet.union
        (IdSet.inter isa.write_privileged_regs f.trans_regs_written_no_exc)
        (IdSet.inter (IdSet.diff isa.write_privileged_regs isa.write_exception_regs) f.trans_regs_written)
  in
  let nonpriv_cap_regs_read = IdSet.inter (IdSet.diff (special_regs isa) (privileged_regs isa)) f.trans_regs_read in
  let cap_regs_read = IdSet.union priv_cap_regs_read nonpriv_cap_regs_read in
  let reg_names_of rs = List.map (fun r -> "''" ^ string_of_id r ^ "''") (IdSet.elements rs) in
  let cap_reg_names = reg_names_of cap_regs_read in
  let cap_assm =
    if
      IdSet.subset cap_regs_read isa.read_privileged_regs
      && (not (writes isa.cap_regs f))
      && (not (IdSet.is_empty cap_regs_read))
      && not mem
    then (
      (* The register read axiom allows reading privileged registers in the exception case (ex_traces), although that is not sufficient
       * to allow use of the read capabilities for general purposes, only for writing the PCC *)
      let ex_regs = reg_names_of (IdSet.inter cap_regs_read isa.read_exception_regs) in
      let other_regs = reg_names_of (IdSet.diff cap_regs_read isa.read_exception_regs) in
      ( if ex_regs = [] then []
        else ["{" ^ String.concat ", " cap_reg_names ^ "} \\<subseteq> accessible_regs s \\<or> ex_traces"]
      )
      @ if other_regs = [] then [] else ["{" ^ String.concat ", " cap_reg_names ^ "} \\<subseteq> accessible_regs s"]
    )
    else if
      ids_overlap cap_regs_read isa.read_privileged_regs || (writes isa.cap_regs f && not (IdSet.is_empty cap_regs_read))
    then ["{" ^ String.concat ", " cap_reg_names ^ "} \\<subseteq> accessible_regs s"]
    else []
  in
  let tracked_regs_read = IdSet.inter isa.unwritten_assm_regs f.trans_regs_read in
  let tracked_assm =
    if IdSet.is_empty tracked_regs_read || mem then []
    else ["{" ^ String.concat ", " (reg_names_of tracked_regs_read) ^ "} \\<subseteq> unwritten_tracked_regs s"]
  in
  let asr_assm =
    if IdSet.is_empty priv_regs_written || mem then []
    else if IdSet.subset priv_regs_written isa.write_exception_regs then ["system_reg_access s \\<or> ex_traces"]
    else ["system_reg_access s"]
  in
  let cap_arg_assms =
    if has_mem_eff f || writes isa.cap_regs f then
      List.concat
        (List.mapi
           (fun i (a, t) ->
             if is_cap_typ isa t then [mangle_arg_name ~extra_renames isa id a ^ " \\<in> derivable_caps s"] else []
           )
           f.args
        )
    else []
  in
  let arg_kids, eq_assms, tq_assms = arg_kids_assms ~extra_renames isa id env f in
  let arg_assms = cap_arg_assms @ tq_assms in
  let is_kid_bitvector kid typ =
    match bitvector_kid env typ with Some kid' -> Kid.compare kid kid' = 0 | None -> false
  in
  let ret_typ_assm =
    match bitvector_kid env f.ret_typ with
    | Some kid when KBindings.mem kid arg_kids && not (List.exists (is_kid_bitvector kid) (arg_typs f)) ->
        ["int LENGTH(" ^ string_of_kid kid ^ ") = " ^ KBindings.find kid arg_kids]
    | _ -> []
  in
  let has_invoked_regs =
    Bindings.mem id isa.invoked_code_reg || Bindings.mem id isa.invoked_data_reg
    || Bindings.mem id isa.invoked_indirect_reg
  in
  let invoked_code_reg_assms =
    match Bindings.find_opt id isa.invoked_code_reg with
    | Some reg -> if mem then [] else ["invoked_code_reg = " ^ reg]
    | None -> if has_invoked_regs then ["invoked_code_reg = None"] else []
  in
  let invoked_data_reg_assms =
    match Bindings.find_opt id isa.invoked_data_reg with
    | Some reg -> if mem then [] else ["invoked_data_reg = " ^ reg]
    | None -> if has_invoked_regs then ["invoked_data_reg = None"] else []
  in
  let invoked_indirect_assms =
    match Bindings.find_opt id isa.invoked_indirect_reg with
    | Some reg -> ["invoked_indirect_reg = " ^ reg]
    | None when has_invoked_regs -> ["\\<not>invokes_indirect_caps"]
    | None -> if IdSet.disjoint f.trans_calls isa.cap_load_funs then [] else ["\\<not>invokes_indirect_caps"]
  in
  let load_auth_assms =
    match Bindings.find_opt id isa.load_auth with
    | Some reg -> ["load_auth = Some (" ^ reg ^ ")"]
    | None ->
        if IdSet.disjoint f.trans_calls (IdSet.union isa.load_funs isa.cap_load_funs) then [] else ["load_auth = None"]
  in
  let assms =
    cap_assm @ tracked_assm @ asr_assm @ arg_assms @ eq_assms @ ret_typ_assm @ invoked_code_reg_assms
    @ invoked_data_reg_assms @ invoked_indirect_assms @ load_auth_assms
  in
  let using = if assms = [] then "" else " assms: assms" in
  let override =
    let base = "traces_enabled" ^ if mem then "_mem" else "" in
    let fetch = base ^ "_fetch" in
    if for_fetch && has_override isa id fetch then fetch else base
  in
  {
    name = "traces_enabled_" ^ name;
    attrs = "[traces_enabledI]";
    assms;
    unfolding = (if IdSet.mem id isa.fun_defs then [] else [name ^ "_def"; "bind_assoc"]);
    using = [];
    stmts = ["traces_enabled (" ^ call ^ ") s"];
    proof =
      ( if IdSet.mem id isa.fun_defs then
          "(" ^ unfold_method ~extra_renames isa id name ["bind_assoc"] ^ "; traces_enabledI" ^ using ^ ")"
        else "(traces_enabledI" ^ using ^ ")"
      );
  }
  |> apply_lemma_override isa id override

(* let find_strings x m = try StringMap.find x m with Not_found -> StringSet.empty

let trans_calls =
  let add_calls cs (f : fun_info) = StringMap.add f.name (StringSet.fold (fun c cs' -> StringSet.union (find_strings c cs) cs') f.calls f.calls) cs in
  List.fold_left add_calls StringMap.empty fun_infos

let funs_called_by funs =
  let add_funs_called fs (f : fun_info) = StringSet.union fs (find_strings f.name trans_calls) in
  List.fold_left add_funs_called StringSet.empty funs

let regs_used =
  let add_used_regs regs f =
    StringSet.union regs (StringSet.union f.regs_read f.regs_written)
  in
  StringSet.diff (List.fold_left add_used_regs StringSet.empty fun_infos) conf_regs *)

let non_cap_regs_lemma isa : lemma =
  let regs = State.find_registers isa.ast.defs |> List.map (fun (_, id, _) -> id) |> IdSet.of_list in
  let non_cap_regs = IdSet.elements (IdSet.diff regs isa.cap_regs) in
  let stmts = List.map (fun r -> "non_cap_reg " ^ mangle_reg_ref isa r) non_cap_regs in
  {
    name = "non_cap_regsI";
    attrs = "[intro, simp]";
    assms = [];
    unfolding = [];
    using = [];
    stmts;
    proof = "(auto simp: non_cap_reg_def register_defs)";
  }

let read_non_cap_regs_lemma isa : lemma =
  let regs = State.find_registers isa.ast.defs |> List.map (fun (_, id, _) -> id) |> IdSet.of_list in
  let non_cap_regs = IdSet.elements (IdSet.diff regs (IdSet.union isa.cap_regs isa.read_privileged_regs)) in
  let stmts = List.map (fun r -> "non_cap_exp (read_reg " ^ mangle_reg_ref isa r ^ ")") non_cap_regs in
  {
    name = "non_cap_exp_read_non_cap_regs";
    attrs = "[non_cap_expI]";
    assms = [];
    unfolding = [];
    using = [];
    stmts;
    proof = "(intro non_cap_exp_read_non_cap_reg non_cap_regsI; auto simp: register_defs)+";
  }

let write_non_cap_regs_lemma isa : lemma =
  let regs = State.find_registers isa.ast.defs |> List.map (fun (_, id, _) -> id) |> IdSet.of_list in
  let non_cap_regs =
    IdSet.elements (IdSet.diff regs (IdSet.union isa.cap_regs (IdSet.union isa.write_privileged_regs isa.tracked_regs)))
  in
  let stmts = List.map (fun r -> "\\<And>v. non_cap_exp (write_reg " ^ mangle_reg_ref isa r ^ " v)") non_cap_regs in
  {
    name = "non_cap_exp_write_non_cap_regs";
    attrs = "[non_cap_expI]";
    assms = [];
    unfolding = [];
    using = [];
    stmts;
    proof = "(intro non_cap_exp_write_non_cap_reg non_cap_regsI; auto simp: register_defs)+";
  }

let write_regs_lemma isa =
  let stmt r =
    let var, cap_assm =
      if IdSet.mem r isa.cap_regs then ("c", "c \\<in> derivable_caps s \\<Longrightarrow> ") else ("v", "")
    in
    let asr_assm =
      if IdSet.mem r isa.write_privileged_regs then
        if IdSet.mem r isa.write_exception_regs then "system_reg_access s \\<or> ex_traces \\<Longrightarrow> "
        else "system_reg_access s \\<Longrightarrow> "
      else ""
    in
    "\\<And>" ^ var ^ ". " ^ cap_assm ^ asr_assm ^ "traces_enabled (write_reg " ^ mangle_reg_ref isa r ^ " " ^ var
    ^ ") s"
  in
  let regs = IdSet.elements (IdSet.union isa.cap_regs (IdSet.union isa.write_privileged_regs isa.tracked_regs)) in
  let stmts = List.map stmt regs in
  {
    name = "traces_enabled_write_regs";
    attrs = "[traces_enabledI]";
    assms = [];
    unfolding = [];
    using = [];
    stmts;
    proof = "(intro traces_enabled_write_reg; auto simp: register_defs derivable_caps_def)+";
  }

let read_regs_lemma isa =
  let stmt r =
    let asr_assm =
      if IdSet.mem r isa.read_privileged_regs then
        if IdSet.mem r isa.read_exception_regs then "system_reg_access s \\<or> ex_traces \\<Longrightarrow> "
        else "system_reg_access s \\<Longrightarrow> "
      else ""
    in
    asr_assm ^ "traces_enabled (read_reg " ^ mangle_reg_ref isa r ^ ") s"
  in
  (*let regs = State.find_registers isa.ast |> List.map snd in*)
  let regs = IdSet.elements (IdSet.union isa.cap_regs isa.read_privileged_regs) in
  let stmts = List.map stmt regs in
  {
    name = "traces_enabled_read_regs";
    attrs = "[traces_enabledI]";
    assms = [];
    unfolding = [];
    using = [];
    stmts;
    proof = "(intro traces_enabled_read_reg; auto simp: register_defs)+";
  }

let read_cap_regs_derivable_lemma isa =
  let stmt r =
    "\\<And>t c s. Run (read_reg " ^ mangle_reg_ref isa r ^ ") t c"
    ^ ( if IdSet.mem r (special_regs isa) then
          " \\<Longrightarrow> {''" ^ string_of_id r ^ "''} \\<subseteq> accessible_regs s"
        else ""
      )
    ^ " \\<Longrightarrow> c \\<in> derivable_caps (run s t)"
  in
  let stmts = List.map stmt (IdSet.elements isa.cap_regs) in
  {
    name = "read_cap_regs_derivable";
    attrs = "[derivable_capsE]";
    assms = [];
    unfolding = [];
    using = [];
    stmts;
    proof = "(derivable_capsI elim: read_reg_derivable simp: register_defs)+";
  }

let exp_fails_lemma isa id =
  let f, name, call = get_fun_info isa id in
  {
    name = "exp_fails_" ^ name;
    attrs = "[simp]";
    assms = [];
    unfolding = (if IdSet.mem id isa.fun_defs then [] else [name ^ "_def"; "bind_assoc"]);
    using = [];
    stmts = ["exp_fails (" ^ call ^ ")"];
    proof =
      ( if IdSet.mem id isa.fun_defs then
          "(" ^ unfold_method isa id name ["bind_assoc"] ^ "; auto elim!: Run_bindE Run_ifE Run_letE)"
        else "(auto elim!: Run_bindE Run_ifE Run_letE)"
      );
  }
  |> apply_lemma_override isa id "exp_fails"

(* Glob-style matching of a type pattern, where "*" matches any string *)
let rec glob_match p i s j =
  if i = String.length p then j = String.length s
  else if p.[i] = '*' then glob_match p (i + 1) s j || (j < String.length s && glob_match p i s (j + 1))
  else j < String.length s && p.[i] = s.[j] && glob_match p (i + 1) s (j + 1)

let typ_matches pattern typ = glob_match pattern 0 (string_of_typ typ) 0

let return_lemma isa pred meth id =
  let f, name, call = get_fun_info ~annot_kids:true isa id in
  let _, eq_assms, tq_assms = arg_kids_assms isa id (get_fun_env isa id) f in
  let assms = String.concat "" (List.map (fun a -> a ^ " \\<Longrightarrow> ") (eq_assms @ tq_assms)) in
  {
    name = pred ^ "_" ^ name;
    (* Pure functions: the predicate holds for their result (for any trace) *)
    attrs = (if effectful f then "[" ^ pred ^ "I]" else "[simp]");
    assms = [];
    unfolding = [];
    using = [];
    stmts =
      ( if effectful f then ["Run (" ^ call ^ ") t r \\<Longrightarrow> " ^ assms ^ pred ^ " t r"]
        else [assms ^ pred ^ " t (" ^ call ^ ")"]
      );
    proof = "(" ^ unfold_method isa id name ["bind_assoc"] ^ "; " ^ meth ^ ")";
  }
  |> apply_lemma_override isa id pred

let preserves_invariant_lemma isa id =
  let f, name, call = get_fun_info isa id in
  {
    name = name ^ "_preserves_invariant";
    attrs = "[runs_preserve_invariantI]";
    assms = [];
    stmts = ["runs_preserve_invariant (liftS (" ^ call ^ ")) cheri_invariant"];
    proof = "(" ^ unfold_method isa id name ["bind_assoc"; "liftState_simp"; "comp_def"] ^ "; preserves_invariantI)";
    using = [];
    unfolding = [];
  }
  |> apply_lemma_override isa id "preserves_invariant"

let non_inv_reg_writes_preserve_inv_lemma isa =
  let stmt r = "\\<And>v. runs_preserve_invariant (liftS (write_reg " ^ mangle_reg_ref isa r ^ " v)) cheri_invariant" in
  let regs =
    State.find_registers isa.ast.defs
    |> List.map (fun (_, id, _) -> id)
    |> List.filter (fun r -> not (IdSet.mem r isa.inv_regs))
  in
  let stmts = List.map stmt regs in
  {
    name = "non_inv_reg_writes_preserve_invariant";
    attrs = "";
    assms = [];
    unfolding = [];
    using = [];
    stmts;
    proof = "(non_inv_reg_writes_preserve_cheri_invariant)+";
  }

let output_line chan l =
  output_string chan l;
  output_string chan "\n"

let funs isa = List.filter (fun id -> not (IdSet.mem id isa.skip_funs)) (fun_ids isa.ast)
let filter_funs isa p = List.filter (fun id -> p id (Bindings.find id isa.fun_infos)) (funs isa)

let get_fun_deps isa id = match Bindings.find_opt id isa.fun_infos with Some f -> f.trans_calls | None -> IdSet.empty

let execute_deps isa =
  IdSet.fold (fun id deps -> IdSet.union (get_fun_deps isa id) deps) isa.execute_funs isa.execute_funs
let fetch_deps isa = IdSet.fold (fun id deps -> IdSet.union (get_fun_deps isa id) deps) isa.fetch_funs isa.fetch_funs
let is_fetch_fun isa id = if IdSet.is_empty isa.fetch_funs then true else IdSet.mem id (fetch_deps isa)
let is_execute_fun isa id = if IdSet.is_empty isa.execute_funs then true else IdSet.mem id (execute_deps isa)

let generate_lemma_for_fun l isa id =
  match Bindings.find_opt id isa.skip_lemmas with Some ls -> not (StringSet.mem l ls) | None -> true
let filter_funs_for_lemma l isa p = filter_funs isa (fun id f -> generate_lemma_for_fun l isa id && p id f)

let output_cap_lemmas chan (isa : isa) =
  let exc_funs = exception_funs isa.ast in
  let needed_fps = needed_footprints isa in
  output_line chan "section \\<open>Generated helper lemmas\\<close>";
  output_line chan "";
  output_line chan "theory CHERI_Gen_Lemmas";
  output_line chan ("imports " ^ String.concat " " isa.gen_lemmas_imports);
  output_line chan "begin";
  output_line chan "";
  output_line chan "declare register_defs[simp_rules_add subset_assms_simp]";
  output_line chan "";

  filter_funs_for_lemma "exp_fails" isa (fun id f -> IdSet.mem id exc_funs && effectful f)
  |> List.map (exp_fails_lemma isa)
  |> List.map format_lemma
  |> List.iter (output_line chan);

  (* Lemmas of all kinds in one pass over the functions, which are in dependency order *)
  filter_funs isa (fun _ _ -> true)
  |> List.concat_map (fun id ->
      let f = Bindings.find id isa.fun_infos in
      List.filter_map
        (fun (typ, pred, meth) ->
          if typ_matches typ f.ret_typ && generate_lemma_for_fun pred isa id then Some (return_lemma isa pred meth id)
          else None
        )
        isa.return_lemmas
  )
  |> List.map format_lemma
  |> List.iter (output_line chan);

  output_line chan "";

  filter_funs_for_lemma "no_reg_writes_to" isa (fun id f ->
      (not (IdSet.subset (write_checked_regs isa) f.trans_regs_written)) && IdSet.mem id needed_fps
  )
  |> List.map (no_reg_writes_to_lemma false isa)
  |> List.map format_lemma
  |> List.iter (output_line chan);

  let output_runs_no_reg_writes_to id f =
    let non_written_regs = IdSet.diff (write_checked_regs isa) f.trans_regs_written in
    let non_written_regs_no_exc = IdSet.diff (write_checked_regs isa) f.trans_regs_written_no_exc in
    let no_writes_no_exc = IdSet.is_empty f.trans_regs_written_no_exc && not (IdSet.is_empty f.trans_regs_written) in
    (no_writes_no_exc
    || not (IdSet.is_empty non_written_regs_no_exc || IdSet.equal non_written_regs non_written_regs_no_exc)
    )
    && IdSet.mem id needed_fps
  in
  filter_funs_for_lemma "runs_no_reg_writes_to" isa output_runs_no_reg_writes_to
  |> List.map (no_reg_writes_to_lemma true isa)
  |> List.map format_lemma
  |> List.iter (output_line chan);

  output_line chan "";

  output_line chan ("context " ^ isa.name ^ "_Axiom_Automaton");
  output_line chan "begin";
  output_line chan "";

  output_line chan (format_lemma (non_cap_regs_lemma isa));
  output_line chan (format_lemma (read_non_cap_regs_lemma isa));
  output_line chan (format_lemma (write_non_cap_regs_lemma isa));

  (*output_line chan  "lemmas non_cap_exp_rw_non_cap_reg[non_cap_expI] =";
  output_line chan  "  non_cap_regsI[THEN non_cap_exp_read_non_cap_reg]";
  output_line chan  "  non_cap_regsI[THEN non_cap_exp_write_non_cap_reg]";
  output_line chan  "";*)
  filter_funs_for_lemma "non_cap_exp" isa (fun id f -> (not (is_cap_fun isa f)) && effectful f)
  |> List.map (non_cap_exp_lemma isa)
  |> List.map format_lemma
  |> List.iter (output_line chan);

  output_line chan "";
  output_line chan (format_lemma (read_cap_regs_derivable_lemma isa));
  output_line chan "";

  filter_funs_for_lemma "derivable_caps" isa (fun id f ->
      returns_cap isa f && effectful f
      && (not (has_system_access_checks isa f))
      && (is_execute_fun isa id || IdSet.is_empty isa.fetch_funs)
  )
  |> List.map (return_caps_derivable_lemma false isa)
  |> List.map format_lemma
  |> List.iter (output_line chan);

  if (not (IdSet.is_empty isa.fetch_funs)) && not (IdSet.is_empty isa.execute_funs) then (
    output_line chan "end";
    output_line chan "";
    output_line chan ("context " ^ isa.name ^ "_Instr_Axiom_Automaton");
    output_line chan "begin";
    output_line chan ""
  );

  filter_funs_for_lemma "derivable_caps" isa (fun id f ->
      returns_cap isa f && effectful f && has_system_access_checks isa f
      && (is_execute_fun isa id || IdSet.is_empty isa.fetch_funs)
  )
  |> List.map (return_caps_derivable_lemma false isa)
  |> List.map format_lemma
  |> List.iter (output_line chan);

  if (not (IdSet.is_empty isa.fetch_funs)) && not (IdSet.is_empty isa.execute_funs) then (
    output_line chan "";
    output_line chan "end";
    output_line chan "";
    output_line chan ("context " ^ isa.name ^ "_Fetch_Axiom_Automaton");
    output_line chan "begin";
    output_line chan "";

    filter_funs_for_lemma "derivable_caps" isa (fun id f ->
        returns_cap isa f && effectful f && has_system_access_checks isa f && is_fetch_fun isa id
    )
    |> List.map (return_caps_derivable_lemma true isa)
    |> List.map format_lemma
    |> List.iter (output_line chan)
  );

  output_line chan "";
  output_line chan "end";
  output_line chan "";
  output_line chan "end"

let output_cap_props chan (isa : isa) =
  let separate_fetch = (not (IdSet.is_empty isa.fetch_funs)) && not (IdSet.is_empty isa.execute_funs) in
  let context = isa.name ^ (if separate_fetch then "_Instr" else "") ^ "_Write_Cap_Automaton" in

  output_line chan "section \\<open>Generated instruction monotonicity proofs\\<close>";
  output_line chan "";
  output_line chan "theory CHERI_Cap_Properties";
  output_line chan ("imports " ^ String.concat " " isa.properties_imports);
  output_line chan "begin";
  output_line chan "";

  output_line chan ("context " ^ context);
  output_line chan "begin";
  output_line chan "";

  output_line chan (format_lemma (write_regs_lemma isa));
  output_line chan (format_lemma (read_regs_lemma isa));

  output_line chan "";

  output_line chan
    "lemmas non_cap_exp_traces_enabled[traces_enabledI] = non_cap_expI[THEN non_cap_exp_traces_enabledI]\n";
  output_line chan "";

  filter_funs_for_lemma "traces_enabled" isa (fun id f ->
      is_cap_fun isa f && (is_execute_fun isa id || IdSet.is_empty isa.fetch_funs)
  )
  |> List.map (traces_enabled_lemma false false isa)
  |> List.map format_lemma
  |> List.iter (output_line chan);

  output_line chan "end";
  output_line chan "";
  output_line chan "end"

let output_mem_props chan (isa : isa) =
  let separate_fetch = (not (IdSet.is_empty isa.fetch_funs)) && not (IdSet.is_empty isa.execute_funs) in
  let mem_context = isa.name ^ (if separate_fetch then "_Instr" else "") ^ "_Mem_Automaton" in

  output_line chan "section \\<open>Generated instruction memory check proofs\\<close>";
  output_line chan "";
  output_line chan "theory CHERI_Mem_Properties";
  output_line chan ("imports " ^ String.concat " " isa.properties_imports);
  output_line chan "begin";
  output_line chan "";

  output_line chan ("context " ^ isa.name ^ "_Axiom_Automaton");
  output_line chan "begin";
  output_line chan "";

  filter_funs_for_lemma "non_mem_exp" isa (fun id f -> (is_cap_fun isa f || has_ref_args f) && not (has_mem_eff f))
  |> List.map (non_mem_exp_lemma isa)
  |> List.map format_lemma
  |> List.iter (output_line chan);

  output_line chan "end";
  output_line chan "";
  output_line chan ("context " ^ mem_context);
  output_line chan "begin";
  output_line chan "";

  output_line chan
    "lemmas non_cap_exp_traces_enabled[traces_enabledI] = non_cap_expI[THEN non_cap_exp_traces_enabledI]\n";
  output_line chan
    "lemmas non_mem_exp_traces_enabled[traces_enabledI] = non_mem_expI[THEN non_mem_exp_traces_enabledI]\n";
  output_line chan "";

  filter_funs_for_lemma "traces_enabled_mem" isa (fun id f ->
      has_mem_eff f && (is_execute_fun isa id || IdSet.is_empty isa.fetch_funs)
  )
  |> List.map (traces_enabled_lemma true false isa)
  |> List.map format_lemma
  |> List.iter (output_line chan);

  output_line chan "end";
  output_line chan "";
  output_line chan "end"

let output_fetch_props chan (isa : isa) =
  output_line chan "section \\<open>Generated instruction fetch proofs\\<close>";
  output_line chan "";
  output_line chan "theory CHERI_Fetch_Properties";
  output_line chan "imports CHERI_Mem_Properties";
  output_line chan "begin";
  output_line chan "";

  output_line chan ("context " ^ isa.name ^ "_Fetch_Write_Cap_Automaton");
  output_line chan "begin";
  output_line chan "";

  output_line chan (format_lemma (write_regs_lemma isa));
  output_line chan (format_lemma (read_regs_lemma isa));

  output_line chan "";

  output_line chan
    "lemmas non_cap_exp_traces_enabled[traces_enabledI] = non_cap_expI[THEN non_cap_exp_traces_enabledI]\n";
  output_line chan "";

  filter_funs_for_lemma "traces_enabled_fetch" isa (fun id f -> is_cap_fun isa f && is_fetch_fun isa id)
  |> List.map (traces_enabled_lemma false true isa)
  |> List.map format_lemma
  |> List.iter (output_line chan);

  output_line chan "end";
  output_line chan "";
  output_line chan ("context " ^ isa.name ^ "_Fetch_Mem_Automaton");
  output_line chan "begin";
  output_line chan "";

  output_line chan
    "lemmas non_cap_exp_traces_enabled[traces_enabledI] = non_cap_expI[THEN non_cap_exp_traces_enabledI]\n";
  output_line chan
    "lemmas non_mem_exp_traces_enabled[traces_enabledI] = non_mem_expI[THEN non_mem_exp_traces_enabledI]\n";
  output_line chan "";

  filter_funs_for_lemma "traces_enabled_mem_fetch" isa (fun id f -> has_mem_eff f && is_fetch_fun isa id)
  |> List.map (traces_enabled_lemma true true isa)
  |> List.map format_lemma
  |> List.iter (output_line chan);

  output_line chan "end";
  output_line chan "";
  output_line chan "end"

let output_inv_lemmas chan (isa : isa) =
  let needed_fps = needed_footprints isa in
  output_line chan "section \\<open>Invariant preservation\\<close>";
  output_line chan "";
  output_line chan "theory CHERI_Invariant";
  output_line chan ("imports " ^ String.concat " " isa.properties_imports);
  output_line chan "begin";
  output_line chan "";

  output_line chan (format_lemma (non_inv_reg_writes_preserve_inv_lemma isa));
  output_line chan "";
  output_line chan "lemmas non_inv_reg_writesS_preserve_invariant[runs_preserve_invariantI] =";
  output_line chan "  non_inv_reg_writes_preserve_invariant[unfolded liftState_simp]";
  output_line chan "";

  filter_funs_for_lemma "preserves_invariant" isa (fun id f ->
      effectful f && ids_overlap isa.inv_regs f.trans_regs_written_no_exc && IdSet.mem id needed_fps
  )
  |> List.map (preserves_invariant_lemma isa)
  |> List.map format_lemma
  |> List.iter (output_line chan);

  output_line chan "";
  output_line chan "end"

let output_file dir name output isa =
  let chan = open_out (Filename.concat dir name) in
  output chan isa;
  flush chan;
  close_out chan

let output_lemmas out_dir isa =
  output_file out_dir "CHERI_Gen_Lemmas.thy" output_cap_lemmas isa;
  output_file out_dir "CHERI_Cap_Properties.thy" output_cap_props isa;
  output_file out_dir "CHERI_Mem_Properties.thy" output_mem_props isa;
  if not (IdSet.is_empty isa.fetch_funs) then output_file out_dir "CHERI_Fetch_Properties.thy" output_fetch_props isa;
  if not (IdSet.is_empty isa.inv_regs) then output_file out_dir "CHERI_Invariant.thy" output_inv_lemmas isa
