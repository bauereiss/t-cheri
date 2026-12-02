theory Cheri_axioms_lemmas
imports Capabilities_lemmas Cheri_axioms
begin

locale Capability_ISA = Capabilities CC "sealed_clear_global ISA"
  for CC :: "'cap Capability_class"
  and ISA :: "('cap, 'abort, 'barrier, 'cache_op, 'fault, 'tlb_op, 'tstart, 'tend, 'mem_acc, 'pa::len, 'addr_space, 'regval, 'instr, 'e) isa" +
  fixes initial_caps :: "'cap set"

abbreviation "instr_trace instr t \<equiv> \<lparr>trace = t, trace_kind = Instr_Trace instr\<rparr>"
abbreviation "fetch_trace t \<equiv> \<lparr>trace = t, trace_kind = Fetch_Trace\<rparr>"

lemma trace_invokes_simps[simp]:
  "trace_invokes_code_caps ISA (instr_trace instr t) = instr_invokes_code_caps ISA instr t"
  "trace_invokes_code_caps ISA (fetch_trace t) = {}"
  "trace_invokes_data_caps ISA (instr_trace instr t) = instr_invokes_data_caps ISA instr t"
  "trace_invokes_data_caps ISA (fetch_trace t) = {}"
  "trace_invokes_indirect_caps ISA (instr_trace instr t) = instr_invokes_indirect_caps ISA instr t"
  "trace_invokes_indirect_caps ISA (fetch_trace t) = {}"
  by (auto simp: trace_invokes_code_caps_def trace_invokes_data_caps_def trace_invokes_indirect_caps_def)

declare event_at_idx_def[simp]

lemma reads_from_reg_at_idx_Some_iff[simp]:
  "reads_from_reg_at_idx i t = Some r \<longleftrightarrow> reads_from_reg (trace t ! i) = Some r \<and> i < length (trace t)"
  by (auto simp: reads_from_reg_at_idx_def bind_eq_Some_conv)

lemma reads_from_reg_SomeE[elim!]:
  assumes "reads_from_reg e = Some r"
  obtains v where "e = E_read_reg r v"
  using assms
  by (cases e) auto

lemma reads_from_reg_Some_iff:
  "reads_from_reg e = Some r \<longleftrightarrow> (\<exists>v. e = E_read_reg r v)"
  by (cases e) auto

lemma member_reads_reg_caps_at_idx_iff[simp]:
  "c \<in> reads_reg_caps_at_idx CC ISA i t \<longleftrightarrow>
   c \<in> reads_reg_caps CC (caps_of_regval ISA) (trace t ! i) \<and> i < length (trace t)"
  by (auto simp: reads_reg_caps_at_idx_def split: option.splits)

lemma member_reads_reg_caps_iff:
  "c \<in> reads_reg_caps CC c_of_r e \<longleftrightarrow>
   (\<exists>r v. e = E_read_reg r v \<and> c \<in> c_of_r v \<and> is_tagged_method CC c)"
  by (cases e) auto

lemma member_reads_reg_capsE[elim!]:
  assumes "c \<in> reads_reg_caps CC c_of_r e"
  obtains r v where "e = E_read_reg r v" and "c \<in> c_of_r v" and "is_tagged_method CC c"
  using assms
  by (auto simp: member_reads_reg_caps_iff)

lemma reads_reg_caps_Some_reads_mem_cap_None[simp]:
  assumes "c \<in> reads_reg_caps CC cor e"
  shows "reads_mem_cap CC e = None"
  using assms by (cases e) (auto simp: reads_mem_cap_def)

lemma writes_to_reg_at_idx_Some_iff[simp]:
  "writes_to_reg_at_idx i t = Some r \<longleftrightarrow> writes_to_reg (trace t ! i) = Some r \<and> i < length (trace t)"
  by (auto simp: writes_to_reg_at_idx_def bind_eq_Some_conv)

lemma writes_to_reg_SomeE[elim!]:
  assumes "writes_to_reg e = Some r"
  obtains v where "e = E_write_reg r v"
  using assms
  by (cases e) auto

lemma writes_to_reg_Some_iff:
  "writes_to_reg e = Some r \<longleftrightarrow> (\<exists>v. e = E_write_reg r v)"
  by (cases e) auto

lemma member_writes_reg_caps_at_idx_iff[simp]:
  "c \<in> writes_reg_caps_at_idx CC ISA i t \<longleftrightarrow>
   c \<in> writes_reg_caps CC (caps_of_regval ISA) (trace t ! i) \<and> i < length (trace t)"
  by (auto simp: writes_reg_caps_at_idx_def split: option.splits)

lemma member_writes_reg_capsE[elim!]:
  assumes "c \<in> writes_reg_caps CC c_of_r e"
  obtains r v where "e = E_write_reg r v" and "c \<in> c_of_r v" and "is_tagged_method CC c"
  using assms
  by (cases e) auto

lemma member_writes_reg_caps_iff:
  "c \<in> writes_reg_caps CC c_of_v e \<longleftrightarrow>
   (\<exists>r v. e = E_write_reg r v \<and> c \<in> c_of_v v \<and> is_tagged_method CC c)"
  by (cases e) auto

lemma writes_mem_cap_at_idx_Some_iff[simp]:
  "writes_mem_cap_at_idx CC i t = Some (addr, sz, c) \<longleftrightarrow>
   writes_mem_cap CC (trace t ! i) = Some (addr, sz, c) \<and> i < length (trace t)"
  by (auto simp: writes_mem_cap_at_idx_def bind_eq_Some_conv)

lemma reads_mem_cap_at_idx_Some_iff[simp]:
  "reads_mem_cap_at_idx CC i t = Some (addr, sz, c) \<longleftrightarrow>
   reads_mem_cap CC (trace t ! i) = Some (addr, sz, c) \<and> i < length (trace t)"
  by (auto simp: reads_mem_cap_at_idx_def bind_eq_Some_conv)

lemma nth_append_left:
  assumes "i < length xs"
  shows "(xs @ ys) ! i = xs ! i"
  using assms by (auto simp: nth_append)

context Capability_ISA
begin

lemma writes_mem_cap_Some_iff:
  "writes_mem_cap CC e = Some (addr, sz, c) \<longleftrightarrow>
   (\<exists>bytes. writes_mem_val e = Some (addr, sz, bytes, B1) \<and> cap_of_mem_bytes_method CC bytes B1 = Some c \<and> is_tagged_method CC c)"
  by (auto simp: writes_mem_cap_def bind_eq_Some_conv split: if_splits)
     (metis is_tagged_cap_of_mem_bytes)

lemma writes_mem_cap_SomeE[elim!]:
  assumes "writes_mem_cap CC e = Some (addr, sz, c)"
  obtains bytes where "writes_mem_val e = Some (addr, sz, bytes, B1)" and
    "cap_of_mem_bytes_method CC bytes B1 = Some c" and "is_tagged_method CC c"
  using assms
  by (auto simp: writes_mem_cap_Some_iff)

lemma reads_mem_cap_Some_iff:
  "reads_mem_cap CC e = Some (addr, sz, c) \<longleftrightarrow>
   (\<exists>bytes. reads_mem_val e = Some (addr, sz, bytes, B1) \<and> cap_of_mem_bytes_method CC bytes B1 = Some c \<and> is_tagged_method CC c)"
  by (auto simp: reads_mem_cap_def bind_eq_Some_conv split: if_splits)
     (metis is_tagged_cap_of_mem_bytes)

lemma reads_mem_cap_SomeE[elim!]:
  assumes "reads_mem_cap CC e = Some (addr, sz, c)"
  obtains bytes where "reads_mem_val e = Some (addr, sz, bytes, B1)" and
    "cap_of_mem_bytes_method CC bytes B1 = Some c" and "is_tagged_method CC c"
  using assms
  by (auto simp: reads_mem_cap_Some_iff)

lemma available_reg_capsE:
  assumes "c \<in> available_reg_caps CC ISA i t"
  obtains r v j where "trace t ! j = E_read_reg r v"
    and "c \<in> caps_of_regval ISA v" and "is_tagged_method CC c"
    and "j < length (trace t)" and "j < i"
    and "r \<in> PCC ISA \<or> r \<in> IDC ISA \<longrightarrow> \<not>cap_reg_written_before_idx CC ISA j r t"
    and "r \<in> read_privileged_regs ISA \<longrightarrow> system_access_permitted_before_idx CC ISA j t"
  using assms
  by (induction i) (auto split: option.splits if_splits)

lemma accessed_mem_caps_at_idxE:
  assumes "(paddr, c) \<in> accessed_mem_caps_at_idx CC ISA i t"
  obtains j where "reads_mem_cap CC (trace t ! j) = Some (paddr, tag_granule ISA, c)"
    and "\<not>is_translation_event ISA (trace t ! j)"
    and "j < i" and "j < length (trace t)" and "is_tagged_method CC c"
  using assms
  by (induction i; auto simp: reads_mem_cap_Some_iff split: option.splits if_splits; blast)

lemma available_mem_caps_accessed_mem_caps_at_idx:
  "available_mem_caps CC ISA i t = snd ` accessed_mem_caps_at_idx CC ISA i t"
  by (fastforce simp: available_mem_caps_def image_iff eq_snd_iff)

lemma available_mem_capsE:
  assumes "c \<in> available_mem_caps CC ISA i t"
  obtains paddr j where "reads_mem_cap CC (trace t ! j) = Some (paddr, tag_granule ISA, c)"
    and "\<not>is_translation_event ISA (trace t ! j)"
    and "j < i" and "j < length (trace t)" and "is_tagged_method CC c"
proof -
  obtain addr where "(addr, c) \<in> accessed_mem_caps_at_idx CC ISA i t"
    using assms by (auto simp: available_mem_caps_def)
  then show thesis
    by (elim accessed_mem_caps_at_idxE) (rule that)
qed

lemma available_caps_cases:
  assumes "c \<in> available_caps CC ISA i t"
  obtains (Reg) r v j where "trace t ! j = E_read_reg r v"
    and "c \<in> caps_of_regval ISA v" and "is_tagged_method CC c"
    and "j < length (trace t)" and "j < i"
    and "r \<in> PCC ISA \<or> r \<in> IDC ISA \<longrightarrow> \<not>cap_reg_written_before_idx CC ISA j r t"
    and "r \<in> read_privileged_regs ISA \<longrightarrow> system_access_permitted_before_idx CC ISA j t"
  | (Mem) paddr j where "reads_mem_cap CC (trace t ! j) = Some (paddr, tag_granule ISA, c)"
    and "\<not>is_translation_event ISA (trace t ! j)"
    and "j < i" and "j < length (trace t)" and "is_tagged_method CC c"
    and "trace_uses_mem_caps ISA t" and "trace_invokes_indirect_caps ISA t = {}"
proof -
  consider "c \<in> available_reg_caps CC ISA i t"
    | "c \<in> available_mem_caps CC ISA i t" and "trace_uses_mem_caps ISA t"
      and "trace_invokes_indirect_caps ISA t = {}"
    using assms unfolding available_caps_def by (auto split: if_splits)
  then show thesis
  proof cases
    case 1
    then show ?thesis by (elim available_reg_capsE) (rule Reg)
  next
    case 2
    from 2(1) show ?thesis by (elim available_mem_capsE) (rule Mem; use 2 in simp)
  qed
qed

lemma cap_reg_written_before_idx_0_False[simp]:
  "cap_reg_written_before_idx CC ISA 0 r t \<longleftrightarrow> False"
  by (auto simp: cap_reg_written_before_idx_def)

lemma cap_reg_written_before_idx_Suc_iff[simp]:
  "cap_reg_written_before_idx CC ISA (Suc i) r t \<longleftrightarrow>
   (cap_reg_written_before_idx CC ISA i r t \<or>
    (\<exists>v c. i < length (trace t) \<and> trace t ! i = E_write_reg r v \<and> c \<in> caps_of_regval ISA v \<and> is_tagged_method CC c))"
  by (fastforce simp: cap_reg_written_before_idx_def less_Suc_eq)

definition accessible_regs_at_idx :: "nat \<Rightarrow> ('abort, 'barrier, 'cache_op, 'fault, 'tlb_op, 'tstart, 'tend, 'mem_acc, 'pa, 'addr_space, 'regval, 'instr) isa_trace \<Rightarrow> register_name set" where
  "accessible_regs_at_idx i t =
     {r. (r \<in> PCC ISA \<or> r \<in> IDC ISA \<longrightarrow> \<not>cap_reg_written_before_idx CC ISA i r t) \<and>
         (r \<in> read_privileged_regs ISA \<longrightarrow> system_access_permitted_before_idx CC ISA i t)}"

fun accessed_reg_caps_of_ev :: "register_name set \<Rightarrow> ('abort, 'barrier, 'cache_op, 'fault, 'tlb_op, 'tstart, 'tend, 'mem_acc, 'pa word, 'addr_space, 'regval) event \<Rightarrow> 'cap set" where
  "accessed_reg_caps_of_ev regs (E_read_reg r v) =
     {c. r \<in> regs \<and> c \<in> caps_of_regval ISA v \<and> is_tagged_method CC c}"
| "accessed_reg_caps_of_ev regs _ = {}"

lemma member_accessed_reg_caps_of_evE[elim!]:
  assumes "c \<in> accessed_reg_caps_of_ev regs e"
  obtains r v where "e = E_read_reg r v" and "r \<in> regs"
    and "c \<in> caps_of_regval ISA v" and "is_tagged_method CC c"
  using assms
  by (cases e) auto

definition mem_cap_loads_of_ev :: "('abort, 'barrier, 'cache_op, 'fault, 'tlb_op, 'tstart, 'tend, 'mem_acc, 'pa word, 'addr_space, 'regval) event \<Rightarrow> (nat * 'cap) set" where
  "mem_cap_loads_of_ev e =
     (case reads_mem_cap CC e of
        Some (addr, sz, c) \<Rightarrow>
          if \<not>is_translation_event ISA e \<and> sz = tag_granule ISA then {(addr, c)} else {}
      | None \<Rightarrow> {})"

abbreviation accessed_mem_caps_of_ev where
  "accessed_mem_caps_of_ev e \<equiv> snd ` mem_cap_loads_of_ev e"

lemma writes_mem_val_None_if_reads_mem_val_Some:
  "reads_mem_val e = Some x \<Longrightarrow> writes_mem_val e = None"
  by (cases e) auto

lemma reads_mem_cap_None_if_reads_mem_val_None[simp]:
  "reads_mem_val e = None \<Longrightarrow> reads_mem_cap CC e = None"
  by (simp add: reads_mem_cap_def)

lemma writes_mem_cap_None_if_writes_mem_val_None[simp]:
  "writes_mem_val e = None \<Longrightarrow> writes_mem_cap CC e = None"
  by (simp add: writes_mem_cap_def)

lemma mem_cap_loads_of_ev_None[simp]:
  "reads_mem_cap CC e = None \<Longrightarrow> mem_cap_loads_of_ev e = {}"
  by (simp add: mem_cap_loads_of_ev_def)

lemma member_mem_cap_loads_of_ev_iff:
  "(addr, c) \<in> mem_cap_loads_of_ev e \<longleftrightarrow>
   reads_mem_cap CC e = Some (addr, tag_granule ISA, c) \<and> \<not>is_translation_event ISA e"
  by (auto simp: mem_cap_loads_of_ev_def split: option.splits)

lemma member_accessed_mem_caps_of_evE[elim!]:
  assumes "c \<in> accessed_mem_caps_of_ev e"
  obtains addr where "reads_mem_cap CC e = Some (addr, tag_granule ISA, c)"
    and "\<not>is_translation_event ISA e" and "is_tagged_method CC c"
  using assms
  by (auto simp: member_mem_cap_loads_of_ev_iff)

fun allows_system_reg_access :: "register_name set \<Rightarrow> ('abort, 'barrier, 'cache_op, 'fault, 'tlb_op, 'tstart, 'tend, 'mem_acc, 'pa word, 'addr_space, 'regval) event \<Rightarrow> bool" where
  "allows_system_reg_access accessible_regs (E_read_reg r v) =
     (\<exists>c \<in> caps_of_regval ISA v.
        is_tagged_method CC c \<and> \<not>is_sealed_method CC c \<and>
        permits_system_access_method CC c \<and>
        r \<in> PCC ISA \<inter> accessible_regs)"
| "allows_system_reg_access accessible_regs _ = False"

lemma system_access_permitted_before_idx_0[simp]:
  "system_access_permitted_before_idx CC ISA 0 t = False"
  by (auto simp: system_access_permitted_before_idx_def)

lemma system_access_permitted_before_idx_Suc[simp]:
  "system_access_permitted_before_idx CC ISA (Suc i) t \<longleftrightarrow>
     (system_access_permitted_before_idx CC ISA i t \<or>
      (i < length (trace t) \<and> allows_system_reg_access (accessible_regs_at_idx i t) (trace t ! i)))"
  by (fastforce simp: system_access_permitted_before_idx_def accessible_regs_at_idx_def less_Suc_eq
                elim!: allows_system_reg_access.elims)

lemma accessible_regs_at_idx_0[simp]:
  "accessible_regs_at_idx 0 t = (-read_privileged_regs ISA)"
  by (auto simp: accessible_regs_at_idx_def)

lemma accessible_regs_at_idx_Suc:
  "accessible_regs_at_idx (Suc i) t =
     (accessible_regs_at_idx i t \<union>
     (if i < length (trace t) \<and> allows_system_reg_access (accessible_regs_at_idx i t) (trace t ! i)
      then {r \<in> read_privileged_regs ISA. r \<in> PCC ISA \<or> r \<in> IDC ISA \<longrightarrow> \<not>cap_reg_written_before_idx CC ISA i r t} else {})) -
     {r \<in> PCC ISA \<union> IDC ISA. \<exists>c v. i < length (trace t) \<and> trace t ! i = E_write_reg r v \<and> c \<in> caps_of_regval ISA v \<and> is_tagged_method CC c}"
  by (auto simp: accessible_regs_at_idx_def)

lemma reads_from_reg_None_reads_reg_caps_empty[simp]:
  "reads_from_reg e = None \<Longrightarrow> reads_reg_caps CC cor e = {}"
  by (cases e) auto

declare available_reg_caps.simps[simp del]
declare accessed_mem_caps_at_idx.simps[simp del]

lemma available_reg_caps_0[simp]: "available_reg_caps CC ISA 0 t = {}"
  by (auto simp: available_reg_caps.simps)

lemma accessed_mem_caps_at_idx_0[simp]: "accessed_mem_caps_at_idx CC ISA 0 t = {}"
  by (auto simp: accessed_mem_caps_at_idx.simps)

lemma available_mem_caps_0[simp]: "available_mem_caps CC ISA 0 t = {}"
  by (auto simp: available_mem_caps_accessed_mem_caps_at_idx)

lemma available_caps_0[simp]: "available_caps CC ISA 0 t = {}"
  by (auto simp: available_caps_def)

lemma available_reg_caps_Suc:
  "available_reg_caps CC ISA (Suc i) t =
     available_reg_caps CC ISA i t
     \<union> (if i < length (trace t) then accessed_reg_caps_of_ev (accessible_regs_at_idx i t) (trace t ! i) else {})"
  by (cases "trace t ! i") (auto simp: available_reg_caps.simps accessible_regs_at_idx_def)

lemma accessed_mem_caps_at_idx_Suc:
  "accessed_mem_caps_at_idx CC ISA (Suc i) t =
     accessed_mem_caps_at_idx CC ISA i t
     \<union> (if i < length (trace t) then mem_cap_loads_of_ev (trace t ! i) else {})"
  by (auto simp: accessed_mem_caps_at_idx.simps mem_cap_loads_of_ev_def split: option.splits)

lemma available_mem_caps_Suc:
  "available_mem_caps CC ISA (Suc i) t =
     available_mem_caps CC ISA i t
     \<union> (if i < length (trace t) then accessed_mem_caps_of_ev (trace t ! i) else {})"
  unfolding available_mem_caps_accessed_mem_caps_at_idx accessed_mem_caps_at_idx_Suc
  by (simp add: image_Un)

lemma available_caps_Suc:
  "available_caps CC ISA (Suc i) t =
   available_caps CC ISA i t \<union>
   (if i < length (trace t) then accessed_reg_caps_of_ev (accessible_regs_at_idx i t) (trace t ! i) else {}) \<union>
   (if i < length (trace t) \<and> trace_uses_mem_caps ISA t \<and> trace_invokes_indirect_caps ISA t = {} then accessed_mem_caps_of_ev (trace t ! i) else {})"
  by (auto simp: available_caps_def available_reg_caps_Suc available_mem_caps_Suc)

abbreviation "instr_cheri_axioms instr t n \<equiv> cheri_axioms CC ISA initial_caps n (instr_trace instr t)"

abbreviation "fetch_cheri_axioms t n \<equiv> cheri_axioms CC ISA initial_caps n (fetch_trace t)"

lemma writes_mem_val_at_idx_eq_Some_iff[simp]:
  "writes_mem_val_at_idx i t = Some (addr, sz, v, tag) \<longleftrightarrow>
   i < length (trace t) \<and> writes_mem_val (trace t ! i) = Some (addr, sz, v, tag)"
  by (auto simp: writes_mem_val_at_idx_def bind_eq_Some_conv)

abbreviation instr_sem_ISA ("\<lbrakk>_\<rbrakk>") where "\<lbrakk>instr\<rbrakk> \<equiv> instr_sem ISA instr"

end

lemma load_mem_axiomE:
  assumes "load_mem_axiom CC ISA initial_caps n t"
    and "reads_mem_val_at_idx i t = Some (paddr, sz, v, tag)"
    and "\<not>translation_event_at_idx ISA i t"
    and "i < n"
  obtains c' vaddr
  where "cap_derivable CC (sealed_clear_global ISA) (initial_caps \<union> available_caps CC ISA i t) c'"
    and "is_tagged_method CC c'"
    and "is_sealed_method CC c' \<longrightarrow> is_indirect_sentry CC c' \<and> unseal_method CC c' \<in> trace_invokes_indirect_caps ISA t"
    and "translate_address ISA vaddr (if is_fetch_trace t then Fetch else Load) (take i (trace t)) = Some paddr"
    and "set (address_range vaddr sz) \<subseteq> get_mem_region CC c'"
    and "if is_fetch_trace t then permits_execute_method CC c' else permits_load_method CC c'"
    and "is_fetch_trace t \<longrightarrow> tag = B0"
    and "tag \<noteq> B0 \<and> trace_uses_mem_caps ISA t \<longrightarrow> permits_load_cap_method CC c' \<and> sz = tag_granule ISA \<and> address_tag_aligned ISA paddr"
  using assms
  unfolding load_mem_axiom_def
  by blast

lemma store_cap_reg_axiomE:
  assumes "store_cap_reg_axiom CC ISA initial_caps n t"
    and "writes_to_reg_at_idx i t = Some r"
    and "c \<in> writes_reg_caps_at_idx CC ISA i t"
    and "i < n"
  obtains (Derivable) "cap_derivable CC (sealed_clear_global ISA) (initial_caps \<union> available_caps CC ISA i t) c"
  | (Ex) "trace_raises_ex ISA t" and "r \<in> PCC ISA"
    and "c \<in>  exception_targets_at_idx ISA i t"
  | (Invoked_Code_Cap) "is_invoked_code_cap_at_idx CC ISA c t i" and "r \<in> PCC ISA"
  | (Invoked_Data_Cap) "is_invoked_data_cap_at_idx CC ISA c t i" and "r \<in> IDC ISA"
  using assms
  unfolding store_cap_reg_axiom_def
  by blast

locale Capability_ISA_Fixed_Translation = Capability_ISA CC ISA initial_caps
  for CC :: "'cap Capability_class" and ISA :: "('cap, 'abort, 'barrier, 'cache_op, 'fault, 'tlb_op, 'tstart, 'tend, 'mem_acc, 'pa::len, 'addr_space, 'regval, 'instr, 'e) isa"
    and initial_caps :: "'cap set" +
  fixes translation_assms :: "('abort, 'barrier, 'cache_op, 'fault, 'tlb_op, 'tstart, 'tend, 'mem_acc, 'pa word, 'addr_space, 'regval) event \<Rightarrow> bool"
  assumes fixed_translation: "\<And>i t addr load. \<forall>e \<in> set t. translation_assms e \<Longrightarrow> translate_address ISA addr load (take i t) = translate_address ISA addr load []"
begin

abbreviation "translation_assms_trace t \<equiv> \<forall>e \<in> set t. translation_assms e"

end

locale Capability_Invariant_ISA = Capability_ISA CC ISA initial_caps + Capabilities_Invariant CC "sealed_clear_global ISA" cap_invariant
  for CC :: "'cap Capability_class"
  and ISA :: "('cap, 'abort, 'barrier, 'cache_op, 'fault, 'tlb_op, 'tstart, 'tend, 'mem_acc, 'pa::len, 'addr_space, 'regval, 'instr, 'e) isa"
  and initial_caps :: "'cap set"
  and cap_invariant :: "'cap \<Rightarrow> bool"
begin

definition cap_inv_ev :: "('abort, 'barrier, 'cache_op, 'fault, 'tlb_op, 'tstart, 'tend, 'mem_acc, 'pa word, 'addr_space, 'regval) event \<Rightarrow> bool" where
  "cap_inv_ev e =
     ((\<forall>r v. e = E_read_reg r v \<longrightarrow> (\<forall>c \<in> caps_of_regval ISA v. is_tagged_method CC c \<longrightarrow> cap_invariant c)) \<and>
      (\<forall>addr sz c. reads_mem_cap CC e = Some (addr, sz, c) \<longrightarrow> cap_invariant c))"

lemma cap_inv_ev_E_read_reg[simp]:
  "cap_inv_ev (E_read_reg r v) = (\<forall>c \<in> caps_of_regval ISA v. is_tagged_method CC c \<longrightarrow> cap_invariant c)"
  by (auto simp: cap_inv_ev_def reads_mem_cap_def)

abbreviation "cap_inv_trace t \<equiv> (\<forall>e \<in> set t. cap_inv_ev e)"

definition available_caps_invariant :: "('abort, 'barrier, 'cache_op, 'fault, 'tlb_op, 'tstart, 'tend, 'mem_acc, 'pa, 'addr_space, 'regval, 'instr) isa_trace \<Rightarrow> nat \<Rightarrow> bool" where
  "available_caps_invariant t n \<equiv>
   (\<forall>i < n. \<forall>c \<in> initial_caps \<union> available_caps CC ISA i t.
      is_tagged_method CC c \<longrightarrow> cap_invariant c)"

(*abbreviation
  "instr_available_caps instr n t \<equiv>
   available_caps CC ISA (invokes_indirect_caps ISA instr t = {} \<and> uses_mem_caps ISA instr t) n t"*)

abbreviation
  "instr_available_caps_invariant instr t n \<equiv>
   available_caps_invariant (instr_trace instr t) n"

abbreviation "fetch_available_caps_invariant t n \<equiv> available_caps_invariant (fetch_trace t) n"

end

end
