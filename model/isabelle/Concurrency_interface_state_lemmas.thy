theory Concurrency_interface_state_lemmas
  imports
    Concurrency_interface_state
    Sail.Sail2_values_lemmas
    Cheri_axioms_lemmas
begin

text \<open>Lemmas about the sequential state semantics of concurrency-interface traces
  (@{const emitEventS}, @{const runTraceS}), analogous to those about the prompt-monad
  versions in Sail's \<open>Sail2_state_lemmas\<close>.  The lemmas about @{const get_mem_bytes} and
  @{const put_mem_bytes} are copied from there, to avoid importing the prompt monad.\<close>

section \<open>Events\<close>

lemma bitU_of_tags_eq_B1_iff[simp]: "bitU_of_tags ts = B1 \<longleftrightarrow> ts = [True]"
  by (cases ts rule: bitU_of_tags.cases) auto

lemma length_memory_bytes_of_bytes[simp]: "length (memory_bytes_of_bytes bytes) = length bytes"
  by (simp add: memory_bytes_of_bytes_def)

lemmas emitEventS_splits = if_splits prod.splits result.splits

lemma emitEventS_update_cases:
  assumes "emitEventS ra e s = Some s'"
  obtains
    (Write_mem) addr sz v tag
      where "writes_mem_val e = Some (addr, sz, v, tag)" and "length v = sz"
        and "s' = put_mem_bytes addr sz v tag s"
  | (Write_reg) r v rs'
      where "e = E_write_reg r v" and "(snd ra) r v (regstate s) = Some rs'"
        and "s' = s\<lparr>regstate := rs'\<rparr>"
  | (Read) "s' = s"
proof (cases e)
  case (E_write_reg r v)
  with assms show ?thesis
    by (cases ra) (auto simp: bind_eq_Some_conv intro: Write_reg)
next
  case (E_mem_write req bytes tags r)
  with assms show ?thesis
    by (cases r) (auto intro: Write_mem Read simp: Let_def split: if_splits)
next
  case (E_mem_read req r)
  with assms show ?thesis
    by (cases r) (auto intro: Read simp: bind_eq_Some_conv split: if_splits prod.splits)
next
  case (E_read_reg r v)
  with assms show ?thesis
    by (cases ra) (auto intro: Read simp: bind_eq_Some_conv split: if_splits)
qed (use assms in \<open>auto intro: Read\<close>)

lemma emitEventS_reads_mem_val:
  assumes "emitEventS ra e s = Some s'" and "reads_mem_val e = Some (addr, sz, v, tag)"
  obtains tag' where "get_mem_bytes addr sz s = Some (v, tag')" and "tag = B1 \<longrightarrow> tag' = B1"
  using assms
  by (cases "(ra, e, s)" rule: emitEventS.cases) (auto simp: bind_eq_Some_conv split: emitEventS_splits)

lemma emitEventS_reads_mem_val_eq:
  assumes "emitEventS ra e s = Some s'" and "reads_mem_val e = Some x"
  shows "s' = s"
  using assms
  by (cases "(ra, e, s)" rule: emitEventS.cases) (auto simp: bind_eq_Some_conv split: emitEventS_splits)

section \<open>Traces\<close>

lemma runTraceS_singleton[simp]: "runTraceS ra [e] s = emitEventS ra e s"
  by (cases "emitEventS ra e s"; auto)

lemma runTraceS_ConsE:
  assumes "runTraceS ra (e # t) s = Some s'"
  obtains s'' where "emitEventS ra e s = Some s''" and "runTraceS ra t s'' = Some s'"
  using assms by (auto simp: bind_eq_Some_conv)

lemma runTraceS_ConsI:
  assumes "emitEventS ra e s = Some s'" and "runTraceS ra t s' = Some s''"
  shows "runTraceS ra (e # t) s = Some s''"
  using assms by auto

lemma runTraceS_Cons_tl:
  assumes "emitEventS ra e s = Some s'"
  shows "runTraceS ra (e # t) s = runTraceS ra t s'"
  using assms by auto

lemma runTraceS_append:
  "runTraceS ra (t @ t') s = Option.bind (runTraceS ra t s) (runTraceS ra t')"
  by (induction t arbitrary: s) (auto split: Option.bind_splits)

lemma runTraceS_appendE:
  assumes "runTraceS ra (t @ t') s = Some s'"
  obtains s'' where "runTraceS ra t s = Some s''" and "runTraceS ra t' s'' = Some s'"
  using assms by (auto simp: runTraceS_append bind_eq_Some_conv)

lemma runTraceS_appendI:
  assumes "runTraceS ra t s = Some s''" and "runTraceS ra t' s'' = Some s'"
  shows "runTraceS ra (t @ t') s = Some s'"
  using assms by (auto simp: runTraceS_append)

lemma runTraceS_nth_split:
  assumes "runTraceS ra t s = Some s'" and n: "n < length t"
  obtains s1 s2 where "runTraceS ra (take n t) s = Some s1"
    and "emitEventS ra (t ! n) s1 = Some s2"
    and "runTraceS ra (drop (Suc n) t) s2 = Some s'"
proof -
  have "runTraceS ra (take n t @ t ! n # drop (Suc n) t) s = Some s'"
    using assms
    by (simp only: id_take_nth_drop[OF n, symmetric])
  then show thesis
    by (auto simp: runTraceS_append bind_eq_Some_conv simp del: runTraceS.simps(2) elim!: runTraceS_ConsE intro: that)
qed

section \<open>Memory accesses\<close>

lemma get_mem_bytes_put_mem_bytes_same_addr:
  assumes "length v = sz"
  shows "get_mem_bytes addr sz (put_mem_bytes addr sz v tag s) = Some (v, if sz > 0 then tag else B1)"
proof (unfold assms[symmetric], induction v rule: rev_induct)
  case Nil
  then show ?case by (auto simp: get_mem_bytes_def)
next
  case (snoc x xs)
  then show ?case
    by (cases tag)
       (auto simp: get_mem_bytes_def put_mem_bytes_def Let_def and_bit_eq_iff foldl_and_bit_eq_iff
             cong: option.case_cong split: if_splits option.splits)
qed

lemma memstate_put_mem_bytes:
  assumes "length v = sz"
  shows "memstate (put_mem_bytes addr sz v tag s) addr' =
         (if addr' \<in> {addr..<addr+sz} then Some (v ! (addr' - addr)) else memstate s addr')"
  unfolding assms[symmetric]
  by (induction v rule: rev_induct) (auto simp: put_mem_bytes_def nth_Cons nth_append Let_def)

lemma tagstate_put_mem_bytes:
  assumes "length v = sz"
  shows "tagstate (put_mem_bytes addr sz v tag s) addr' =
         (if addr' \<in> {addr..<addr+sz} then Some tag else tagstate s addr')"
  unfolding assms[symmetric]
  by (induction v rule: rev_induct) (auto simp: put_mem_bytes_def nth_Cons nth_append Let_def)

lemma get_mem_bytes_cong:
  assumes "\<forall>addr'. addr \<le> addr' \<and> addr' < addr + sz \<longrightarrow>
                   (memstate s' addr' = memstate s addr' \<and> tagstate s' addr' = tagstate s addr')"
  shows "get_mem_bytes addr sz s' = get_mem_bytes addr sz s"
proof (use assms in \<open>induction sz\<close>)
  case 0
  then show ?case by (auto simp: get_mem_bytes_def)
next
  case (Suc sz)
  then show ?case
    by (auto simp: get_mem_bytes_def Let_def
             intro!: map_option_cong map_cong foldl_cong
                     arg_cong[where f = just_list] arg_cong2[where f = and_bit])
qed

lemma get_mem_bytes_tagged_tagstate:
  assumes "get_mem_bytes addr sz s = Some (v, B1)"
  shows "\<forall>addr' \<in> {addr..<addr + sz}. tagstate s addr' = Some B1"
  using assms
  by (auto simp: get_mem_bytes_def foldl_and_bit_eq_iff Let_def split: option.splits)

end
