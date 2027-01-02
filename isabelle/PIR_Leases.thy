(* PIR_Leases: leased execution with a coordinator (Theorem 10).
     L1  the coordinator's state and its steps: lease, commit, revoke, save, restore, idle
     L2  safety: no wrong and no repeated clique at any moment, for every behaviour of the workers
     L3  finitely many revocations and restores: only finitely many leases and commits
     L4  termination with the exact answer under an explicit progress assumption, and the run that
         shows why this assumption is needed *)
theory PIR_Leases
  imports PIR_Items
begin

context pir_graph
begin

section \<open>L1: the coordinator\<close>

text \<open>A state holds the waiting elements W, the leased elements L, the answer A, and the last saved
  pair (pool, answer).  Nothing in it mentions workers: any number of them may come and go.  A worker
  that crashes changes nothing here; its lease is revoked later.  A reply to a revoked lease is ignored,
  that is, it is not a step.  A commit replaces the leased element by what one or more rules, applied
  to this element and its descendants, have left and reported, in one indivisible step.  A restore is a
  coordinator that failed and starts again from the saved pair: all leases are forgotten.\<close>
type_synonym 'a lstate = "'a elem multiset \<times> 'a elem multiset \<times> 'a set multiset \<times> 'a pstate"

datatype label = Lease | Commit | Revoke | Save | Restore | Idle

inductive lstep :: "label \<Rightarrow> 'v lstate \<Rightarrow> 'v lstate \<Rightarrow> bool" where
  lease:   "z \<in># W \<Longrightarrow> lstep Lease (W, L, A, S) (W - {#z#}, L + {#z#}, A, S)"
| commit:  "z \<in># L \<Longrightarrow> pstep\<^sup>+\<^sup>+ ({#z#}, {#}) (Z, Out) \<Longrightarrow>
              lstep Commit (W, L, A, S) (W + Z, L - {#z#}, A + Out, S)"
| revoke:  "z \<in># L \<Longrightarrow> lstep Revoke (W, L, A, S) (W + {#z#}, L - {#z#}, A, S)"
| save:    "lstep Save (W, L, A, S) (W, L, A, (W + L, A))"
| restore: "lstep Restore (W, L, A, S) (fst S, {#}, snd S, S)"
| idle:    "lstep Idle s s"

fun waiting :: "'v lstate \<Rightarrow> 'v elem multiset" where "waiting (W, L, A, S) = W"
fun leased  :: "'v lstate \<Rightarrow> 'v elem multiset" where "leased (W, L, A, S) = L"
fun answer  :: "'v lstate \<Rightarrow> 'v set multiset"  where "answer (W, L, A, S) = A"
fun saved   :: "'v lstate \<Rightarrow> 'v pstate"          where "saved (W, L, A, S) = S"

text \<open>The pool state that a coordinator state stands for: leased elements still count as pending.\<close>
definition absl :: "'v lstate \<Rightarrow> 'v pstate" where
  "absl s = (waiting s + leased s, answer s)"

definition lstart :: "'v elem multiset \<Rightarrow> 'v lstate" where
  "lstart W0 = (W0, {#}, {#}, (W0, {#}))"

lemma pstep_frame:
  assumes "pstep s s'"
  shows "pstep (F + fst s, G + snd s) (F + fst s', G + snd s')"
  using assms
proof (induction rule: pstep.induct)
  case (1 z W Z Out A)
  have "pstep (F + W, G + A) (F + W - {#z#} + Z, G + A + Out)"
    by (rule pstep.intros) (use 1 in auto)
  moreover have "F + W - {#z#} + Z = F + (W - {#z#} + Z)"
    using 1(1) by (metis add.assoc diff_union_single_conv)
  moreover have "G + A + Out = G + (A + Out)" by (rule add.assoc)
  ultimately show ?case by (simp only: fst_conv snd_conv)
qed

lemma psteps_frame:
  assumes "pstep\<^sup>+\<^sup>+ s s'"
  shows "pstep\<^sup>+\<^sup>+ (F + fst s, G + snd s) (F + fst s', G + snd s')"
  using assms
proof (induction rule: tranclp_induct)
  case (base s') then show ?case using pstep_frame by blast
next
  case (step s' s'') show ?case by (rule tranclp.trancl_into_trancl[OF step(3) pstep_frame[OF step(2)]])
qed

text \<open>A commit is a sequence of rules of the calculus; a lease and a revocation have no effect.\<close>
theorem commit_simulates:
  assumes "lstep Commit s s'"
  shows "pstep\<^sup>+\<^sup>+ (absl s) (absl s')"
  using assms
proof (cases rule: lstep.cases)
  case (commit z L Z Out W A S)
  have "W + (L - {#z#}) + {#z#} = W + L" using commit(3) by simp
  then have "pstep\<^sup>+\<^sup>+ (W + L, A) (W + (L - {#z#}) + Z, A + Out)"
    using psteps_frame[OF commit(4), of "W + (L - {#z#})" A]
    by (simp only: fst_conv snd_conv add_0_right)
  moreover have "absl s = (W + L, A)" "absl s' = (W + (L - {#z#}) + Z, A + Out)"
    using commit(1,2) by (simp_all add: absl_def ac_simps)
  ultimately show ?thesis by simp
qed

lemma lease_revoke_silent:
  assumes "lstep a s s'" and "a \<in> {Lease, Revoke, Save, Idle}"
  shows "absl s' = absl s"
  using assms by (cases rule: lstep.cases) (auto simp: absl_def)

section \<open>L2: safety\<close>

definition linv :: "'v set multiset \<Rightarrow> 'v lstate \<Rightarrow> bool" where
  "linv M s \<longleftrightarrow> wfp_pool (fst (absl s)) \<and> total (absl s) = M \<and>
              wfp_pool (fst (saved s)) \<and> total (saved s) = M"

lemma lstep_saved:
  "lstep a s s' \<Longrightarrow> saved s' = (if a = Save then absl s else saved s)"
  by (cases rule: lstep.cases) (auto simp: absl_def)

lemma lstep_linv:
  assumes st: "lstep a s s'" and i: "linv M s"
  shows "linv M s'"
proof -
  have sv: "wfp_pool (fst (saved s')) \<and> total (saved s') = M"
    using lstep_saved[OF st] i by (auto simp: linv_def)
  have "wfp_pool (fst (absl s')) \<and> total (absl s') = M"
  proof (cases a)
    case Commit
    then have "pstep\<^sup>*\<^sup>* (absl s) (absl s')" using commit_simulates st by (simp add: tranclp_into_rtranclp)
    then show ?thesis using psteps_invariant i by (simp add: linv_def)
  next
    case Restore
    then have "absl s' = saved s" using st by (auto elim: lstep.cases simp: absl_def)
    then show ?thesis using i by (simp add: linv_def)
  qed (use lease_revoke_silent[OF st] i in \<open>auto simp: linv_def\<close>)
  then show ?thesis using sv by (simp add: linv_def)
qed

definition lsteps :: "'v lstate \<Rightarrow> 'v lstate \<Rightarrow> bool" where
  "lsteps = (\<lambda>s s'. \<exists>a. lstep a s s')\<^sup>*\<^sup>*"

lemma linv_start: "wfp_pool W0 \<Longrightarrow> linv (\<Sum>z\<in>#W0. msem z) (lstart W0)"
  by (simp add: linv_def lstart_def absl_def total_def)

lemma linv_reachable:
  assumes "lsteps (lstart W0) s" and "wfp_pool W0"
  shows "linv (\<Sum>z\<in>#W0. msem z) s"
  using assms(1) unfolding lsteps_def
  by (induction rule: rtranclp_induct) (auto simp: linv_start[OF assms(2)] intro: lstep_linv)

lemma linv_answer:
  assumes "linv M s"
  shows "answer s \<subseteq># M"
    and "waiting s = {#} \<Longrightarrow> leased s = {#} \<Longrightarrow> answer s = M"
  using assms by (auto simp: linv_def absl_def total_def)

text \<open>Theorem 10, safety.  Whatever is leased, revoked, saved and restored, and whenever: the answer
  never contains a wrong clique or a clique twice, and it is exact as soon as nothing is pending.\<close>
theorem lease_safe:
  assumes "lsteps (lstart init_pool) s"
  shows "answer s \<subseteq># mset_set {K. maxclq K}"
    and "waiting s = {#} \<Longrightarrow> leased s = {#} \<Longrightarrow> answer s = mset_set {K. maxclq K}"
  using linv_answer[OF linv_reachable[OF assms wf_init_pool]] total_init_pool by simp_all

theorem lease_safe_roots:
  assumes "V \<noteq> {}" and "lsteps (lstart root_pool) s"
  shows "answer s \<subseteq># mset_set {K. maxclq K}"
    and "waiting s = {#} \<Longrightarrow> leased s = {#} \<Longrightarrow> answer s = mset_set {K. maxclq K}"
  using linv_answer[OF linv_reachable[OF assms(2) wf_root_pool]] total_root_pool[OF assms(1)]
  by simp_all

section \<open>L3: finitely many steps\<close>

text \<open>An infinite run: labels l and states f.  Runs that end are runs that are idle from then on.\<close>
definition lrun :: "(nat \<Rightarrow> label) \<Rightarrow> (nat \<Rightarrow> 'v lstate) \<Rightarrow> bool" where
  "lrun l f \<longleftrightarrow> (\<forall>i. lstep (l i) (f i) (f (Suc i)))"

lemma lrun_linv: "lrun l f \<Longrightarrow> linv M (f 0) \<Longrightarrow> linv M (f i)"
  by (induction i) (auto simp: lrun_def intro: lstep_linv)

lemma finite_descents:
  fixes g :: "nat \<Rightarrow> 'x"
  assumes wf: "wf r" and mono: "\<forall>i\<ge>n0. (g (Suc i), g i) \<in> r \<or> g (Suc i) = g i"
  shows "finite {i. n0 \<le> i \<and> (g (Suc i), g i) \<in> r}"
proof -
  have "\<forall>i\<ge>n0. g i = x \<longrightarrow> finite {j. i \<le> j \<and> (g (Suc j), g j) \<in> r}" for x
  proof (induction x rule: wf_induct_rule[OF wf])
    case (1 x)
    show ?case
    proof (intro allI impI)
      fix i assume i: "n0 \<le> i" and gi: "g i = x"
      show "finite {j. i \<le> j \<and> (g (Suc j), g j) \<in> r}"
      proof (cases "\<exists>j\<ge>i. (g (Suc j), g j) \<in> r")
        case False
        then have "{j. i \<le> j \<and> (g (Suc j), g j) \<in> r} = {}" by blast
        then show ?thesis by (simp only: finite.emptyI)
      next
        case True
        define j where "j = (LEAST j. i \<le> j \<and> (g (Suc j), g j) \<in> r)"
        have j: "i \<le> j" "(g (Suc j), g j) \<in> r" using LeastI_ex[OF True] by (auto simp: j_def)
        have least: "j \<le> k" if "i \<le> k" "(g (Suc k), g k) \<in> r" for k
          unfolding j_def by (rule Least_le) (use that in blast)
        have "k \<le> j - i \<Longrightarrow> g (i + k) = x" for k
        proof (induction k)
          case 0 then show ?case using gi by simp
        next
          case (Suc k)
          have "i + k < j" using Suc.prems j(1) by simp
          then have "(g (Suc (i + k)), g (i + k)) \<notin> r" using least[of "i + k"] by fastforce
          then have "g (Suc (i + k)) = g (i + k)" using mono i by (meson le_add1 order_trans)
          then show ?case using Suc by simp
        qed
        from this[of "j - i"] have "g j = x" using j(1) by simp
        then have "(g (Suc j), x) \<in> r" using j(2) by simp
        then have "finite {k. Suc j \<le> k \<and> (g (Suc k), g k) \<in> r}" using "1" i j(1) by simp
        moreover have "{k. i \<le> k \<and> (g (Suc k), g k) \<in> r}
            \<subseteq> {j} \<union> {k. Suc j \<le> k \<and> (g (Suc k), g k) \<in> r}"
        proof
          fix k assume "k \<in> {k. i \<le> k \<and> (g (Suc k), g k) \<in> r}"
          then have k: "(g (Suc k), g k) \<in> r" "j \<le> k" using least by blast+
          then show "k \<in> {j} \<union> {k. Suc j \<le> k \<and> (g (Suc k), g k) \<in> r}" by (cases "k = j") auto
        qed
        ultimately show ?thesis by (meson finite.emptyI finite_Un finite_insert finite_subset)
      qed
    qed
  qed
  then show ?thesis by blast
qed

definition lrel :: "('v lstate \<times> 'v lstate) set" where
  "lrel = inv_image (mult erel <*lex*> less_than) (\<lambda>s. (waiting s + leased s, size (waiting s)))"

lemma wf_lrel: "wf lrel"
  unfolding lrel_def by (intro wf_inv_image wf_lex_prod wf_mult wf_erel wf_less_than)

lemma psteps_smaller:
  assumes "pstep\<^sup>+\<^sup>+ s s'" and "wfp_pool (fst s)"
  shows "(fst s', fst s) \<in> mult erel"
  using assms(1)
proof (induction rule: tranclp_induct)
  case (base s') then show ?case using pstep_smaller assms(2) by blast
next
  case (step s' s'')
  have "wfp_pool (fst s')" using psteps_invariant[OF tranclp_into_rtranclp[OF step(1)] assms(2)] by blast
  then have "(fst s'', fst s') \<in> mult erel" using pstep_smaller step(2) by blast
  then show ?case using step(3) unfolding mult_def by (rule trancl_trans)
qed

lemma lstep_decreases:
  assumes st: "lstep a s s'" and i: "linv M s"
  shows "a \<in> {Lease, Commit} \<Longrightarrow> (s', s) \<in> lrel"
proof -
  assume "a \<in> {Lease, Commit}"
  then consider "a = Lease" | "a = Commit" by blast
  then show ?thesis
  proof cases
    case 1
    from st[unfolded 1] show ?thesis
      by (cases rule: lstep.cases) (auto simp: lrel_def size_Diff1_less)
  next
    case 2
    have "(fst (absl s'), fst (absl s)) \<in> mult erel"
      using psteps_smaller[OF commit_simulates] st 2 i by (simp add: linv_def)
    then show ?thesis by (simp add: lrel_def absl_def)
  qed
qed

lemma finite_bound: "finite (S :: nat set) \<Longrightarrow> \<exists>N. \<forall>i\<ge>N. i \<notin> S"
  using finite_nat_set_iff_bounded by (metis linorder_not_less)

text \<open>Theorem 10, first half of termination: no assumption on leasing is needed for this.\<close>
theorem lease_finitely_many_steps:
  assumes run: "lrun l f" and i0: "linv M (f 0)"
    and fin: "finite {i. l i \<in> {Revoke, Restore}}"
  shows "finite {i. l i \<in> {Lease, Commit}}"
proof -
  obtain N where N: "\<forall>i\<ge>N. l i \<notin> {Revoke, Restore}" using finite_bound[OF fin] by blast
  define g where "g = (\<lambda>i. (waiting (f i) + leased (f i), size (waiting (f i))))"
  let ?r = "mult erel <*lex*> less_than"
  have wf: "wf ?r" by (intro wf_lex_prod wf_mult wf_erel wf_less_than)
  have dec: "(g (Suc i), g i) \<in> ?r" if "l i \<in> {Lease, Commit}" for i
    using lstep_decreases[of "l i" "f i" "f (Suc i)" M] run lrun_linv[OF run i0] that
    by (simp add: lrun_def lrel_def g_def)
  have same: "g (Suc i) = g i" if "l i \<in> {Save, Idle}" for i
  proof -
    have "lstep (l i) (f i) (f (Suc i))" using run by (simp add: lrun_def)
    then show ?thesis using that by (cases rule: lstep.cases) (auto simp: g_def)
  qed
  have "\<forall>i\<ge>N. (g (Suc i), g i) \<in> ?r \<or> g (Suc i) = g i"
  proof (intro allI impI)
    fix i assume "N \<le> i"
    then have "l i \<in> {Lease, Commit} \<or> l i \<in> {Save, Idle}" using N by (cases "l i") auto
    then show "(g (Suc i), g i) \<in> ?r \<or> g (Suc i) = g i" using dec same by blast
  qed
  then have "finite {i. N \<le> i \<and> (g (Suc i), g i) \<in> ?r}" by (rule finite_descents[OF wf])
  moreover have "{i. l i \<in> {Lease, Commit}} \<subseteq> {..<N} \<union> {i. N \<le> i \<and> (g (Suc i), g i) \<in> ?r}"
  proof
    fix i assume "i \<in> {i. l i \<in> {Lease, Commit}}"
    then show "i \<in> {..<N} \<union> {i. N \<le> i \<and> (g (Suc i), g i) \<in> ?r}"
      using dec[of i] by (cases "i < N") auto
  qed
  ultimately show ?thesis by (meson finite_Un finite_lessThan finite_subset)
qed

section \<open>L4: termination under progress\<close>

text \<open>The progress assumption: while work is waiting, some lease is issued later (or nothing is waiting
  any more), and while something is leased, some lease is later committed, revoked or forgotten.  This
  follows from the assumption of the paper that every waiting element is eventually leased and every
  lease is eventually committed or revoked.\<close>
definition progress :: "(nat \<Rightarrow> label) \<Rightarrow> (nat \<Rightarrow> 'v lstate) \<Rightarrow> bool" where
  "progress l f \<longleftrightarrow>
     (\<forall>i. waiting (f i) \<noteq> {#} \<longrightarrow> (\<exists>j\<ge>i. l j = Lease \<or> waiting (f j) = {#})) \<and>
     (\<forall>i. leased (f i) \<noteq> {#} \<longrightarrow> (\<exists>j\<ge>i. l j \<in> {Commit, Revoke, Restore}))"

theorem lease_terminates:
  assumes run: "lrun l f" and i0: "linv M (f 0)"
    and fin: "finite {i. l i \<in> {Revoke, Restore}}" and pr: "progress l f"
  shows "\<exists>N. \<forall>i\<ge>N. waiting (f i) = {#} \<and> leased (f i) = {#} \<and> answer (f i) = M"
proof -
  have "finite ({i. l i \<in> {Revoke, Restore}} \<union> {i. l i \<in> {Lease, Commit}})"
    using fin lease_finitely_many_steps[OF run i0 fin] by blast
  then obtain N where N: "\<forall>i\<ge>N. l i \<notin> {Revoke, Restore} \<and> l i \<notin> {Lease, Commit}"
    using finite_bound by (metis (no_types, lifting) UnI1 UnI2 mem_Collect_eq)
  have same: "waiting (f (Suc i)) = waiting (f i) \<and> leased (f (Suc i)) = leased (f i)" if "N \<le> i" for i
  proof -
    have st: "lstep (l i) (f i) (f (Suc i))" using run by (simp add: lrun_def)
    have "l i \<in> {Save, Idle}" using N that by (cases "l i") auto
    with st show ?thesis by (cases rule: lstep.cases) auto
  qed
  have const: "waiting (f i) = waiting (f N) \<and> leased (f i) = leased (f N)" if "N \<le> i" for i
    using that by (induction i rule: dec_induct) (simp_all add: same)
  have W: "waiting (f N) = {#}"
  proof (rule ccontr)
    assume ne: "waiting (f N) \<noteq> {#}"
    then obtain j where "N \<le> j" "l j = Lease \<or> waiting (f j) = {#}" using pr by (auto simp: progress_def)
    then show False using N const[of j] ne by auto
  qed
  have L: "leased (f N) = {#}"
  proof (rule ccontr)
    assume "leased (f N) \<noteq> {#}"
    then obtain j where "N \<le> j" "l j \<in> {Commit, Revoke, Restore}" using pr by (auto simp: progress_def)
    then show False using N by auto
  qed
  have "waiting (f i) = {#} \<and> leased (f i) = {#} \<and> answer (f i) = M" if "N \<le> i" for i
    using const[OF that] W L linv_answer(2)[OF lrun_linv[OF run i0, of i]] by simp
  then show ?thesis by blast
qed

text \<open>Theorem 10: the run ends, and the answer holds every maximal clique exactly once.\<close>
theorem lease_exact:
  assumes "lrun l f" and "f 0 = lstart init_pool"
    and "finite {i. l i \<in> {Revoke, Restore}}" and "progress l f"
  shows "\<exists>N. \<forall>i\<ge>N. waiting (f i) = {#} \<and> leased (f i) = {#} \<and> answer (f i) = mset_set {K. maxclq K}"
  using lease_terminates[OF assms(1) _ assms(3,4)] linv_start[OF wf_init_pool] assms(2) total_init_pool
  by simp

theorem lease_exact_roots:
  assumes "V \<noteq> {}" and "lrun l f" and "f 0 = lstart root_pool"
    and "finite {i. l i \<in> {Revoke, Restore}}" and "progress l f"
  shows "\<exists>N. \<forall>i\<ge>N. waiting (f i) = {#} \<and> leased (f i) = {#} \<and> answer (f i) = mset_set {K. maxclq K}"
  using lease_terminates[OF assms(2) _ assms(4,5)] linv_start[OF wf_root_pool] assms(3)
    total_root_pool[OF assms(1)] by simp

text \<open>Why progress must be assumed: a coordinator that never leases anything satisfies "finitely many
  revocations, and every other lease is committed", and its run never ends.\<close>
theorem progress_is_needed:
  "\<exists>l f. lrun l f \<and> f 0 = lstart init_pool \<and> (\<forall>i. l i \<notin> {Lease, Revoke, Restore}) \<and>
         (\<forall>i. waiting (f i) \<noteq> {#})"
  by (rule exI[of _ "\<lambda>_. Idle"], rule exI[of _ "\<lambda>_. lstart init_pool"])
    (simp add: lrun_def lstep.idle lstart_def init_pool_def)

end

end
