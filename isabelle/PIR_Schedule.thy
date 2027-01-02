(* PIR_Schedule: with a fixed strategy the work does not depend on the schedule (Theorem 9).
     S1  strategies: a pivot for each configuration; branching in the order of the vertices
     S2  the multiset of configurations below an element
     S3  the rules that follow the strategy, and the trace of configurations opened or closed
     S4  every complete execution has the same trace; from the initial configuration and from the
         canonical roots no configuration occurs twice in it *)
theory PIR_Schedule
  imports PIR_Items
begin

section \<open>S1: strategies\<close>

text \<open>The order of the branching vertices is the order of the type of vertices, which is arbitrary.\<close>
locale pir_strategy = pir_graph V adj for V :: "'v::linorder set" and adj +
  fixes \<sigma> :: "'v set \<Rightarrow> 'v set \<Rightarrow> 'v set \<Rightarrow> 'v"
  assumes \<sigma>_in: "wfc R P X \<Longrightarrow> P \<noteq> {} \<Longrightarrow> \<sigma> R P X \<in> P \<union> X"
begin

definition earlier :: "'v set \<Rightarrow> 'v \<Rightarrow> 'v set" where
  "earlier B b = {w \<in> B. w < b}"

text \<open>The configuration of branch b of an item with branching set B.\<close>
definition bcfg :: "'v set \<Rightarrow> 'v set \<Rightarrow> 'v set \<Rightarrow> 'v set \<Rightarrow> 'v \<Rightarrow> 'v pconf" where
  "bcfg R P X B b = (insert b R, (P - earlier B b) \<inter> N b, (X \<union> earlier B b) \<inter> N b)"

definition sen :: "'v pconf \<Rightarrow> 'v set" where
  "sen c = (case c of (R, P, X) \<Rightarrow> if wfc R P X \<and> P \<noteq> {} then P - N (\<sigma> R P X) else {})"

definition sst :: "'v pconf \<Rightarrow> 'v \<Rightarrow> 'v pconf" where
  "sst c b = (case c of (R, P, X) \<Rightarrow> bcfg R P X (P - N (\<sigma> R P X)) b)"

lemma bcfg_smaller:
  assumes "finite P" and "b \<in> P"
  shows "card ((P - earlier B b) \<inter> N b) < card P"
  using assms not_in_N by (intro psubset_card_mono) auto

sublocale st: cts_wf sen sst root mu_pir
proof unfold_locales
  fix c show "finite (sen c)"
    by (cases c) (auto simp: sen_def wfc_finite)
next
  fix l c assume "l \<in> sen c"
  then show "mu_pir (sst c l) < mu_pir c"
    by (cases c) (auto simp: sen_def sst_def bcfg_def mu_pir_def wfc_finite bcfg_smaller split: if_splits)
qed

section \<open>S2: the configurations below an element\<close>

definition below :: "'v pconf \<Rightarrow> 'v pconf multiset" where
  "below = st.val (\<lambda>c. {#c#})"

fun work :: "'v elem \<Rightarrow> 'v pconf multiset" where
  "work (Cfg R P X) = below (R, P, X)"
| "work (Itm R P X B) = (\<Sum>b\<in>B. below (bcfg R P X B b))"

lemma work_closed: "P = {} \<Longrightarrow> work (Cfg R P X) = {#(R, P, X)#}"
  using st.val_eq[of "\<lambda>c. {#c#}" "(R, P, X)"] by (simp add: below_def sen_def)

lemma work_open:
  assumes "wfc R P X" and "P \<noteq> {}"
  shows "work (Cfg R P X) = {#(R, P, X)#} + work (Itm R P X (P - N (\<sigma> R P X)))"
  using st.val_eq[of "\<lambda>c. {#c#}" "(R, P, X)"] assms by (simp add: below_def sen_def sst_def)

lemma work_single: "work (Itm R P X {v}) = work (Cfg (insert v R) (P \<inter> N v) (X \<inter> N v))"
proof -
  have "earlier {v} v = {}" by (auto simp: earlier_def)
  then show ?thesis by (simp add: bcfg_def)
qed

lemma work_split:
  assumes f: "finite (B1 \<union> B2)" and o: "\<forall>b1\<in>B1. \<forall>b2\<in>B2. b1 < b2"
  shows "work (Itm R P X (B1 \<union> B2)) = work (Itm R P X B1) + work (Itm R (P - B1) (X \<union> B1) B2)"
proof -
  have d: "B1 \<inter> B2 = {}" using o by blast
  have e1: "bcfg R P X (B1 \<union> B2) b = bcfg R P X B1 b" if "b \<in> B1" for b
  proof -
    have "earlier (B1 \<union> B2) b = earlier B1 b" using o that by (auto simp: earlier_def dest: order.asym)
    then show ?thesis by (simp add: bcfg_def)
  qed
  have e2: "bcfg R P X (B1 \<union> B2) b = bcfg R (P - B1) (X \<union> B1) B2 b" if "b \<in> B2" for b
  proof -
    have "earlier (B1 \<union> B2) b = B1 \<union> earlier B2 b" using o that by (auto simp: earlier_def)
    then show ?thesis by (simp add: bcfg_def Diff_Un Un_assoc) blast
  qed
  have "work (Itm R P X (B1 \<union> B2)) =
      (\<Sum>b\<in>B1. below (bcfg R P X (B1 \<union> B2) b)) + (\<Sum>b\<in>B2. below (bcfg R P X (B1 \<union> B2) b))"
    using f d by (simp add: sum.union_disjoint)
  then show ?thesis using e1 e2 by simp
qed

section \<open>S3: executions that follow the strategy\<close>

text \<open>@{text "srepl z Z O C"}: the rule takes z, puts back Z, reports O, and opens or closes C.  Step takes
  the least branching vertex, and Divide puts the smaller vertices into the first fragment.\<close>
inductive srepl ::
  "'v elem \<Rightarrow> 'v elem multiset \<Rightarrow> 'v set multiset \<Rightarrow> 'v pconf multiset \<Rightarrow> bool" where
  Close:  "P = {} \<Longrightarrow> srepl (Cfg R P X) {#} (if X = {} then {#R#} else {#}) {#(R, P, X)#}"
| Open:   "P \<noteq> {} \<Longrightarrow> srepl (Cfg R P X) {#Itm R P X (P - N (\<sigma> R P X))#} {#} {#(R, P, X)#}"
| Step:   "v \<in> B \<Longrightarrow> \<forall>w\<in>B. v \<le> w \<Longrightarrow> srepl (Itm R P X B)
             {#Cfg (insert v R) (P \<inter> N v) (X \<inter> N v), Itm R (P - {v}) (X \<union> {v}) (B - {v})#} {#} {#}"
| Divide: "B = B1 \<union> B2 \<Longrightarrow> \<forall>b1\<in>B1. \<forall>b2\<in>B2. b1 < b2 \<Longrightarrow> B1 \<noteq> {} \<Longrightarrow> B2 \<noteq> {} \<Longrightarrow>
             srepl (Itm R P X B) {#Itm R P X B1, Itm R (P - B1) (X \<union> B1) B2#} {#} {#}"
| Drop:   "srepl (Itm R P X {}) {#} {#} {#}"

lemma srepl_repl: "srepl z Z Out C \<Longrightarrow> wfe z \<Longrightarrow> repl z Z Out"
proof (induction rule: srepl.induct)
  case (Close P R X) show ?case by (rule repl.Close[OF Close(1)])
next
  case (Open P R X) then show ?case using \<sigma>_in by (intro repl.Open) auto
next
  case (Step v B R P X) show ?case by (rule repl.Step[OF Step(1)])
next
  case (Divide B B1 B2 R P X)
  have "B1 \<inter> B2 = {}" using Divide.hyps(2) by blast
  then show ?case by (rule repl.Divide[OF Divide.hyps(1) _ Divide.hyps(3,4)])
next
  case (Drop R P X) show ?case by (rule repl.Drop)
qed

lemma wfe_finite_B: "wfe (Itm R P X B) \<Longrightarrow> finite B"
  using wfc_finite finite_subset[of B P] by auto

text \<open>A rule neither loses nor duplicates a configuration.\<close>
theorem srepl_work:
  assumes "srepl z Z Out C" and "wfe z"
  shows "work z = C + (\<Sum>z'\<in>#Z. work z')"
  using assms
proof (induction rule: srepl.induct)
  case (Close P R X) then show ?case using work_closed by simp
next
  case (Open P R X) then show ?case using work_open[of R P X] by simp
next
  case (Step v B R P X)
  have fB: "finite B" using wfe_finite_B Step.prems by blast
  have e: "{v} \<union> (B - {v}) = B" using Step.hyps(1) by blast
  have o: "\<forall>b1\<in>{v}. \<forall>b2\<in>B - {v}. b1 < b2" using Step.hyps(2) by (auto simp: order_less_le)
  have "work (Itm R P X B) = work (Itm R P X {v}) + work (Itm R (P - {v}) (X \<union> {v}) (B - {v}))"
    using work_split[of "{v}" "B - {v}" R P X] fB e o by simp
  then show ?case by (simp only: work_single) simp
next
  case (Divide B B1 B2 R P X)
  have "finite (B1 \<union> B2)" using wfe_finite_B Divide.prems Divide.hyps(1) by blast
  from work_split[OF this Divide.hyps(2), of R P X] show ?case unfolding Divide.hyps(1) by simp
next
  case Drop show ?case by simp
qed

text \<open>A state is a pool, an answer and the trace of the configurations opened or closed so far.\<close>
inductive spstep :: "'v elem multiset \<times> 'v set multiset \<times> 'v pconf multiset \<Rightarrow>
    'v elem multiset \<times> 'v set multiset \<times> 'v pconf multiset \<Rightarrow> bool" where
  "z \<in># W \<Longrightarrow> srepl z Z Out C \<Longrightarrow> spstep (W, A, T) (W - {#z#} + Z, A + Out, T + C)"

lemma spstep_pstep:
  "spstep (W, A, T) (W', A', T') \<Longrightarrow> wfp_pool W \<Longrightarrow> pstep (W, A) (W', A')"
  by (auto elim!: spstep.cases intro!: pstep.intros srepl_repl simp: wfp_pool_def)

lemma spstep_trace:
  assumes "spstep s s'" and "wfp_pool (fst s)"
  shows "wfp_pool (fst s') \<and>
    snd (snd s') + (\<Sum>z\<in>#fst s'. work z) = snd (snd s) + (\<Sum>z\<in>#fst s. work z)"
  using assms
proof (induction rule: spstep.induct)
  case (1 z W Z Out C A T)
  have "wfp_pool (W - {#z#} + Z)"
    using pstep_wf[OF spstep_pstep[OF spstep.intros[OF 1(1,2), of A T]]] 1(3) by simp
  moreover have "work z = C + (\<Sum>z'\<in>#Z. work z')"
    using srepl_work[OF 1(2)] 1 by (simp add: wfp_pool_def)
  moreover have "(\<Sum>z\<in>#W. work z) = work z + (\<Sum>z\<in>#W - {#z#}. work z)"
    by (rule sum_mset_remove1[OF 1(1)])
  ultimately show ?case by (simp add: ac_simps)
qed

lemma spsteps_trace:
  assumes "spstep\<^sup>*\<^sup>* s s'" and "wfp_pool (fst s)"
  shows "wfp_pool (fst s') \<and>
    snd (snd s') + (\<Sum>z\<in>#fst s'. work z) = snd (snd s) + (\<Sum>z\<in>#fst s. work z)"
  using assms by (induction rule: rtranclp_induct) (auto dest: spstep_trace)

lemma srepl_progress:
  assumes "wfe z"
  shows "\<exists>Z Out C. srepl z Z Out C"
proof (cases z)
  case (Cfg R P X)
  then show ?thesis using srepl.Close srepl.Open by (cases "P = {}") blast+
next
  case (Itm R P X B)
  show ?thesis
  proof (cases "B = {}")
    case True then show ?thesis using Itm srepl.Drop by blast
  next
    case False
    have f: "finite B" using wfe_finite_B assms Itm by blast
    have "Min B \<in> B" "\<forall>w\<in>B. Min B \<le> w" using Min_in[OF f False] Min_le[OF f] by blast+
    then show ?thesis using Itm srepl.Step by blast
  qed
qed

section \<open>S4: schedule invariance\<close>

text \<open>Theorem 9.  The trace of a complete execution is determined by the starting pool.  Complete means
  that no rule applies; the pool is then empty.\<close>
theorem trace_determined:
  assumes run: "spstep\<^sup>*\<^sup>* (W0, {#}, {#}) (W, A, T)" and w: "wfp_pool W0"
    and stuck: "\<nexists>s'. spstep (W, A, T) s'"
  shows "W = {#}" and "T = (\<Sum>z\<in>#W0. work z)"
proof -
  have i: "wfp_pool W \<and> T + (\<Sum>z\<in>#W. work z) = (\<Sum>z\<in>#W0. work z)"
    using spsteps_trace[OF run] w by simp
  show e: "W = {#}"
  proof (rule ccontr)
    assume "W \<noteq> {#}"
    then obtain z where z: "z \<in># W" by (meson multiset_nonemptyE)
    then have "wfe z" using i by (simp add: wfp_pool_def)
    then obtain Z Out C where "srepl z Z Out C" using srepl_progress by blast
    then show False using stuck spstep.intros[OF z] by blast
  qed
  show "T = (\<Sum>z\<in>#W0. work z)" using i e by simp
qed

corollary schedule_invariant:
  assumes "wfp_pool W0"
    and "spstep\<^sup>*\<^sup>* (W0, {#}, {#}) (W, A, T)" and "\<nexists>s'. spstep (W, A, T) s'"
    and "spstep\<^sup>*\<^sup>* (W0, {#}, {#}) (W', A', T')" and "\<nexists>s'. spstep (W', A', T') s'"
  shows "T = T'"
  using trace_determined(2)[OF assms(2,1,3)] trace_determined(2)[OF assms(4,1,5)] by simp

lemma sum_le_1:
  fixes f :: "'x \<Rightarrow> nat"
  assumes "finite S" and "\<forall>x\<in>S. f x \<le> 1" and "\<forall>x\<in>S. \<forall>y\<in>S. x \<noteq> y \<longrightarrow> f x = 0 \<or> f y = 0"
  shows "sum f S \<le> 1"
  using assms
proof (induction rule: finite_induct)
  case (insert x S)
  have IH: "sum f S \<le> 1" using insert by simp
  show ?case
  proof (cases "f x = 0")
    case True then show ?thesis using insert IH by simp
  next
    case False
    have "\<forall>y\<in>S. f y = 0"
    proof
      fix y assume y: "y \<in> S"
      then have "x \<noteq> y" using insert.hyps(2) by blast
      then have "f x = 0 \<or> f y = 0" using insert.prems(2)[rule_format, of x y] y by simp
      then show "f y = 0" using False by simp
    qed
    then show ?thesis using insert by simp
  qed
qed simp

lemma wfc_bcfg:
  assumes w: "wfc R P X" and B: "B \<subseteq> P" and b: "b \<in> B"
  shows "wfc (insert b R) ((P - earlier B b) \<inter> N b) ((X \<union> earlier B b) \<inter> N b)"
proof -
  have "wfc R (P - earlier B b) (X \<union> earlier B b)"
    by (rule wfc_move[OF w]) (use B in \<open>auto simp: earlier_def\<close>)
  moreover have "b \<in> P - earlier B b" using b B by (auto simp: earlier_def)
  ultimately show ?thesis by (rule branch_exact(1))
qed

lemma count_sum_mset_fun: "count (\<Sum>b\<in>S. F b) c = (\<Sum>b\<in>S. count (F b) c)"
  by (induction S rule: infinite_finite_induct) auto

lemma below_distinct:
  assumes "wfc R P X"
  shows "(\<forall>c\<in>#below (R, P, X). R \<subseteq> fst c \<and> fst c \<subseteq> R \<union> P) \<and> (\<forall>c. count (below (R, P, X)) c \<le> 1)"
  using assms
proof (induction "card P" arbitrary: R P X rule: less_induct)
  case less
  note w = less.prems
  show ?case
  proof (cases "P = {}")
    case True then show ?thesis using work_closed[of P R X] by auto
  next
    case ne: False
    let ?B = "P - N (\<sigma> R P X)"
    let ?F = "\<lambda>b. below (bcfg R P X ?B b)"
    have fP: "finite P" by (rule wfc_finite[OF w])
    have eq: "below (R, P, X) = {#(R, P, X)#} + (\<Sum>b\<in>?B. ?F b)" using work_open[OF w ne] by simp
    have IH: "(\<forall>c\<in>#?F b. insert b R \<subseteq> fst c \<and> fst c \<subseteq> insert b R \<union> (P - earlier ?B b) \<inter> N b) \<and>
              (\<forall>c. count (?F b) c \<le> 1)" if "b \<in> ?B" for b
      unfolding bcfg_def using that
      by (intro less.hyps bcfg_smaller[OF fP] wfc_bcfg[OF w]) auto
    have nR: "b \<notin> R" if "b \<in> P" for b using wfc_not_in_R[OF w] that by blast
    have excl: "count (?F b) c = 0 \<or> count (?F b') c = 0"
      if b: "b \<in> ?B" "b' \<in> ?B" and lt: "b < b'" for b b' c
    proof (rule ccontr)
      assume "\<not> ?thesis"
      then have "c \<in># ?F b" "c \<in># ?F b'" by (simp_all add: count_eq_zero_iff)
      then have "b \<in> fst c" "fst c \<subseteq> insert b' R \<union> (P - earlier ?B b') \<inter> N b'"
        using IH[OF b(1)] IH[OF b(2)] by blast+
      moreover have "b \<in> earlier ?B b'" using b lt by (simp add: earlier_def)
      ultimately show False using nR[of b] b lt by auto
    qed
    have one: "(\<Sum>b\<in>?B. count (?F b) c) \<le> 1" for c
    proof (rule sum_le_1)
      show "finite ?B" using fP by simp
      show "\<forall>b\<in>?B. count (?F b) c \<le> 1" using IH by blast
      show "\<forall>b\<in>?B. \<forall>b'\<in>?B. b \<noteq> b' \<longrightarrow> count (?F b) c = 0 \<or> count (?F b') c = 0"
        using excl by (metis neq_iff)
    qed
    have mem: "\<exists>b\<in>?B. c \<in># ?F b" if "c \<in># (\<Sum>b\<in>?B. ?F b)" for c
    proof (rule ccontr)
      assume "\<not> ?thesis"
      then have "count (\<Sum>b\<in>?B. ?F b) c = 0"
        unfolding count_sum_mset_fun by (intro sum.neutral) (simp add: count_eq_zero_iff)
      then show False using that by (simp add: count_eq_zero_iff)
    qed
    have self: "count (\<Sum>b\<in>?B. ?F b) (R, P, X) = 0"
    proof (rule ccontr)
      assume "count (\<Sum>b\<in>?B. ?F b) (R, P, X) \<noteq> 0"
      then obtain b where b: "b \<in> ?B" "(R, P, X) \<in># ?F b"
        using mem by (meson count_eq_zero_iff)
      then have "b \<in> R" using IH[OF b(1)] by fastforce
      then show False using nR b(1) by blast
    qed
    have A: "R \<subseteq> fst c \<and> fst c \<subseteq> R \<union> P" if c: "c \<in># below (R, P, X)" for c
    proof (cases "c = (R, P, X)")
      case True then show ?thesis by simp
    next
      case False
      then have "c \<in># (\<Sum>b\<in>?B. ?F b)" using c unfolding eq by simp
      then obtain b where b: "b \<in> ?B" "c \<in># ?F b" using mem by blast
      then show ?thesis using IH[OF b(1)] by blast
    qed
    have "count (below (R, P, X)) c \<le> 1" for c
    proof (cases "c = (R, P, X)")
      case True then show ?thesis using self unfolding eq by simp
    next
      case False
      then have "count (below (R, P, X)) c = (\<Sum>b\<in>?B. count (?F b) c)"
        unfolding eq by (simp add: count_sum_mset_fun)
      then show ?thesis using one[of c] by simp
    qed
    then show ?thesis using A by blast
  qed
qed

text \<open>"Each once" holds for the initial configuration and for the canonical roots; for an arbitrary pool,
  which may hold the same element twice, only the equality of multisets holds.\<close>
theorem each_once:
  assumes "spstep\<^sup>*\<^sup>* (init_pool, {#}, {#}) (W, A, T)" and "\<nexists>s'. spstep (W, A, T) s'"
  shows "count T c \<le> 1"
proof -
  have "T = below ({}, V, {})"
    using trace_determined(2)[OF assms(1) wf_init_pool assms(2)] by (simp add: init_pool_def)
  then show ?thesis using below_distinct[OF wfc_root] by blast
qed

theorem each_once_roots:
  assumes "spstep\<^sup>*\<^sup>* (root_pool, {#}, {#}) (W, A, T)" and "\<nexists>s'. spstep (W, A, T) s'"
  shows "count T c \<le> 1"
proof -
  let ?F = "\<lambda>v. below ({v}, N v \<inter> {w. v < w}, N v \<inter> {w. w < v})"
  have T: "T = (\<Sum>v\<in>V. ?F v)"
    using trace_determined(2)[OF assms(1) wf_root_pool assms(2)]
    by (simp add: root_pool_def sum_mset_image_comp sum_mset_image_mset_set[OF finV])
  have excl: "count (?F v) c = 0 \<or> count (?F v') c = 0" if v: "v \<in> V" "v' \<in> V" "v < v'" for v v'
  proof (rule ccontr)
    assume "\<not> ?thesis"
    then have "c \<in># ?F v" "c \<in># ?F v'" by (simp_all add: count_eq_zero_iff)
    then have "v \<in> fst c" "fst c \<subseteq> {v'} \<union> (N v' \<inter> {w. v' < w})"
      using below_distinct[OF wfc_croot] v by blast+
    then show False using v(3) by auto
  qed
  have "(\<Sum>v\<in>V. count (?F v) c) \<le> 1"
  proof (rule sum_le_1[OF finV])
    show "\<forall>v\<in>V. count (?F v) c \<le> 1" using below_distinct[OF wfc_croot] by blast
    show "\<forall>v\<in>V. \<forall>v'\<in>V. v \<noteq> v' \<longrightarrow> count (?F v) c = 0 \<or> count (?F v') c = 0"
      using excl by (metis neq_iff)
  qed
  then show ?thesis unfolding T count_sum_mset_fun .
qed

end

end
