(* PIR_Items: items and the five rules Close, Open, Step, Divide, Drop of the PIR calculus.
     I1  configurations and items as pool elements, and their semantics (paper Defs. 1 and 2)
     I2  the division lemma (Lemma 5) and the branching lemma for a single vertex (Lemma 6)
     I3  the rules as a relation on pool elements; each rule preserves the semantics exactly
     I4  the pool: invariant, progress, termination, and exactness (Theorem 7) for every choice of
         pivots, branching vertices, divisions and order of the rules
     I5  the same from the pool of canonical roots (Corollary 8) *)
theory PIR_Items
  imports PIR
begin

section \<open>I1: configurations and items\<close>

datatype 'a elem =
    Cfg "'a set" "'a set" "'a set"            \<comment> \<open>configuration (R, P, X)\<close>
  | Itm "'a set" "'a set" "'a set" "'a set"   \<comment> \<open>item (R, P, X | B)\<close>

context pir_graph
begin

text \<open>The invariant @{const wfc} is the one of the paper: P and X are disjoint and P \<union> X = N(R).\<close>
lemma wfc_iff_common_neighbours:
  "wfc R P X \<longleftrightarrow> clique R \<and> P \<inter> X = {} \<and> P \<union> X = {w \<in> V. \<forall>r\<in>R. adj w r}"
  unfolding wfc_def using adj_irrefl by blast

text \<open>On configurations @{const semc} is the set of the paper: the condition on X is implied.\<close>
lemma semc_paper:
  assumes "wfc R P X"
  shows "semc R P X = {K. maxclq K \<and> R \<subseteq> K \<and> K \<subseteq> R \<union> P}"
  using wfc_parts(4)[OF assms] wfc_not_in_R[OF assms] unfolding semc_def by blast

fun wfe :: "'v elem \<Rightarrow> bool" where
  "wfe (Cfg R P X) \<longleftrightarrow> wfc R P X"
| "wfe (Itm R P X B) \<longleftrightarrow> wfc R P X \<and> B \<subseteq> P"

fun seme :: "'v elem \<Rightarrow> 'v set set" where
  "seme (Cfg R P X) = semc R P X"
| "seme (Itm R P X B) = {K \<in> semc R P X. K \<inter> B \<noteq> {}}"

lemma semc_finite: "finite (semc R P X)"
  by (rule finite_subset[OF _ maxclq_set_finite]) (auto simp: semc_def)

lemma seme_finite: "finite (seme z)"
  by (cases z) (auto simp: semc_finite)

lemma seme_maxclq: "K \<in> seme z \<Longrightarrow> maxclq K"
  by (cases z) (auto simp: semc_def)

section \<open>I2: division and branching\<close>

text \<open>Lemma 5: the earlier fragment B1 is moved from P to X in the later fragment.\<close>
lemma wfc_move:
  assumes "wfc R P X" and "B1 \<subseteq> P"
  shows "wfc R (P - B1) (X \<union> B1)"
  using assms unfolding wfc_iff_common_neighbours by blast

theorem divide_exact:
  assumes w: "wfc R P X" and B: "B1 \<union> B2 \<subseteq> P" and d: "B1 \<inter> B2 = {}"
  shows "wfe (Itm R P X B1)" and "wfe (Itm R (P - B1) (X \<union> B1) B2)"
    and "seme (Itm R P X (B1 \<union> B2)) = seme (Itm R P X B1) \<union> seme (Itm R (P - B1) (X \<union> B1) B2)"
    and "seme (Itm R P X B1) \<inter> seme (Itm R (P - B1) (X \<union> B1) B2) = {}"
proof -
  have w': "wfc R (P - B1) (X \<union> B1)" using wfc_move[OF w] B by blast
  show "wfe (Itm R P X B1)" using w B by simp
  show "wfe (Itm R (P - B1) (X \<union> B1) B2)" using w' B d by auto
  show "seme (Itm R P X (B1 \<union> B2)) = seme (Itm R P X B1) \<union> seme (Itm R (P - B1) (X \<union> B1) B2)"
    by (auto simp: semc_def)
  show "seme (Itm R P X B1) \<inter> seme (Itm R (P - B1) (X \<union> B1) B2) = {}"
    by (auto simp: semc_def)
qed

text \<open>Lemma 6 for one vertex.\<close>
theorem branch_exact:
  assumes w: "wfc R P X" and v: "v \<in> P"
  shows "wfc (insert v R) (P \<inter> N v) (X \<inter> N v)"
    and "semc (insert v R) (P \<inter> N v) (X \<inter> N v) = seme (Itm R P X {v})"
proof -
  note W = wfc_parts[OF w]
  have vV: "v \<in> V" and vR: "\<forall>r\<in>R. adj v r" using v W(2,5) by blast+
  have c: "clique (insert v R)" by (rule clique_insert[OF W(1) vV vR])
  have "P \<inter> N v \<union> X \<inter> N v = {w \<in> V. \<forall>r\<in>insert v R. adj w r}"
    using w adj_sym unfolding wfc_iff_common_neighbours by (auto simp: N_iff)
  then show w': "wfc (insert v R) (P \<inter> N v) (X \<inter> N v)"
    using c W(4) unfolding wfc_iff_common_neighbours by blast
  have nb: "k \<in> N v" if "maxclq K" "v \<in> K" "k \<in> K" "k \<noteq> v" for K k
    using that by (auto simp: maxclq_def clique_def N_iff)
  show "semc (insert v R) (P \<inter> N v) (X \<inter> N v) = seme (Itm R P X {v})"
    unfolding semc_paper[OF w'] seme.simps semc_paper[OF w] using v nb by blast
qed

section \<open>I3: the rules\<close>

text \<open>@{text "repl z Z O"}: a rule takes the element z, puts back the elements Z and reports O.\<close>
inductive repl :: "'v elem \<Rightarrow> 'v elem multiset \<Rightarrow> 'v set multiset \<Rightarrow> bool" where
  Close:  "P = {} \<Longrightarrow> repl (Cfg R P X) {#} (if X = {} then {#R#} else {#})"
| Open:   "P \<noteq> {} \<Longrightarrow> u \<in> P \<union> X \<Longrightarrow> repl (Cfg R P X) {#Itm R P X (P - N u)#} {#}"
| Step:   "v \<in> B \<Longrightarrow> repl (Itm R P X B)
             {#Cfg (insert v R) (P \<inter> N v) (X \<inter> N v), Itm R (P - {v}) (X \<union> {v}) (B - {v})#} {#}"
| Divide: "B = B1 \<union> B2 \<Longrightarrow> B1 \<inter> B2 = {} \<Longrightarrow> B1 \<noteq> {} \<Longrightarrow> B2 \<noteq> {} \<Longrightarrow>
             repl (Itm R P X B) {#Itm R P X B1, Itm R (P - B1) (X \<union> B1) B2#} {#}"
| Drop:   "repl (Itm R P X {}) {#} {#}"

lemma repl_wfe:
  assumes "repl z Z Out" and "wfe z" and "z' \<in># Z"
  shows "wfe z'"
  using assms
proof (induction rule: repl.induct)
  case (Open P u X R) then show ?case by auto
next
  case (Step v B R P X)
  have w: "wfc R P X" and B: "B \<subseteq> P" using Step.prems by auto
  have vP: "v \<in> P" using Step.hyps B by blast
  have "wfc (insert v R) (P \<inter> N v) (X \<inter> N v)" by (rule branch_exact(1)[OF w vP])
  moreover have "wfc R (P - {v}) (X \<union> {v})" by (rule wfc_move[OF w]) (use vP in blast)
  moreover have "B - {v} \<subseteq> P - {v}" using B by blast
  ultimately show ?case using Step.prems(2) by (auto simp del: Un_insert_right)
next
  case (Divide B B1 B2 R P X)
  have w: "wfc R P X" and B: "B1 \<union> B2 \<subseteq> P" using Divide by auto
  show ?case using divide_exact(1,2)[OF w B Divide.hyps(2)] Divide.prems(2) by auto
qed auto

text \<open>The cliques of an element, each once, as a multiset.\<close>
definition msem :: "'v elem \<Rightarrow> 'v set multiset" where
  "msem z = mset_set (seme z)"

lemma msem_disjoint_union:
  "seme z = seme z1 \<union> seme z2 \<Longrightarrow> seme z1 \<inter> seme z2 = {} \<Longrightarrow> msem z = msem z1 + msem z2"
  by (simp add: msem_def mset_set_Union seme_finite)

lemma open_exact:
  assumes w: "wfc R P X" and u: "u \<in> P \<union> X"
  shows "seme (Cfg R P X) = seme (Itm R P X (P - N u))"
proof -
  have "u \<in> V" "\<forall>r\<in>R. adj u r" using u wfc_parts(2,3,5)[OF w] by blast+
  then show ?thesis using pivot_hits[OF w] by fastforce
qed

text \<open>Every rule reports and puts back exactly the cliques of the element it takes, each once.\<close>
theorem repl_exact:
  assumes "repl z Z Out" and "wfe z"
  shows "msem z = Out + (\<Sum>z'\<in>#Z. msem z')"
  using assms
proof (induction rule: repl.induct)
  case (Close P R X)
  then show ?case using terminal_exact[of R X] by (simp add: msem_def obsc_def)
next
  case (Open P u X R)
  then show ?case using open_exact[of R P X u] by (simp add: msem_def)
next
  case (Step v B R P X)
  have w: "wfc R P X" and B: "B \<subseteq> P" using Step.prems by auto
  have vP: "v \<in> P" using Step.hyps B by blast
  have e: "B = {v} \<union> (B - {v})" using Step.hyps by blast
  have s: "{v} \<union> (B - {v}) \<subseteq> P" using vP B by blast
  have d: "{v} \<inter> (B - {v}) = {}" by blast
  have "msem (Itm R P X B) = msem (Itm R P X {v}) + msem (Itm R (P - {v}) (X \<union> {v}) (B - {v}))"
    using divide_exact(3,4)[OF w s d] e by (intro msem_disjoint_union) metis+
  moreover have "msem (Itm R P X {v}) = msem (Cfg (insert v R) (P \<inter> N v) (X \<inter> N v))"
    using branch_exact(2)[OF w vP] by (simp add: msem_def)
  ultimately show ?case by simp
next
  case (Divide B B1 B2 R P X)
  have w: "wfc R P X" and B: "B1 \<union> B2 \<subseteq> P" using Divide by auto
  have "msem (Itm R P X B) = msem (Itm R P X B1) + msem (Itm R (P - B1) (X \<union> B1) B2)"
    unfolding Divide.hyps(1)
    by (rule msem_disjoint_union[OF divide_exact(3,4)[OF w B Divide.hyps(2)]])
  then show ?case by simp
next
  case Drop show ?case by (simp add: msem_def)
qed

section \<open>I4: the pool\<close>

text \<open>A state is the pool W and the answer A.  A step applies one rule to one element, in any order.\<close>
type_synonym 'a pstate = "'a elem multiset \<times> 'a set multiset"

inductive pstep :: "'v pstate \<Rightarrow> 'v pstate \<Rightarrow> bool" where
  "z \<in># W \<Longrightarrow> repl z Z Out \<Longrightarrow> pstep (W, A) (W - {#z#} + Z, A + Out)"

definition wfp_pool :: "'v elem multiset \<Rightarrow> bool" where
  "wfp_pool W \<longleftrightarrow> (\<forall>z\<in>#W. wfe z)"

text \<open>The cliques already reported plus those that the pool still stands for.\<close>
definition total :: "'v pstate \<Rightarrow> 'v set multiset" where
  "total s = snd s + (\<Sum>z\<in>#fst s. msem z)"

lemma pstep_wf: "pstep s s' \<Longrightarrow> wfp_pool (fst s) \<Longrightarrow> wfp_pool (fst s')"
proof (induction rule: pstep.induct)
  case (1 z W Z Out A)
  have "wfe z" using 1 by (simp add: wfp_pool_def)
  then have "\<forall>x\<in>#Z. wfe x" using repl_wfe[OF 1(2)] by blast
  then show ?case using 1(3) by (auto simp: wfp_pool_def dest: in_diffD)
qed

lemma pstep_total:
  assumes "pstep s s'" and "wfp_pool (fst s)"
  shows "total s' = total s"
  using assms
proof (induction rule: pstep.induct)
  case (1 z W Z Out A)
  have "msem z = Out + (\<Sum>z'\<in>#Z. msem z')"
    using repl_exact[OF 1(2)] 1 by (simp add: wfp_pool_def)
  moreover have "(\<Sum>z\<in>#W. msem z) = msem z + (\<Sum>z\<in>#W - {#z#}. msem z)"
    by (rule sum_mset_remove1[OF 1(1)])
  ultimately show ?case by (simp add: total_def ac_simps)
qed

lemma psteps_invariant:
  assumes "pstep\<^sup>*\<^sup>* s s'" and "wfp_pool (fst s)"
  shows "wfp_pool (fst s') \<and> total s' = total s"
  using assms by (induction rule: rtranclp_induct) (auto simp: pstep_wf pstep_total)

lemma progress_elem:
  "\<exists>Z Out. repl z Z Out"
proof (cases z)
  case (Cfg R P X)
  show ?thesis
  proof (cases "P = {}")
    case True
    show ?thesis unfolding Cfg by (intro exI, rule repl.Close[OF True])
  next
    case False
    then obtain u where "u \<in> P \<union> X" by blast
    then show ?thesis unfolding Cfg by (intro exI, rule repl.Open[OF False])
  qed
next
  case (Itm R P X B)
  show ?thesis
  proof (cases "B = {}")
    case True then show ?thesis using Itm repl.Drop by blast
  next
    case False
    then obtain v where "v \<in> B" by blast
    then show ?thesis using Itm repl.Step by blast
  qed
qed

lemma pool_progress: "W \<noteq> {#} \<Longrightarrow> \<exists>s'. pstep (W, A) s'"
proof -
  assume "W \<noteq> {#}"
  then obtain z where z: "z \<in># W" by (rule multiset_nonemptyE)
  obtain Z Out where "repl z Z Out" using progress_elem by blast
  then show ?thesis using pstep.intros[OF z] by blast
qed

text \<open>Termination.  Elements are ordered by |P|, then configurations above items, then |B|.\<close>
fun key :: "'v elem \<Rightarrow> nat \<times> nat \<times> nat" where
  "key (Cfg R P X) = (card P, 1, 0)"
| "key (Itm R P X B) = (card P, 0, card B)"

definition erel :: "('v elem \<times> 'v elem) set" where
  "erel = inv_image (less_than <*lex*> less_than <*lex*> less_than) key"

lemma erel_iff:
  "(x, y) \<in> erel \<longleftrightarrow> (key x, key y) \<in> less_than <*lex*> less_than <*lex*> less_than"
  by (simp add: erel_def)

lemma wf_erel: "wf erel"
  unfolding erel_def by (intro wf_inv_image wf_lex_prod wf_less_than)

lemma wfc_finite: "wfc R P X \<Longrightarrow> finite P"
  by (rule finite_subset[OF wfc_parts(2) finV])

lemma repl_smaller:
  assumes "repl z Z Out" and "wfe z" and "z' \<in># Z"
  shows "(z', z) \<in> erel"
  using assms
proof (induction rule: repl.induct)
  case (Open P u X R) then show ?case by (auto simp: erel_iff)
next
  case (Step v B R P X)
  have fP: "finite P" and vP: "v \<in> P" using Step wfc_finite by auto
  have "card (P \<inter> N v) < card P" "card (P - {v}) < card P"
    using vP not_in_N by (intro psubset_card_mono[OF fP]; blast)+
  then show ?case using Step.prems(2) by (auto simp: erel_iff)
next
  case (Divide B B1 B2 R P X)
  have fP: "finite P" and B: "B \<subseteq> P" using Divide wfc_finite by auto
  have fB: "finite B" by (rule finite_subset[OF B fP])
  have "card B1 < card B" using Divide.hyps by (intro psubset_card_mono[OF fB]) blast
  moreover have "card (P - B1) < card P" using Divide.hyps B by (intro psubset_card_mono[OF fP]) blast
  ultimately show ?case using Divide.prems(2) by (auto simp: erel_iff)
qed auto

lemma pstep_smaller:
  assumes "pstep s s'" and "wfp_pool (fst s)"
  shows "(fst s', fst s) \<in> mult erel"
  using assms
proof (induction rule: pstep.induct)
  case (1 z W Z Out A)
  have "\<forall>k\<in>#Z. \<exists>j\<in>#{#z#}. (k, j) \<in> erel"
    using repl_smaller[OF 1(2)] 1 by (simp add: wfp_pool_def)
  then have "(W - {#z#} + Z, W - {#z#} + {#z#}) \<in> mult erel"
    by (intro one_step_implies_mult) auto
  then show ?case using 1(1) by simp
qed

text \<open>No execution is infinite, whatever the pool it starts from.\<close>
theorem pool_terminates:
  assumes w: "wfp_pool (fst (f 0))"
  shows "\<not> (\<forall>i. pstep (f i) (f (Suc i)))"
proof
  assume a: "\<forall>i. pstep (f i) (f (Suc i))"
  have "wfp_pool (fst (f i))" for i
    by (induction i) (use w a pstep_wf in blast)+
  then have "\<forall>i. (fst (f (Suc i)), fst (f i)) \<in> mult erel" using a pstep_smaller by blast
  then have "\<exists>g. \<forall>i. (g (Suc i), g i) \<in> mult erel"
    by (intro exI[of _ "\<lambda>i. fst (f i)"])
  then show False using wf_mult[OF wf_erel] unfolding wf_iff_no_infinite_down_chain by blast
qed

text \<open>Theorem 7 for an arbitrary starting pool: if no rule applies, the pool is empty and the answer
  holds the cliques of every starting element, each once per element.\<close>
theorem items_exact_from:
  assumes run: "pstep\<^sup>*\<^sup>* (W0, {#}) (W, A)" and w: "wfp_pool W0" and stuck: "\<nexists>s'. pstep (W, A) s'"
  shows "W = {#}" and "A = (\<Sum>z\<in>#W0. msem z)"
proof -
  show e: "W = {#}" using stuck pool_progress by blast
  show "A = (\<Sum>z\<in>#W0. msem z)" using psteps_invariant[OF run] w e by (simp add: total_def)
qed

definition init_pool :: "'v elem multiset" where
  "init_pool = {#Cfg {} V {}#}"

lemma wf_init_pool: "wfp_pool init_pool"
  by (simp add: wfp_pool_def init_pool_def wfc_root)

lemma total_init_pool: "(\<Sum>z\<in>#init_pool. msem z) = mset_set {K. maxclq K}"
  by (simp add: init_pool_def msem_def semc_root)

text \<open>Theorem 7.\<close>
theorem items_exactly_once:
  assumes "pstep\<^sup>*\<^sup>* (init_pool, {#}) (W, A)" and "\<nexists>s'. pstep (W, A) s'"
  shows "W = {#}" and "A = mset_set {K. maxclq K}"
    and "count A K = (if maxclq K then 1 else 0)"
proof -
  show "W = {#}" by (rule items_exact_from(1)[OF assms(1) wf_init_pool assms(2)])
  show A: "A = mset_set {K. maxclq K}"
    using items_exact_from(2)[OF assms(1) wf_init_pool assms(2)] total_init_pool by simp
  show "count A K = (if maxclq K then 1 else 0)"
    unfolding A using maxclq_set_finite by (simp add: count_mset_set')
qed

text \<open>At every moment, finished or not, the answer holds no wrong clique and no repetition.\<close>
theorem items_safe:
  assumes "pstep\<^sup>*\<^sup>* (init_pool, {#}) (W, A)"
  shows "A \<subseteq># mset_set {K. maxclq K}"
  using psteps_invariant[OF assms] wf_init_pool total_init_pool
  by (simp add: total_def) (metis mset_subset_eq_add_left)

section \<open>I5: canonical roots\<close>

definition root_pool :: "'v elem multiset" where
  "root_pool = image_mset (\<lambda>v. Cfg {v} (N v \<inter> {w. v < w}) (N v \<inter> {w. w < v})) (mset_set V)"

lemma wf_root_pool: "wfp_pool root_pool"
  using wfc_croot finV by (auto simp: wfp_pool_def root_pool_def)

lemma mset_set_UN_disjoint:
  assumes "finite I" and "\<forall>i\<in>I. finite (F i)" and "\<forall>i\<in>I. \<forall>j\<in>I. i \<noteq> j \<longrightarrow> F i \<inter> F j = {}"
  shows "(\<Sum>i\<in>I. mset_set (F i)) = mset_set (\<Union>i\<in>I. F i)"
  using assms
proof (induction rule: finite_induct)
  case (insert i I)
  have "F i \<inter> F j = {}" if "j \<in> I" for j
    using insert.prems(2) insert.hyps(2) that by (metis insertCI)
  then have "F i \<inter> (\<Union>j\<in>I. F j) = {}" by blast
  then show ?case using insert by (simp add: mset_set_Union)
qed simp

lemma total_root_pool:
  assumes "V \<noteq> {}"
  shows "(\<Sum>z\<in>#root_pool. msem z) = mset_set {K. maxclq K}"
proof -
  let ?A = "\<lambda>v. {K. maxclq K \<and> K \<noteq> {} \<and> Min K = v}"
  have "(\<Sum>z\<in>#root_pool. msem z) = (\<Sum>v\<in>V. mset_set (?A v))"
    unfolding root_pool_def sum_mset_image_comp sum_mset_image_mset_set[OF finV]
    by (rule sum.cong) (simp_all add: msem_def semc_croot)
  also have "\<dots> = mset_set (\<Union>v\<in>V. ?A v)"
    by (rule mset_set_UN_disjoint[OF finV])
      (auto intro: finite_subset[OF _ maxclq_set_finite])
  also have "(\<Union>v\<in>V. ?A v) = {K. maxclq K}"
  proof -
    have "Min K \<in> V" if "maxclq K" "K \<noteq> {}" for K
      using Min_in[OF maxclq_finite[OF that(1)] that(2)] that(1) by (auto simp: maxclq_def clique_def)
    then show ?thesis using maxclq_nonempty[OF assms] by blast
  qed
  finally show ?thesis .
qed

text \<open>Corollary 8: the same from the pool of canonical roots.\<close>
theorem items_exactly_once_roots:
  assumes "V \<noteq> {}" and "pstep\<^sup>*\<^sup>* (root_pool, {#}) (W, A)" and "\<nexists>s'. pstep (W, A) s'"
  shows "W = {#}" and "A = mset_set {K. maxclq K}"
  using items_exact_from[OF assms(2) wf_root_pool assms(3)] total_root_pool[OF assms(1)] by simp_all

end

end
