(* PIR_Framework: the part of the CTS development that the PIR proof uses, in one theory.
   Taken unchanged (apart from removing unused lemmas) from CTS_Core, CTS_Valuation, CTS_Exactness
   and the work-pool section of CTS_Parallel.
     - labelled transition systems with a decreasing measure (locales cts, cts_wf)
     - the valuation into a commutative monoid (val, val_eq)
     - local exactness implies global exactness (locale cts_exact, local_to_global, counting_exact)
     - the work pool with SPLIT and EVALUATE steps and its invariant (par_step, pinv, pinv_step) *)
theory PIR_Framework
  imports Main "HOL-Library.Multiset"
begin

section \<open>Labelled transition systems\<close>

text \<open>A labelled CTS: finite sets of enabled labels and a (total) step function.
  Only the values of @{text step} on enabled labels are ever used.\<close>
locale cts =
  fixes en   :: "'c \<Rightarrow> 'l set"
    and step :: "'c \<Rightarrow> 'l \<Rightarrow> 'c"
    and c0   :: "'c"
  assumes en_finite: "finite (en c)"

text \<open>A measure into the naturals that every step decreases.\<close>
locale cts_wf = cts en step c0
  for en :: "'c \<Rightarrow> 'l set" and step :: "'c \<Rightarrow> 'l \<Rightarrow> 'c" and c0 :: 'c +
  fixes mu :: "'c \<Rightarrow> nat"
  assumes mu_dec: "l \<in> en c \<Longrightarrow> mu (step c l) < mu c"

section \<open>Valuations\<close>

declare sum.cong [fundef_cong]

context cts_wf
begin

function val :: "('c \<Rightarrow> 'k::comm_monoid_add) \<Rightarrow> 'c \<Rightarrow> 'k" where
  "val g c = g c + (\<Sum>l\<in>en c. val g (step c l))"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(g, c). mu c)") (auto simp: mu_dec)

declare val.simps [simp del]

lemma val_eq: "val g c = g c + (\<Sum>l\<in>en c. val g (step c l))"
  by (rule val.simps)

end

section \<open>Local exactness implies global exactness\<close>

locale cts_exact = cts_wf en step c0 mu
  for en :: "'c \<Rightarrow> 'l set" and step and c0 and mu +
  fixes Sem :: "'c \<Rightarrow> 's set" and Obs :: "'c \<Rightarrow> 's set"
  assumes E1: "Sem c = Obs c \<union> (\<Union>l\<in>en c. Sem (step c l))"
    and E2_obs: "l \<in> en c \<Longrightarrow> Obs c \<inter> Sem (step c l) = {}"
    and E2_succ: "l \<in> en c \<Longrightarrow> l' \<in> en c \<Longrightarrow> l \<noteq> l' \<Longrightarrow> Sem (step c l) \<inter> Sem (step c l') = {}"
    and Sem_finite: "finite (Sem c)"
begin

lemma sum_Sem_split:
  fixes \<gamma> :: "'s \<Rightarrow> 'k::comm_monoid_add"
  shows "(\<Sum>s\<in>Sem c. \<gamma> s) = (\<Sum>s\<in>Obs c. \<gamma> s) + (\<Sum>l\<in>en c. \<Sum>s\<in>Sem (step c l). \<gamma> s)"
proof -
  let ?U = "\<Union>l\<in>en c. Sem (step c l)"
  have fin: "finite (Obs c \<union> ?U)" using Sem_finite[of c] E1[of c] by simp
  then have finO: "finite (Obs c)" and finU: "finite ?U" by simp_all
  have disj: "Obs c \<inter> ?U = {}" using E2_obs by blast
  have dj: "\<forall>l\<in>en c. \<forall>l'\<in>en c. l \<noteq> l' \<longrightarrow> Sem (step c l) \<inter> Sem (step c l') = {}"
    using E2_succ by blast
  have fS: "\<forall>l\<in>en c. finite (Sem (step c l))" using Sem_finite by blast
  have A: "(\<Sum>s\<in>Sem c. \<gamma> s) = (\<Sum>s\<in>Obs c \<union> ?U. \<gamma> s)"
    by (simp only: E1[of c])
  have B: "(\<Sum>s\<in>Obs c \<union> ?U. \<gamma> s) = (\<Sum>s\<in>Obs c. \<gamma> s) + (\<Sum>s\<in>?U. \<gamma> s)"
    by (rule sum.union_disjoint[OF finO finU disj])
  have C: "(\<Sum>s\<in>?U. \<gamma> s) = (\<Sum>l\<in>en c. \<Sum>s\<in>Sem (step c l). \<gamma> s)"
    by (rule sum.UNION_disjoint[OF en_finite fS dj])
  show ?thesis using A B C by simp
qed

theorem local_to_global:
  fixes \<gamma> :: "'s \<Rightarrow> 'k::comm_monoid_add"
  shows "val (\<lambda>d. \<Sum>s\<in>Obs d. \<gamma> s) c = (\<Sum>s\<in>Sem c. \<gamma> s)"
proof (induction c rule: measure_induct_rule[of mu])
  case (less c)
  have "val (\<lambda>d. \<Sum>s\<in>Obs d. \<gamma> s) c
        = (\<Sum>s\<in>Obs c. \<gamma> s) + (\<Sum>l\<in>en c. val (\<lambda>d. \<Sum>s\<in>Obs d. \<gamma> s) (step c l))"
    by (rule val_eq)
  also have "\<dots> = (\<Sum>s\<in>Obs c. \<gamma> s) + (\<Sum>l\<in>en c. \<Sum>s\<in>Sem (step c l). \<gamma> s)"
    by (simp add: less.IH mu_dec cong: sum.cong)
  also have "\<dots> = (\<Sum>s\<in>Sem c. \<gamma> s)"
    by (rule sum_Sem_split[symmetric])
  finally show ?case .
qed

text \<open>Counting: with @{text "\<gamma> = 1"} the counting valuation is the number of solutions.\<close>
corollary counting_exact: "val (\<lambda>d. card (Obs d)) c = card (Sem c)"
  using local_to_global[of "\<lambda>_. 1::nat" c] by simp

end

section \<open>The work pool\<close>

lemma sum_mset_image_mset_set:
  "finite A \<Longrightarrow> sum_mset (image_mset f (mset_set A)) = sum f A"
  by (induction rule: finite_induct) auto

lemma sum_mset_image_comp:
  "sum_mset (image_mset f (image_mset h M)) = sum_mset (image_mset (\<lambda>x. f (h x)) M)"
  by (induction M) auto

lemma sum_mset_remove1:
  assumes "x \<in># M"
  shows "sum_mset (image_mset f M) = f x + sum_mset (image_mset f (M - {#x#}))"
proof -
  from assms obtain N where "M = add_mset x N" by (blast dest: multi_member_split)
  then show ?thesis by simp
qed

context cts_wf
begin

text \<open>The children of a work item, as a multiset (one item per enabled label).\<close>
definition kids :: "'c \<Rightarrow> 'c multiset" where
  "kids c = image_mset (step c) (mset_set (en c))"

lemma kids_sum: "sum_mset (image_mset (val g) (kids c)) = (\<Sum>l\<in>en c. val g (step c l))"
  unfolding kids_def sum_mset_image_comp by (rule sum_mset_image_mset_set[OF en_finite])

text \<open>Work items are configurations in a multiset; partial results are a multiset of values.
  SPLIT replaces an item by all its children and records its own contribution; EVALUATE replaces an
  item by its value.\<close>
inductive par_step :: "('c \<Rightarrow> 'k::comm_monoid_add) \<Rightarrow> 'c multiset \<times> 'k multiset \<Rightarrow> 'c multiset \<times> 'k multiset \<Rightarrow> bool"
  for g where
  split:    "c \<in># W \<Longrightarrow> par_step g (W, R) (W - {#c#} + kids c, add_mset (g c) R)"
| evaluate: "c \<in># W \<Longrightarrow> par_step g (W, R) (W - {#c#}, add_mset (val g c) R)"

definition pinv :: "('c \<Rightarrow> 'k::comm_monoid_add) \<Rightarrow> 'c multiset \<times> 'k multiset \<Rightarrow> 'k" where
  "pinv g s = sum_mset (snd s) + sum_mset (image_mset (val g) (fst s))"

lemma pinv_step: "par_step g s s' \<Longrightarrow> pinv g s' = pinv g s"
proof (induction rule: par_step.induct)
  case (split c W R)
  have A: "sum_mset (image_mset (val g) W) = val g c + sum_mset (image_mset (val g) (W - {#c#}))"
    by (rule sum_mset_remove1[OF split.hyps])
  have B: "val g c = g c + (\<Sum>l\<in>en c. val g (step c l))" by (rule val_eq)
  show ?case unfolding pinv_def using A B kids_sum[of g c] by (simp add: ac_simps)
next
  case (evaluate c W R)
  have A: "sum_mset (image_mset (val g) W) = val g c + sum_mset (image_mset (val g) (W - {#c#}))"
    by (rule sum_mset_remove1[OF evaluate.hyps])
  show ?case unfolding pinv_def using A by (simp add: ac_simps)
qed

end

end
