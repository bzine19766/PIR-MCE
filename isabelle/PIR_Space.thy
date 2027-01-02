(* PIR_Space: the bounds that rest on Tomita's pivot.
     B1  the branch budget (Lemma 11)
     B2  the number of configurations (Theorem 12)
     B3  a depth-first worker: at most p0 untried branching vertices, whether or not a worker keeps both
         fragments of a division (Theorem 14(a), first part)
     B4  at most omega nonempty items if a division keeps one fragment and gives the other away
         (Theorem 14(a), second part), and the graph K33 that shows that this condition is needed
     B5  q workers with a shared queue
     B6  all children at once, newest first: at most p0 configurations (Theorem 14(b)) *)
theory PIR_Space
  imports PIR_Schedule Complex_Main
begin

context pir_graph
begin

section \<open>B1: the branch budget\<close>

definition maxpiv :: "'v set \<Rightarrow> 'v set \<Rightarrow> 'v \<Rightarrow> bool" where
  "maxpiv P X u \<longleftrightarrow> u \<in> P \<union> X \<and> (\<forall>z\<in>P \<union> X. card (P \<inter> N z) \<le> card (P \<inter> N u))"

lemma card_branching:
  assumes "finite P"
  shows "card (P - N u) + card (P \<inter> N u) = card P"
proof -
  have "card ((P - N u) \<union> (P \<inter> N u)) = card (P - N u) + card (P \<inter> N u)"
    by (rule card_Un_disjoint) (use assms in auto)
  moreover have "(P - N u) \<union> (P \<inter> N u) = P" by blast
  ultimately show ?thesis by simp
qed

text \<open>The items that descend from an item by Step and Divide, without entering a branch.\<close>
inductive desc :: "'v elem \<Rightarrow> 'v elem \<Rightarrow> bool" where
  self:   "desc z z"
| rest:   "desc z (Itm R P X B) \<Longrightarrow> v \<in> B \<Longrightarrow> desc z (Itm R (P - {v}) (X \<union> {v}) (B - {v}))"
| first:  "desc z (Itm R P X (B1 \<union> B2)) \<Longrightarrow> B1 \<inter> B2 = {} \<Longrightarrow> desc z (Itm R P X B1)"
| second: "desc z (Itm R P X (B1 \<union> B2)) \<Longrightarrow> B1 \<inter> B2 = {} \<Longrightarrow> desc z (Itm R (P - B1) (X \<union> B1) B2)"

lemma desc_sub:
  assumes "desc z z'" and "z = Itm R0 P0 X0 B0" and "z' = Itm R P X B"
  shows "P \<subseteq> P0 \<and> B \<subseteq> B0"
  using assms
proof (induction arbitrary: R P X B rule: desc.induct)
  case (self z) then show ?case by simp
next
  case (rest z R1 P1 X1 B1 v)
  have "P1 \<subseteq> P0 \<and> B1 \<subseteq> B0" by (rule rest.IH[OF rest.prems(1) refl])
  then show ?case using rest.prems(2) by auto
next
  case (first z R1 P1 X1 B1 B2)
  have "P1 \<subseteq> P0 \<and> B1 \<union> B2 \<subseteq> B0" by (rule first.IH[OF first.prems(1) refl])
  then show ?case using first.prems(2) by auto
next
  case (second z R1 P1 X1 B1 B2)
  have "P1 \<subseteq> P0 \<and> B1 \<union> B2 \<subseteq> B0" by (rule second.IH[OF second.prems(1) refl])
  then show ?case using second.prems(2) by auto
qed

text \<open>Lemma 11, one step: the next configuration has at most p - k candidates.\<close>
lemma budget_step:
  assumes f: "finite P" and u: "maxpiv P X u"
    and d: "desc (Itm R P X (P - N u)) (Itm R P' X' B')" and v: "v \<in> B'"
  shows "card (P' \<inter> N v) + card (P - N u) \<le> card P"
proof -
  have "P' \<subseteq> P" "v \<in> P" using desc_sub[OF d refl refl] v by blast+
  then have "card (P' \<inter> N v) \<le> card (P \<inter> N v)" by (intro card_mono) (use f in auto)
  also have "\<dots> \<le> card (P \<inter> N u)" using u \<open>v \<in> P\<close> by (simp add: maxpiv_def)
  finally show ?thesis using card_branching[OF f, of u] by simp
qed

text \<open>Lemma 11: along a path of configurations the branching vertices add up to at most p_0.\<close>
theorem branch_budget:
  fixes P X B :: "nat \<Rightarrow> 'v set" and R :: "nat \<Rightarrow> 'v set"
  assumes f: "\<forall>i\<le>j. finite (P i)"
    and piv: "\<forall>i<j. \<exists>u. maxpiv (P i) (X i) u \<and> B i = P i - N u"
    and last: "B j \<subseteq> P j"
    and path: "\<forall>i<j. \<exists>P' X' B' v. desc (Itm (R i) (P i) (X i) (B i)) (Itm (R i) P' X' B') \<and> v \<in> B' \<and>
                 R (Suc i) = insert v (R i) \<and> P (Suc i) = P' \<inter> N v \<and> X (Suc i) = X' \<inter> N v"
  shows "\<forall>i<j. card (P (Suc i)) + card (B i) \<le> card (P i)"
    and "(\<Sum>i\<le>j. card (B i)) \<le> card (P 0)"
proof -
  show step: "\<forall>i<j. card (P (Suc i)) + card (B i) \<le> card (P i)"
  proof (intro allI impI)
    fix i assume i: "i < j"
    obtain u where u: "maxpiv (P i) (X i) u" "B i = P i - N u" using piv i by blast
    obtain P' X' B' v where d: "desc (Itm (R i) (P i) (X i) (B i)) (Itm (R i) P' X' B')" "v \<in> B'"
      "P (Suc i) = P' \<inter> N v" using path i by blast
    have "finite (P i)" using f i by simp
    then show "card (P (Suc i)) + card (B i) \<le> card (P i)"
      using budget_step[OF _ u(1) d(1)[unfolded u(2)] d(2)] u(2) d(3) by simp
  qed
  have "i \<le> j \<Longrightarrow> (\<Sum>m<i. card (B m)) + card (P i) \<le> card (P 0)" for i
  proof (induction i)
    case (Suc i)
    then have "card (P (Suc i)) + card (B i) \<le> card (P i)" using step by simp
    then show ?case using Suc by simp
  qed simp
  from this[of j] have "(\<Sum>m<j. card (B m)) + card (P j) \<le> card (P 0)" by simp
  moreover have "card (B j) \<le> card (P j)" using card_mono[OF _ last] f by simp
  ultimately show "(\<Sum>i\<le>j. card (B i)) \<le> card (P 0)"
    by (simp add: lessThan_Suc_atMost[symmetric])
qed

end

section \<open>B2: the number of configurations\<close>

lemma cube_le: "(k::nat) ^ 3 \<le> 3 ^ k"
proof (cases "k < 3")
  case True
  then have "k = 0 \<or> k = 1 \<or> k = 2" by linarith
  then show ?thesis by auto
next
  case False
  then have "3 \<le> k" by simp
  then show ?thesis
  proof (induction k rule: dec_induct)
    case base show ?case by simp
  next
    case (step n)
    have a: "3 * n ^ 2 \<le> n ^ 3" using step(1) by (simp add: power3_eq_cube power2_eq_square)
    have "3 * n \<le> n ^ 2" using step(1) by (simp add: power2_eq_square)
    then have b: "3 * n + 1 \<le> n ^ 3" using a step(1) by linarith
    have "(Suc n) ^ 3 = n ^ 3 + 3 * n ^ 2 + (3 * n + 1)"
      by (simp add: power3_eq_cube power2_eq_square algebra_simps)
    also have "\<dots> \<le> 3 * n ^ 3" using a b by simp
    also have "\<dots> \<le> 3 ^ Suc n" using step by simp
    finally show ?case .
  qed
qed

definition c3 :: real where "c3 = 3 powr (1/3)"

lemma c3_pow: "c3 ^ p = 3 powr (real p / 3)"
  by (simp add: c3_def powr_realpow[symmetric] powr_powr)

lemma c3_cube: "c3 ^ 3 = 3"
  by (simp add: c3_pow)

lemma c3_gt1: "1 < c3"
  unfolding c3_def by simp

lemma c3_lt: "c3 < 3/2"
proof (rule ccontr)
  assume "\<not> c3 < 3/2"
  then have "(3/2) ^ 3 \<le> c3 ^ 3" by (intro power_mono) auto
  then show False unfolding c3_cube by (simp add: power3_eq_cube)
qed

lemma k_le_c3: "real k \<le> c3 ^ k"
proof (rule power_le_imp_le_base)
  have "real k ^ Suc 2 = real (k ^ 3)" by (simp add: numeral_3_eq_3)
  also have "\<dots> \<le> real (3 ^ k)" using cube_le of_nat_le_iff by blast
  also have "\<dots> = (c3 ^ 3) ^ k" unfolding c3_cube by simp
  also have "\<dots> = (c3 ^ k) ^ Suc 2" by (simp add: power_mult[symmetric] mult.commute)
  finally show "real k ^ Suc 2 \<le> (c3 ^ k) ^ Suc 2" .
  show "0 \<le> c3 ^ k" using c3_gt1 by simp
qed

text \<open>The bound of Theorem 12: gamma * 3^(p/3) - 1 with gamma = 1 / (3^(1/3) - 1).\<close>
definition cfg_bound :: "nat \<Rightarrow> real" where
  "cfg_bound p = c3 ^ p / (c3 - 1) - 1"

lemma cfg_bound_paper: "cfg_bound p = (1 / (3 powr (1/3) - 1)) * 3 powr (real p / 3) - 1"
  by (simp add: cfg_bound_def c3_pow[symmetric]) (simp add: c3_def)

lemma cfg_bound_mono: "p \<le> q \<Longrightarrow> cfg_bound p \<le> cfg_bound q"
  using c3_gt1 by (simp add: cfg_bound_def divide_right_mono power_increasing)

lemma cfg_bound_ge1: "1 \<le> cfg_bound p"
proof -
  have "2 \<le> 1 / (c3 - 1)" using c3_gt1 c3_lt by (simp add: field_simps)
  also have "\<dots> \<le> c3 ^ p / (c3 - 1)" using c3_gt1 by (intro divide_right_mono) auto
  finally show ?thesis by (simp add: cfg_bound_def)
qed

lemma cfg_bound_rec:
  assumes "1 \<le> k" and "k \<le> p"
  shows "1 + real k * cfg_bound (p - k) \<le> cfg_bound p"
proof -
  have pos: "0 < c3 - 1" using c3_gt1 by simp
  have pk: "c3 ^ k * c3 ^ (p - k) = c3 ^ p" using assms(2) by (simp add: power_add[symmetric])
  show ?thesis
  proof (cases "k = 1")
    case True
    have "1 \<le> c3 ^ (p - 1)" using c3_gt1 by simp
    moreover have "c3 ^ p = c3 * c3 ^ (p - 1)" using pk True by simp
    moreover have "c3 * q / (c3 - 1) = q + q / (c3 - 1)" for q using pos by (simp add: field_simps)
    ultimately show ?thesis using True by (simp add: cfg_bound_def)
  next
    case False
    have "real k * c3 ^ (p - k) \<le> c3 ^ p"
      unfolding pk[symmetric] using k_le_c3[of k] c3_gt1 by (intro mult_right_mono) auto
    then have "real k * c3 ^ (p - k) / (c3 - 1) \<le> c3 ^ p / (c3 - 1)"
      using pos by (intro divide_right_mono) auto
    moreover have "2 \<le> real k" using assms(1) False by simp
    ultimately show ?thesis by (simp add: cfg_bound_def algebra_simps)
  qed
qed

locale pir_max_strategy = pir_strategy V adj \<sigma>
  for V :: "'v::linorder set" and adj and \<sigma> +
  assumes \<sigma>_max: "wfc R P X \<Longrightarrow> P \<noteq> {} \<Longrightarrow> maxpiv P X (\<sigma> R P X)"
begin

text \<open>Theorem 12: the configurations below and including one with p candidates.\<close>
theorem configuration_count:
  assumes "wfc R P X"
  shows "real (size (below (R, P, X))) \<le> (1 / (3 powr (1/3) - 1)) * 3 powr (real (card P) / 3) - 1"
  unfolding cfg_bound_paper[symmetric] using assms
proof (induction "card P" arbitrary: R P X rule: less_induct)
  case less
  note w = less.prems
  show ?case
  proof (cases "P = {}")
    case True then show ?thesis using work_closed[of P R X] cfg_bound_ge1[of 0] by simp
  next
    case ne: False
    let ?B = "P - N (\<sigma> R P X)"
    have fP: "finite P" by (rule wfc_finite[OF w])
    have eq: "size (below (R, P, X)) = 1 + (\<Sum>b\<in>?B. size (below (bcfg R P X ?B b)))"
      using work_open[OF w ne] by (simp add: size_multiset_sum)
    have one: "real (size (below (bcfg R P X ?B b))) \<le> cfg_bound (card P - card ?B)" if b: "b \<in> ?B" for b
    proof -
      let ?P = "(P - earlier ?B b) \<inter> N b"
      have "real (size (below (bcfg R P X ?B b))) \<le> cfg_bound (card ?P)"
        unfolding bcfg_def using b
        by (intro less.hyps bcfg_smaller[OF fP] wfc_bcfg[OF w]) auto
      moreover have "card ?P \<le> card (P \<inter> N b)" by (rule card_mono) (use fP in auto)
      moreover have "card (P \<inter> N b) \<le> card (P \<inter> N (\<sigma> R P X))"
        using \<sigma>_max[OF w ne] b by (simp add: maxpiv_def)
      moreover have "card (P \<inter> N (\<sigma> R P X)) = card P - card ?B"
        using card_branching[OF fP, of "\<sigma> R P X"] by simp
      ultimately have "real (size (below (bcfg R P X ?B b))) \<le> cfg_bound (card ?P)"
        and le: "card ?P \<le> card P - card ?B" by linarith+
      then show ?thesis using cfg_bound_mono[OF le] by linarith
    qed
    have "real (size (below (R, P, X))) \<le> 1 + real (card ?B) * cfg_bound (card P - card ?B)"
      unfolding eq using sum_bounded_above[of ?B "\<lambda>b. real (size (below (bcfg R P X ?B b)))", OF one]
      by simp
    also have "\<dots> \<le> cfg_bound (card P)"
    proof (cases "?B = {}")
      case True
      then have "card ?B = 0" by (simp only: card.empty)
      then show ?thesis using cfg_bound_ge1[of "card P"] by (simp only: of_nat_0 mult_zero_left add_0_right)
    next
      case False
      then have "1 \<le> card ?B" using fP by (simp add: Suc_leI card_gt_0_iff)
      moreover have "card ?B \<le> card P" by (rule card_mono[OF fP]) blast
      ultimately show ?thesis by (rule cfg_bound_rec)
    qed
    finally show ?thesis .
  qed
qed

end

text \<open>Such strategies exist: Tomita's pivot with ties to the least vertex.\<close>
lemma (in pir_graph) tomita_strategy: "pir_max_strategy V adj (\<lambda>R P X. piv P X)"
proof -
  have "maxpiv P X (piv P X)" if "wfc R P X" "P \<noteq> {}" for R P X
  proof -
    have "finite (P \<union> X)" by (rule finite_subset[OF _ finV]) (use wfc_parts(2,3)[OF that(1)] in blast)
    then show ?thesis using piv_props[of P X] that(2) by (simp add: maxpiv_def)
  qed
  then show ?thesis by unfold_locales (auto simp: maxpiv_def)
qed

section \<open>B3: one depth-first worker\<close>

context pir_graph
begin

text \<open>The worker holds a list of elements, newest first, and applies the rules to the newest.  The
  multiset D holds what it gives away in the step.  @{text Give1}, @{text Give2}, @{text Give}: an item
  anywhere in the list is divided and one fragment given away, or a whole element is given away.
  @{text Keep1}, @{text Keep2}: the newest item is divided and both fragments stay; these steps exist
  only if the flag k is set.  The pivot has the most neighbours among the candidates.\<close>
inductive dfs :: "bool \<Rightarrow> 'v elem list \<Rightarrow> 'v elem list \<Rightarrow> 'v elem multiset \<Rightarrow> bool" for k where
  Close: "P = {} \<Longrightarrow> dfs k (Cfg R P X # s) s {#}"
| Open:  "P \<noteq> {} \<Longrightarrow> maxpiv P X u \<Longrightarrow> dfs k (Cfg R P X # s) (Itm R P X (P - N u) # s) {#}"
| Step:  "v \<in> B \<Longrightarrow> dfs k (Itm R P X B # s)
            (Cfg (insert v R) (P \<inter> N v) (X \<inter> N v) # Itm R (P - {v}) (X \<union> {v}) (B - {v}) # s) {#}"
| Drop:  "dfs k (Itm R P X {} # s) s {#}"
| Give1: "B1 \<inter> B2 = {} \<Longrightarrow> B1 \<noteq> {} \<Longrightarrow> B2 \<noteq> {} \<Longrightarrow> dfs k (t @ Itm R P X (B1 \<union> B2) # s)
            (t @ Itm R P X B1 # s) {#Itm R (P - B1) (X \<union> B1) B2#}"
| Give2: "B1 \<inter> B2 = {} \<Longrightarrow> B1 \<noteq> {} \<Longrightarrow> B2 \<noteq> {} \<Longrightarrow> dfs k (t @ Itm R P X (B1 \<union> B2) # s)
            (t @ Itm R (P - B1) (X \<union> B1) B2 # s) {#Itm R P X B1#}"
| Give:  "dfs k (t @ z # s) (t @ s) {#z#}"
| Keep1: "k \<Longrightarrow> B1 \<inter> B2 = {} \<Longrightarrow> B1 \<noteq> {} \<Longrightarrow> B2 \<noteq> {} \<Longrightarrow> dfs k (Itm R P X (B1 \<union> B2) # s)
            (Itm R P X B1 # Itm R (P - B1) (X \<union> B1) B2 # s) {#}"
| Keep2: "k \<Longrightarrow> B1 \<inter> B2 = {} \<Longrightarrow> B1 \<noteq> {} \<Longrightarrow> B2 \<noteq> {} \<Longrightarrow> dfs k (Itm R P X (B1 \<union> B2) # s)
            (Itm R (P - B1) (X \<union> B1) B2 # Itm R P X B1 # s) {#}"

lemma repl_in_pool:
  assumes "repl z Z Out"
  shows "\<exists>A'. pstep\<^sup>*\<^sup>* (add_mset z M, A) (M + Z, A')"
proof -
  have "pstep (add_mset z M, A) (add_mset z M - {#z#} + Z, A + Out)"
    by (rule pstep.intros[OF _ assms]) simp
  then show ?thesis by auto
qed

text \<open>These steps are rules of the calculus, or only move an element.\<close>
theorem dfs_refines:
  assumes "dfs k s s' D"
  shows "\<exists>A'. pstep\<^sup>*\<^sup>* (mset s, A) (mset s' + D, A')"
proof -
  show ?thesis using assms
  proof (induction rule: dfs.induct)
    case (Close P R X s)
    show ?case using repl_in_pool[where M = "mset s", OF repl.Close[where R = R and X = X, OF Close]] by simp
  next
    case (Open P X u R s)
    then show ?case using repl_in_pool[where M = "mset s", OF repl.Open[of P u X R]] by (simp add: maxpiv_def)
  next
    case (Step v B R P X s)
    show ?case using repl_in_pool[where M = "mset s", OF repl.Step[where R = R and P = P and X = X, OF Step]] by (simp add: ac_simps)
  next
    case (Drop R P X s)
    show ?case using repl_in_pool[where M = "mset s", OF repl.Drop[of R P X]] by simp
  next
    case (Give1 B1 B2 t R P X s)
    show ?case using repl_in_pool[where M = "mset t + mset s", OF repl.Divide[where R = R and P = P and X = X, OF refl Give1]]
      by (simp add: ac_simps add_mset_commute)
  next
    case (Give2 B1 B2 t R P X s)
    show ?case using repl_in_pool[where M = "mset t + mset s", OF repl.Divide[where R = R and P = P and X = X, OF refl Give2]]
      by (simp add: ac_simps add_mset_commute)
  next
    case (Give t z s) show ?case by (rule exI[of _ A]) simp
  next
    case (Keep1 B1 B2 R P X s)
    show ?case using repl_in_pool[where M = "mset s", OF repl.Divide[where R = R and P = P and X = X, OF refl Keep1(2-4)]]
      by (simp add: ac_simps add_mset_commute)
  next
    case (Keep2 B1 B2 R P X s)
    show ?case using repl_in_pool[where M = "mset s", OF repl.Divide[where R = R and P = P and X = X, OF refl Keep2(2-4)]]
      by (simp add: ac_simps add_mset_commute)
  qed
qed

fun branches :: "'v elem \<Rightarrow> nat" where
  "branches (Cfg R P X) = 0"
| "branches (Itm R P X B) = card B"

definition untried :: "'v elem list \<Rightarrow> nat" where
  "untried s = sum_list (map branches s)"

text \<open>@{text "fits p s b"}: the list s was built with a budget of p candidates and leaves room for an
  element with b candidates on top.\<close>
fun fits :: "nat \<Rightarrow> 'v elem list \<Rightarrow> nat \<Rightarrow> bool" where
  "fits p [] b \<longleftrightarrow> b \<le> p"
| "fits p (Cfg R P X # s) b \<longleftrightarrow> finite P \<and> fits p s (card P + b)"
| "fits p (Itm R P X B # s) b \<longleftrightarrow> finite P \<and> B \<subseteq> P \<and>
     (\<exists>c\<ge>b. (\<forall>v\<in>B. card (P \<inter> N v) \<le> c) \<and> fits p s (card B + c))"

lemma fits_less: "fits p s b \<Longrightarrow> b' \<le> b \<Longrightarrow> fits p s b'"
proof (induction p s b arbitrary: b' rule: fits.induct)
  case (2 p R P X s b) then show ?case by (meson add_le_cancel_left fits.simps(2))
next
  case (3 p R P X B s b) then show ?case by (meson fits.simps(3) order_trans)
qed simp

lemma fits_untried: "fits p s b \<Longrightarrow> untried s + b \<le> p"
  by (induction p s b rule: fits.induct) (fastforce simp: untried_def)+

lemma fits_replace:
  "fits p (t @ s) b \<Longrightarrow> (\<And>b. fits p s b \<Longrightarrow> fits p s' b) \<Longrightarrow> fits p (t @ s') b"
  by (induction p t b rule: fits.induct) auto

lemma fits_suffix: "fits p (t @ s) b \<Longrightarrow> fits p s 0"
proof (induction p t b rule: fits.induct)
  case (1 p b) then show ?case using fits_less by simp
qed auto

lemma fits_single: "fits p (z # s) b \<Longrightarrow> fits p [z] b"
proof (cases z)
  case (Cfg R P X)
  assume "fits p (z # s) b"
  then show ?thesis using Cfg fits_untried[of p s "card P + b"] by simp
next
  case (Itm R P X B)
  assume "fits p (z # s) b"
  then obtain c where "finite P" "B \<subseteq> P" "b \<le> c" "\<forall>v\<in>B. card (P \<inter> N v) \<le> c" "fits p s (card B + c)"
    using Itm by auto
  then show ?thesis using Itm fits_untried[of p s "card B + c"] by auto
qed

lemma card_Int_le: "finite P \<Longrightarrow> P' \<subseteq> P \<Longrightarrow> card (P' \<inter> N v) \<le> card (P \<inter> N v)"
  by (rule card_mono) auto

lemma fits_first:
  assumes "fits p (Itm R P X (B1 \<union> B2) # s) b"
  shows "fits p (Itm R P X B1 # s) b"
proof -
  obtain c where c: "finite P" "B1 \<union> B2 \<subseteq> P" "b \<le> c" "\<forall>v\<in>B1 \<union> B2. card (P \<inter> N v) \<le> c"
    "fits p s (card (B1 \<union> B2) + c)" using assms by auto
  have "card B1 \<le> card (B1 \<union> B2)" using c(1,2) by (intro card_mono) (auto intro: finite_subset)
  then have "fits p s (card B1 + c)" using fits_less[OF c(5)] by simp
  then show ?thesis using c by auto
qed

lemma fits_second:
  assumes "fits p (Itm R P X (B1 \<union> B2) # s) b" and "B1 \<inter> B2 = {}"
  shows "fits p (Itm R (P - B1) (X \<union> B1) B2 # s) b"
proof -
  obtain c where c: "finite P" "B1 \<union> B2 \<subseteq> P" "b \<le> c" "\<forall>v\<in>B1 \<union> B2. card (P \<inter> N v) \<le> c"
    "fits p s (card (B1 \<union> B2) + c)" using assms(1) by auto
  have "card B2 \<le> card (B1 \<union> B2)" using c(1,2) by (intro card_mono) (auto intro: finite_subset)
  then have "fits p s (card B2 + c)" using fits_less[OF c(5)] by simp
  moreover have "\<forall>v\<in>B2. card ((P - B1) \<inter> N v) \<le> c"
    using c(4) card_Int_le[OF c(1), of "P - B1"] by (meson Diff_subset UnI2 order_trans)
  ultimately show ?thesis using c assms(2) by auto
qed

lemma dfs_fits:
  assumes "dfs k s s' D" and "fits p s 0"
  shows "fits p s' 0 \<and> (\<forall>z\<in>#D. fits p [z] 0)"
  using assms
proof (induction rule: dfs.induct)
  case (Close P R X s) then show ?case by simp
next
  case (Open P X u R s)
  have f: "finite P" and s: "fits p s (card P)" using Open.prems by auto
  have "card (P - N u) + card (P \<inter> N u) = card P" by (rule card_branching[OF f])
  moreover have "\<forall>v\<in>P - N u. card (P \<inter> N v) \<le> card (P \<inter> N u)" using Open.hyps(2) by (simp add: maxpiv_def)
  ultimately have "\<exists>c\<ge>0. (\<forall>v\<in>P - N u. card (P \<inter> N v) \<le> c) \<and> fits p s (card (P - N u) + c)"
    using s by (intro exI[of _ "card (P \<inter> N u)"]) simp
  then show ?case using f by auto
next
  case (Step v B R P X s)
  obtain c where c: "finite P" "B \<subseteq> P" "\<forall>w\<in>B. card (P \<inter> N w) \<le> c" "fits p s (card B + c)"
    using Step.prems by auto
  have "card (B - {v}) + c \<le> card B + c" by (simp add: card_Diff1_le)
  then have "fits p s (card (B - {v}) + c)" using fits_less[OF c(4)] by blast
  moreover have "\<forall>w\<in>B - {v}. card ((P - {v}) \<inter> N w) \<le> c"
    using c(3) card_Int_le[OF c(1), of "P - {v}"] by (meson Diff_iff Diff_subset order_trans)
  moreover have "card (P \<inter> N v) \<le> c" using c(3) Step.hyps by blast
  ultimately have "fits p (Itm R (P - {v}) (X \<union> {v}) (B - {v}) # s) (card (P \<inter> N v))"
    using c(1,2) by auto
  then show ?case using c(1) by simp
next
  case (Drop R P X s) then show ?case using fits_less by auto
next
  case (Give1 B1 B2 t R P X s)
  have "fits p (t @ Itm R P X B1 # s) 0" by (rule fits_replace[OF Give1.prems]) (rule fits_first)
  moreover have "fits p [Itm R (P - B1) (X \<union> B1) B2] 0"
    by (rule fits_single[OF fits_second[OF fits_suffix[OF Give1.prems] Give1.hyps(1)]])
  ultimately show ?case by simp
next
  case (Give2 B1 B2 t R P X s)
  have "fits p (t @ Itm R (P - B1) (X \<union> B1) B2 # s) 0"
    by (rule fits_replace[OF Give2.prems]) (rule fits_second[OF _ Give2.hyps(1)])
  moreover have "fits p [Itm R P X B1] 0"
    by (rule fits_single[OF fits_first[OF fits_suffix[OF Give2.prems]]])
  ultimately show ?case by simp
next
  case (Give t z s)
  have "fits p s b" if "fits p (z # s) b" for b
    using that by (cases z) (auto intro: fits_less)
  then have "fits p (t @ s) 0" using fits_replace[OF Give.prems] by blast
  moreover have "fits p [z] 0" by (rule fits_single[OF fits_suffix[OF Give.prems]])
  ultimately show ?case by simp
next
  case (Keep1 B1 B2 R P X s)
  obtain c where c: "finite P" "B1 \<union> B2 \<subseteq> P" "\<forall>v\<in>B1 \<union> B2. card (P \<inter> N v) \<le> c"
    "fits p s (card (B1 \<union> B2) + c)" using Keep1.prems by auto
  have e: "card (B1 \<union> B2) = card B1 + card B2"
    using c(1,2) Keep1.hyps(2) by (intro card_Un_disjoint) (auto intro: finite_subset)
  have "\<forall>v\<in>B2. card ((P - B1) \<inter> N v) \<le> card B1 + c"
    using c(3) card_Int_le[OF c(1), of "P - B1"] by (meson Diff_subset UnI2 order_trans trans_le_add2)
  moreover have "B2 \<subseteq> P - B1" using c(2) Keep1.hyps(2) by blast
  moreover have "fits p s (card B2 + (card B1 + c))" using c(4) e by (simp add: ac_simps)
  ultimately have "fits p (Itm R (P - B1) (X \<union> B1) B2 # s) (card B1 + c)" using c(1) by auto
  then show ?case using c by auto
next
  case (Keep2 B1 B2 R P X s)
  obtain c where c: "finite P" "B1 \<union> B2 \<subseteq> P" "\<forall>v\<in>B1 \<union> B2. card (P \<inter> N v) \<le> c"
    "fits p s (card (B1 \<union> B2) + c)" using Keep2.prems by auto
  have e: "card (B1 \<union> B2) = card B1 + card B2"
    using c(1,2) Keep2.hyps(2) by (intro card_Un_disjoint) (auto intro: finite_subset)
  have "\<forall>v\<in>B1. card (P \<inter> N v) \<le> card B2 + c" using c(3) by (meson UnI1 trans_le_add2)
  moreover have "fits p s (card B1 + (card B2 + c))" using c(4) e by (simp add: ac_simps)
  ultimately have "fits p (Itm R P X B1 # s) (card B2 + c)" using c(1,2) by auto
  moreover have "\<forall>v\<in>B2. card ((P - B1) \<inter> N v) \<le> c"
    using c(3) card_Int_le[OF c(1), of "P - B1"] by (meson Diff_subset UnI2 order_trans)
  moreover have "B2 \<subseteq> P - B1" using c(2) Keep2.hyps(2) by blast
  ultimately show ?case using c(1) by auto
qed

definition dfs1 :: "bool \<Rightarrow> 'v elem list \<Rightarrow> 'v elem list \<Rightarrow> bool" where
  "dfs1 k s s' \<longleftrightarrow> (\<exists>D. dfs k s s' D)"

text \<open>Theorem 14(a), first part: at most p0 untried branching vertices, for every division.\<close>
theorem untried_bound:
  assumes "(dfs1 k)\<^sup>*\<^sup>* [Cfg R P X] s" and "wfc R P X"
  shows "untried s \<le> card P"
proof -
  have "fits (card P) s 0" using assms(1)
  proof (induction rule: rtranclp_induct)
    case base show ?case using wfc_finite[OF assms(2)] by simp
  next
    case (step s' s'') then show ?case using dfs_fits by (auto simp: dfs1_def)
  qed
  then show ?thesis using fits_untried by fastforce
qed

section \<open>B4: the number of items\<close>

definition omega :: nat where
  "omega = Max (card ` {K. clique K})"

lemma clique_le_omega: "clique K \<Longrightarrow> card K \<le> omega"
proof -
  have "{K. clique K} \<subseteq> Pow V" by (auto simp: clique_def)
  then have "finite {K. clique K}" using finV by (meson finite_Pow_iff finite_subset)
  then show "clique K \<Longrightarrow> card K \<le> omega" unfolding omega_def by (intro Max_ge) auto
qed

fun nonempty_item :: "'v elem \<Rightarrow> bool" where
  "nonempty_item (Cfg R P X) = False"
| "nonempty_item (Itm R P X B) = (B \<noteq> {})"

fun rank :: "'v elem \<Rightarrow> nat" where
  "rank (Cfg R P X) = card R"
| "rank (Itm R P X B) = card R"

definition items :: "'v elem list \<Rightarrow> nat" where
  "items s = length (filter nonempty_item s)"

text \<open>Without Keep, each element of the list has a larger clique than all older ones.\<close>
definition stacked :: "'v elem list \<Rightarrow> bool" where
  "stacked s \<longleftrightarrow> (\<forall>z\<in>set s. wfe z) \<and> sorted_wrt (\<lambda>a b. rank b < rank a) s"

lemma dfs_stacked:
  assumes "dfs False s s' D" and "stacked s"
  shows "stacked s' \<and> (\<forall>z\<in>#D. wfe z)"
  using assms
proof (induction rule: dfs.induct)
  case (Step v B R P X s)
  have w: "wfc R P X" and B: "B \<subseteq> P" using Step.prems by (auto simp: stacked_def)
  have vP: "v \<in> P" using Step.hyps B by blast
  have fR: "finite R" using wfc_parts(1)[OF w] finV by (auto simp: clique_def intro: finite_subset)
  have "v \<notin> R" using wfc_not_in_R[OF w] vP by blast
  then have r: "card (insert v R) = Suc (card R)" using fR by simp
  have "wfc (insert v R) (P \<inter> N v) (X \<inter> N v)" by (rule branch_exact(1)[OF w vP])
  moreover have "wfc R (P - {v}) (X \<union> {v})" by (rule wfc_move[OF w]) (use vP in blast)
  moreover have "B - {v} \<subseteq> P - {v}" using B by blast
  ultimately show ?case using Step.prems r by (auto simp: stacked_def simp del: Un_insert_right)
next
  case (Give1 B1 B2 t R P X s)
  have "wfc R P X" "B1 \<union> B2 \<subseteq> P" using Give1.prems by (auto simp: stacked_def)
  from divide_exact(1,2)[OF this Give1.hyps(1)] show ?case
    using Give1.prems by (auto simp: stacked_def sorted_wrt_append)
next
  case (Give2 B1 B2 t R P X s)
  have "wfc R P X" "B1 \<union> B2 \<subseteq> P" using Give2.prems by (auto simp: stacked_def)
  from divide_exact(1,2)[OF this Give2.hyps(1)] show ?case
    using Give2.prems by (auto simp: stacked_def sorted_wrt_append)
qed (auto simp: stacked_def sorted_wrt_append)

lemma nonempty_rank:
  assumes "wfe z" and "nonempty_item z"
  shows "rank z < omega"
proof (cases z)
  case (Itm R P X B)
  have w: "wfc R P X" and B: "B \<subseteq> P" and "B \<noteq> {}" using assms Itm by auto
  then obtain v where v: "v \<in> P" by blast
  have "clique (insert v R)" using wfc_parts(1)[OF branch_exact(1)[OF w v]] .
  then have "card (insert v R) \<le> omega" by (rule clique_le_omega)
  moreover have "finite R" using wfc_parts(1)[OF w] finV by (auto simp: clique_def intro: finite_subset)
  moreover have "v \<notin> R" using wfc_not_in_R[OF w] v by blast
  ultimately show ?thesis using Itm by simp
qed (use assms in simp)

lemma sorted_wrt_gt_distinct: "sorted_wrt (\<lambda>a b. b < a) (l :: nat list) \<Longrightarrow> distinct l"
  by (induction l) auto

lemma stacked_items:
  assumes "stacked s"
  shows "items s \<le> omega"
proof -
  let ?l = "map rank (filter nonempty_item s)"
  have "sorted_wrt (\<lambda>a b. rank b < rank a) (filter nonempty_item s)"
    using assms by (intro sorted_wrt_filter) (simp add: stacked_def)
  then have "sorted_wrt (\<lambda>a b. b < a) ?l" by (simp add: sorted_wrt_map)
  then have d: "distinct ?l" by (rule sorted_wrt_gt_distinct)
  have "set ?l \<subseteq> {..<omega}" using assms nonempty_rank by (auto simp: stacked_def)
  then have "card (set ?l) \<le> omega" using card_mono[of "{..<omega}"] by fastforce
  then show ?thesis using distinct_card[OF d] by (simp add: items_def)
qed

text \<open>Theorem 14(a), second part: at most omega nonempty items, if no division keeps both fragments.\<close>
theorem item_bound:
  assumes "(dfs1 False)\<^sup>*\<^sup>* [z] s" and "wfe z"
  shows "items s \<le> omega"
proof -
  have "stacked s" using assms(1)
  proof (induction rule: rtranclp_induct)
    case base show ?case using assms(2) by (simp add: stacked_def)
  next
    case (step s' s'') then show ?case using dfs_stacked by (auto simp: dfs1_def)
  qed
  then show ?thesis by (rule stacked_items)
qed

section \<open>B5: several workers\<close>

text \<open>Workers 0, ..., q-1 with one list each, and a shared queue that holds the roots not yet started and
  the elements given away.  A worker with an empty list takes an element from the queue.\<close>
inductive wstep :: "nat \<Rightarrow> bool \<Rightarrow> (nat \<Rightarrow> 'v elem list) \<times> 'v elem multiset \<Rightarrow>
    (nat \<Rightarrow> 'v elem list) \<times> 'v elem multiset \<Rightarrow> bool" for q k where
  Work: "i < q \<Longrightarrow> dfs k (S i) s' D \<Longrightarrow> wstep q k (S, Q) (S(i := s'), Q + D)"
| Take: "i < q \<Longrightarrow> S i = [] \<Longrightarrow> z \<in># Q \<Longrightarrow> wstep q k (S, Q) (S(i := [z]), Q - {#z#})"

lemma wstep_fits:
  assumes "wstep q k x y" and "(\<forall>i. fits d (fst x i) 0) \<and> (\<forall>z\<in>#snd x. fits d [z] 0)"
  shows "(\<forall>i. fits d (fst y i) 0) \<and> (\<forall>z\<in>#snd y. fits d [z] 0)"
  using assms
proof (induction rule: wstep.induct)
  case (Work i S s' D Q)
  then show ?case using dfs_fits[OF Work.hyps(2), of d] by auto
next
  case (Take i S z Q)
  then show ?case by (auto simp del: fits.simps dest: in_diffD)
qed

lemma wstep_stacked:
  assumes "wstep q False x y" and "(\<forall>i. stacked (fst x i)) \<and> (\<forall>z\<in>#snd x. wfe z)"
  shows "(\<forall>i. stacked (fst y i)) \<and> (\<forall>z\<in>#snd y. wfe z)"
  using assms
proof (induction rule: wstep.induct)
  case (Work i S s' D Q)
  then show ?case using dfs_stacked[OF Work.hyps(2)] by auto
next
  case (Take i S z Q)
  then show ?case by (auto simp: stacked_def dest: in_diffD)
qed

definition all_idle :: "nat \<Rightarrow> 'v elem list" where
  "all_idle = (\<lambda>i. [])"

text \<open>If every root has at most d candidates (d is the degeneracy if the vertex order is a degeneracy
  order), q workers hold at most q * d untried branching vertices.  The queue is not counted.\<close>
theorem workers_untried:
  assumes run: "(wstep q k)\<^sup>*\<^sup>* (all_idle, root_pool) (S, Q)"
    and d: "\<forall>v\<in>V. card (N v \<inter> {w. v < w}) \<le> d"
  shows "(\<Sum>i<q. untried (S i)) \<le> q * d"
proof -
  have f: "finite (N v \<inter> A)" for v A using N_V finV by (meson finite_Int finite_subset)
  have 0: "(\<forall>i. fits d (all_idle i) 0) \<and> (\<forall>z\<in>#root_pool. fits d [z] 0)"
    using d f finV by (auto simp: all_idle_def root_pool_def)
  have "(\<forall>i. fits d (fst (S, Q) i) 0) \<and> (\<forall>z\<in>#snd (S, Q). fits d [z] 0)"
    using run by (induction rule: rtranclp_induct) (use 0 wstep_fits in \<open>auto simp del: fits.simps\<close>)
  then have "untried (S i) \<le> d" for i using fits_untried[of d "S i" 0] by simp
  then show ?thesis using sum_bounded_above[of "{..<q}" "\<lambda>i. untried (S i)" d] by simp
qed

theorem workers_items:
  assumes run: "(wstep q False)\<^sup>*\<^sup>* (all_idle, root_pool) (S, Q)"
  shows "(\<Sum>i<q. items (S i)) \<le> q * omega"
proof -
  have 0: "(\<forall>i. stacked (all_idle i)) \<and> (\<forall>z\<in>#root_pool. wfe z)"
    using wf_root_pool by (simp add: all_idle_def stacked_def wfp_pool_def)
  have "(\<forall>i. stacked (fst (S, Q) i)) \<and> (\<forall>z\<in>#snd (S, Q). wfe z)"
    using run by (induction rule: rtranclp_induct) (use 0 wstep_stacked in auto)
  then have "items (S i) \<le> omega" for i using stacked_items by simp
  then show ?thesis using sum_bounded_above[of "{..<q}" "\<lambda>i. items (S i)" omega] by simp
qed

section \<open>B6: all children at once\<close>

text \<open>The newest configuration is replaced by its children, in any order of the branches bs; b-th child as
  in the calculus.\<close>
inductive lifo :: "'v pconf list \<Rightarrow> 'v pconf list \<Rightarrow> bool" where
  Close: "P = {} \<Longrightarrow> lifo ((R, P, X) # s) s"
| Split: "P \<noteq> {} \<Longrightarrow> finite P \<Longrightarrow> maxpiv P X u \<Longrightarrow> distinct bs \<Longrightarrow> set bs = P - N u \<Longrightarrow>
    \<forall>b\<in>P - N u. E b \<subseteq> P - N u \<Longrightarrow>
    lifo ((R, P, X) # s) (map (\<lambda>b. (insert b R, (P - E b) \<inter> N b, (X \<union> E b) \<inter> N b)) bs @ s)"

lemma lifo_inv:
  assumes "lifo s s'" and "1 \<le> p" and "length s \<le> p"
    and "\<forall>i<length s. card (fst (snd (s ! i))) + (length s - Suc i) \<le> p"
  shows "length s' \<le> p \<and> (\<forall>i<length s'. card (fst (snd (s' ! i))) + (length s' - Suc i) \<le> p)"
  using assms
proof (induction rule: lifo.induct)
  case (Close P R X s)
  then show ?case by fastforce
next
  case (Split P X u bs E R s)
  let ?ks = "map (\<lambda>b. (insert b R, (P - E b) \<inter> N b, (X \<union> E b) \<inter> N b)) bs"
  have len: "length bs = card (P - N u)" using distinct_card[OF Split.hyps(4)] Split.hyps(5) by simp
  have top: "card P + length s \<le> p" using Split.prems(3)[rule_format, of 0] by simp
  have k: "card (P - N u) + card (P \<inter> N u) = card P" by (rule card_branching[OF Split.hyps(2)])
  have L: "length (?ks @ s) \<le> p" using len top k by simp
  have "card (fst (snd ((?ks @ s) ! i))) + (length (?ks @ s) - Suc i) \<le> p" if i: "i < length (?ks @ s)" for i
  proof (cases "i < length bs")
    case True
    let ?b = "bs ! i"
    have b: "?b \<in> P - N u" using True Split.hyps(5) nth_mem by blast
    have "card ((P - E ?b) \<inter> N ?b) \<le> card (P \<inter> N ?b)" by (rule card_Int_le[OF Split.hyps(2)]) blast
    also have "\<dots> \<le> card (P \<inter> N u)" using Split.hyps(3) b by (simp add: maxpiv_def)
    finally have "card ((P - E ?b) \<inter> N ?b) + length bs + length s \<le> p" using len top k by simp
    then show ?thesis using True by (simp add: nth_append)
  next
    case False
    then have "card (fst (snd (((R, P, X) # s) ! Suc (i - length bs))))
        + (length ((R, P, X) # s) - Suc (Suc (i - length bs))) \<le> p"
      using i by (intro Split.prems(3)[rule_format]) simp
    then show ?thesis using False i by (simp add: nth_append)
  qed
  then show ?case using L by blast
qed

text \<open>Theorem 14(b).\<close>
theorem lifo_bound:
  assumes "lifo\<^sup>*\<^sup>* [(R, P, X)] s" and "1 \<le> card P"
  shows "length s \<le> card P"
proof -
  have "length s \<le> card P \<and>
      (\<forall>i<length s. card (fst (snd (s ! i))) + (length s - Suc i) \<le> card P)" using assms(1)
  proof (induction rule: rtranclp_induct)
    case base show ?case using assms(2) by simp
  next
    case (step s' s'') then show ?case using lifo_inv[OF step(2) assms(2)] by blast
  qed
  then show ?thesis by blast
qed

end

section \<open>The graph K33: both fragments kept\<close>

text \<open>Jim Woodcock's example.  Vertices 0, 1, 2 on one side and 3, 4, 5 on the other.\<close>
definition k33 :: "nat \<Rightarrow> nat \<Rightarrow> bool" where
  "k33 u w \<longleftrightarrow> u < 6 \<and> w < 6 \<and> (u < 3) \<noteq> (w < 3)"

interpretation K33: pir_graph "{0..<6}" k33
  by unfold_locales (auto simp: k33_def)

lemma K33_omega: "K33.omega = 2"
proof -
  have le: "card K \<le> 2" if K: "K33.clique K" for K
  proof -
    have e: "a = b" if "a \<in> K" "b \<in> K" "(a < 3) = (b < 3)" for a b
      using K that by (meson K33.clique_def k33_def)
    have "card (K \<inter> {0..<3}) \<le> Suc 0" "card (K \<inter> {3..<6}) \<le> Suc 0"
      using e by (subst card_le_Suc0_iff_eq; fastforce)+
    moreover have "K = (K \<inter> {0..<3}) \<union> (K \<inter> {3..<6})" using K by (auto simp: K33.clique_def)
    ultimately show ?thesis using card_Un_le[of "K \<inter> {0..<3}" "K \<inter> {3..<6}"] by simp
  qed
  have c: "K33.clique {0, 3}" by (simp add: K33.clique_def k33_def)
  have "card {0, 3::nat} = 2" by simp
  then have "2 \<le> K33.omega" using K33.clique_le_omega[OF c] by simp
  moreover have "K33.omega \<le> 2"
    unfolding K33.omega_def
  proof (rule Max.boundedI)
    have "{K. K33.clique K} \<subseteq> Pow {0..<6}" by (auto simp: K33.clique_def)
    then show "finite (card ` {K. K33.clique K})" by (meson finite_Pow_iff finite_atLeastLessThan finite_imageI finite_subset)
    show "card ` {K. K33.clique K} \<noteq> {}" using c by blast
  qed (use le in auto)
  ultimately show ?thesis by simp
qed

text \<open>The root of vertex 0 has the candidates 3, 4, 5.  Opening it and dividing twice, newest first, while
  keeping both fragments gives three nonempty items, more than omega = 2.\<close>
theorem item_bound_needs_giving:
  "\<exists>s. K33.wfc {0} {3, 4, 5} {} \<and> (K33.dfs1 True)\<^sup>*\<^sup>* [Cfg {0} {3, 4, 5} {}] s \<and>
       K33.items s = 3 \<and> K33.omega = 2"
proof -
  have N0: "K33.N 0 = {3, 4, 5}" and N3: "K33.N 3 = {0, 1, 2}" and N4: "K33.N 4 = {0, 1, 2}"
    and N5: "K33.N 5 = {0, 1, 2}"
    by (auto simp: K33.N_def k33_def)
  have "K33.N 0 \<inter> {w. 0 < w} = {3, 4, 5}" "K33.N 0 \<inter> {w. w < 0} = {}" using N0 by auto
  then have w: "K33.wfc {0} {3, 4, 5} {}" using K33.wfc_croot[of 0] by simp
  let ?z = "Itm {0} {3, 4, 5} {} {3, 4, 5::nat}"
  let ?a = "Itm {0} {3, 4, 5} {} {3::nat}"
  let ?b = "Itm {0} ({3, 4, 5} - {3}) ({} \<union> {3}) {4, 5::nat}"
  let ?c = "Itm {0} ({3, 4, 5} - {3}) ({} \<union> {3}) {4::nat}"
  let ?d = "Itm {0} ({3, 4, 5} - {3} - {4}) ({} \<union> {3} \<union> {4}) {5::nat}"
  have "K33.maxpiv {3, 4, 5} {} 3" by (simp add: K33.maxpiv_def N3 N4 N5)
  then have "K33.dfs True [Cfg {0} {3, 4, 5} {}] [Itm {0} {3, 4, 5} {} ({3, 4, 5} - K33.N 3)] {#}"
    by (intro K33.dfs.Open) simp_all
  moreover have "{3, 4, 5} - K33.N 3 = {3, 4, 5}" by (simp add: N3)
  ultimately have 1: "K33.dfs1 True [Cfg {0} {3, 4, 5} {}] [?z]" by (auto simp: K33.dfs1_def)
  have "K33.dfs True [Itm {0} {3, 4, 5} {} ({3} \<union> {4, 5})] [?b, ?a] {#}"
    by (rule K33.dfs.Keep2) simp_all
  moreover have "{3} \<union> {4, 5} = {3, 4, 5::nat}" by blast
  ultimately have 2: "K33.dfs1 True [?z] [?b, ?a]" unfolding K33.dfs1_def by metis
  have "K33.dfs True [Itm {0} ({3, 4, 5} - {3}) ({} \<union> {3}) ({4} \<union> {5}), ?a] [?d, ?c, ?a] {#}"
    by (rule K33.dfs.Keep2) simp_all
  moreover have "{4} \<union> {5} = {4, 5::nat}" by blast
  ultimately have 3: "K33.dfs1 True [?b, ?a] [?d, ?c, ?a]" unfolding K33.dfs1_def by metis
  have "(K33.dfs1 True)\<^sup>*\<^sup>* [Cfg {0} {3, 4, 5} {}] [?d, ?c, ?a]"
    using 1 2 3 by (meson rtranclp.rtrancl_into_rtrancl rtranclp.rtrancl_refl)
  moreover have "K33.items [?d, ?c, ?a] = 3" by (simp add: K33.items_def)
  ultimately show ?thesis using w K33_omega by blast
qed

end
