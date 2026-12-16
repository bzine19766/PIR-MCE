(* Inst_PIR_Full: Pivoted Iterative Refinement (paper Def. def:pir) as a complete instance of the generic
   theory.
     M1  configurations (R, P, X), the invariant, the deterministic Tomita pivot, the ordered children with
         immediate sibling updates, invariant preservation, termination by |P|
     M2  the pivot set hits every relevant maximal clique (Lemma lem:pivothits)
     M3  least-element ownership and the exact partition of the semantics (Prop. prop:pirexact)
     M4  PIR as an interpretation of cts_exact; the valuation counts maximal cliques
     M5  canonical roots: every maximal clique is owned by the root of its least vertex (Lemma lem:owner)
     M6  the work-pool interpreter (split = all children at once) returns the same value, for any
         interleaving, from one root or from the forest of canonical roots. *)
theory PIR
  imports PIR_Framework
begin

type_synonym 'a pconf = "'a set \<times> 'a set \<times> 'a set"   \<comment> \<open>(R, P, X)\<close>

locale pir_graph =
  fixes V :: "'v::linorder set" and adj :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
  assumes finV: "finite V"
    and adj_sym: "adj u w \<Longrightarrow> adj w u"
    and adj_irrefl: "\<not> adj u u"
    and adj_V: "adj u w \<Longrightarrow> u \<in> V"
begin

section \<open>Graph notions\<close>

definition N :: "'v \<Rightarrow> 'v set" where
  "N u = {w. adj u w}"

lemma N_iff: "w \<in> N u \<longleftrightarrow> adj u w"
  by (simp add: N_def)

lemma N_V: "N u \<subseteq> V"
  using adj_V adj_sym by (auto simp: N_def)

lemma not_in_N: "u \<notin> N u"
  by (simp add: N_def adj_irrefl)

definition clique :: "'v set \<Rightarrow> bool" where
  "clique K \<longleftrightarrow> K \<subseteq> V \<and> (\<forall>a\<in>K. \<forall>b\<in>K. a \<noteq> b \<longrightarrow> adj a b)"

definition maxclq :: "'v set \<Rightarrow> bool" where
  "maxclq K \<longleftrightarrow> clique K \<and> (\<forall>w\<in>V - K. \<not> clique (insert w K))"

lemma clique_insert:
  assumes K: "clique K" and w: "w \<in> V" and a: "\<forall>k\<in>K. adj w k"
  shows "clique (insert w K)"
  using K w a adj_sym unfolding clique_def by blast

lemma maxclq_finite: "maxclq K \<Longrightarrow> finite K"
  unfolding maxclq_def clique_def using finV finite_subset by blast

section \<open>M1: configurations, invariant, pivot, children, termination\<close>

text \<open>R is a clique; P and X are disjoint sets of common neighbours of R; and every common neighbour of
  R outside R is in P or X (completeness, needed for reporting terminals).\<close>
definition wfc :: "'v set \<Rightarrow> 'v set \<Rightarrow> 'v set \<Rightarrow> bool" where
  "wfc R P X \<longleftrightarrow> clique R \<and> P \<subseteq> V \<and> X \<subseteq> V \<and> P \<inter> X = {} \<and>
     (\<forall>w\<in>P \<union> X. \<forall>r\<in>R. adj w r) \<and>
     (\<forall>w\<in>V - R. (\<forall>r\<in>R. adj w r) \<longrightarrow> w \<in> P \<union> X)"

text \<open>The Tomita pivot: a vertex of P \<union> X with the most neighbours in P; ties go to the least vertex.\<close>
definition piv :: "'v set \<Rightarrow> 'v set \<Rightarrow> 'v" where
  "piv P X = Min {u \<in> P \<union> X. \<forall>z\<in>P \<union> X. card (P \<inter> N z) \<le> card (P \<inter> N u)}"

lemma piv_props:
  assumes fin: "finite (P \<union> X)" and ne: "P \<union> X \<noteq> {}"
  shows "piv P X \<in> P \<union> X" and "\<forall>z\<in>P \<union> X. card (P \<inter> N z) \<le> card (P \<inter> N (piv P X))"
proof -
  let ?f = "\<lambda>z. card (P \<inter> N z)"
  let ?M = "{u \<in> P \<union> X. \<forall>z\<in>P \<union> X. ?f z \<le> ?f u}"
  have fi: "finite (?f ` (P \<union> X))" using fin by simp
  have ni: "?f ` (P \<union> X) \<noteq> {}" using ne by simp
  have "Max (?f ` (P \<union> X)) \<in> ?f ` (P \<union> X)" by (rule Max_in[OF fi ni])
  then obtain z where zm: "Max (?f ` (P \<union> X)) = ?f z" and z: "z \<in> P \<union> X" by (rule imageE)
  have "\<forall>z'\<in>P \<union> X. ?f z' \<le> ?f z"
  proof
    fix z' assume z': "z' \<in> P \<union> X"
    have "?f z' \<le> Max (?f ` (P \<union> X))" by (rule Max_ge[OF fi], rule imageI[OF z'])
    then show "?f z' \<le> ?f z" using zm by simp
  qed
  then have "z \<in> ?M" using z by blast
  then have neM: "?M \<noteq> {}" by blast
  have fM: "finite ?M" by (rule finite_subset[OF _ fin]) blast
  have "piv P X \<in> ?M" unfolding piv_def by (rule Min_in[OF fM neM])
  then show "piv P X \<in> P \<union> X" and "\<forall>z\<in>P \<union> X. ?f z \<le> ?f (piv P X)" by blast+
qed

text \<open>The branching set P \<setminus> N(u), ordered by the vertex order, and the vertices before v in it.\<close>
definition brs :: "'v set \<Rightarrow> 'v set \<Rightarrow> 'v set" where
  "brs P X = P - N (piv P X)"

definition before :: "'v set \<Rightarrow> 'v set \<Rightarrow> 'v \<Rightarrow> 'v set" where
  "before P X v = {w \<in> brs P X. w < v}"

text \<open>Child v: v is added, the earlier branching vertices are moved from P to X (sibling updates applied
  at once), and both are restricted to the neighbours of v.\<close>
definition chP :: "'v set \<Rightarrow> 'v set \<Rightarrow> 'v \<Rightarrow> 'v set" where
  "chP P X v = (P - before P X v) \<inter> N v"

definition chX :: "'v set \<Rightarrow> 'v set \<Rightarrow> 'v \<Rightarrow> 'v set" where
  "chX P X v = (X \<union> before P X v) \<inter> N v"

definition child :: "'v set \<Rightarrow> 'v set \<Rightarrow> 'v set \<Rightarrow> 'v \<Rightarrow> 'v pconf" where
  "child R P X v = (insert v R, chP P X v, chX P X v)"

lemma brs_sub: "brs P X \<subseteq> P"
  by (auto simp: brs_def)

lemma wfc_parts:
  assumes "wfc R P X"
  shows "clique R" "P \<subseteq> V" "X \<subseteq> V" "P \<inter> X = {}" "\<forall>w\<in>P \<union> X. \<forall>r\<in>R. adj w r"
    "\<forall>w\<in>V - R. (\<forall>r\<in>R. adj w r) \<longrightarrow> w \<in> P \<union> X"
  using assms unfolding wfc_def by blast+

lemma wfc_not_in_R:
  assumes "wfc R P X" "w \<in> P \<union> X"
  shows "w \<notin> R"
proof
  assume "w \<in> R"
  then have "adj w w" using wfc_parts(5)[OF assms(1)] assms(2) by blast
  then show False using adj_irrefl by blast
qed

lemma pivot_facts:
  assumes w: "wfc R P X" and ne: "P \<noteq> {}"
  shows "piv P X \<in> P \<union> X" "piv P X \<in> V" "\<forall>r\<in>R. adj (piv P X) r"
proof -
  have fin: "finite (P \<union> X)"
    using wfc_parts(2,3)[OF w] finV by (meson finite_Un finite_subset)
  show u: "piv P X \<in> P \<union> X" using piv_props(1)[OF fin] ne by blast
  show "piv P X \<in> V" using u wfc_parts(2,3)[OF w] by blast
  show "\<forall>r\<in>R. adj (piv P X) r" using u wfc_parts(5)[OF w] by blast
qed

theorem wfc_root: "wfc {} V {}"
  unfolding wfc_def clique_def by simp

theorem wfc_child:
  assumes w: "wfc R P X" and v: "v \<in> brs P X"
  shows "wfc (insert v R) (chP P X v) (chX P X v)"
proof -
  let ?E = "before P X v"
  let ?P' = "(P - ?E) \<inter> N v" and ?X' = "(X \<union> ?E) \<inter> N v"
  note W = wfc_parts[OF w]
  have vP: "v \<in> P" using v brs_sub by blast
  have vV: "v \<in> V" using vP W(2) by blast
  have vR: "\<forall>r\<in>R. adj v r" using vP W(5) by blast
  have EP: "?E \<subseteq> P" using brs_sub by (auto simp: before_def)
  have c: "clique (insert v R)" by (rule clique_insert[OF W(1) vV vR])
  have p: "?P' \<subseteq> V" using N_V by blast
  have x: "?X' \<subseteq> V" using N_V by blast
  have d: "?P' \<inter> ?X' = {}" using W(4) by blast
  have a: "\<forall>w\<in>?P' \<union> ?X'. \<forall>r\<in>insert v R. adj w r"
  proof (intro ballI)
    fix w r assume wP: "w \<in> ?P' \<union> ?X'" and r: "r \<in> insert v R"
    have wPX: "w \<in> P \<union> X" using wP EP by blast
    have wv: "adj v w" using wP by (auto simp: N_iff)
    show "adj w r"
    proof (cases "r = v")
      case True then show ?thesis using wv adj_sym by blast
    next
      case False then have "r \<in> R" using r by simp
      then show ?thesis using wPX W(5) by blast
    qed
  qed
  have m: "\<forall>w\<in>V - insert v R. (\<forall>r\<in>insert v R. adj w r) \<longrightarrow> w \<in> ?P' \<union> ?X'"
  proof (intro ballI impI)
    fix w assume wV: "w \<in> V - insert v R" and wa: "\<forall>r\<in>insert v R. adj w r"
    have "w \<in> P \<union> X" using wV wa W(6) by blast
    moreover have "w \<in> N v" using wa adj_sym by (auto simp: N_iff)
    ultimately show "w \<in> ?P' \<union> ?X'" by blast
  qed
  have "wfc (insert v R) ?P' ?X'" unfolding wfc_def using c p x d a m by blast
  then show ?thesis by (simp add: chP_def chX_def)
qed

theorem child_measure:
  assumes w: "wfc R P X" and v: "v \<in> brs P X"
  shows "card (chP P X v) < card P"
proof -
  have vP: "v \<in> P" using v brs_sub by blast
  have fP: "finite P" using wfc_parts(2)[OF w] finV by (rule finite_subset)
  have "chP P X v \<subset> P" unfolding chP_def by (rule psubsetI) (use vP not_in_N in auto)
  then show ?thesis by (rule psubset_card_mono[OF fP])
qed

section \<open>M2: the pivot set hits every relevant maximal clique\<close>

definition semc :: "'v set \<Rightarrow> 'v set \<Rightarrow> 'v set \<Rightarrow> 'v set set" where
  "semc R P X = {K. maxclq K \<and> R \<subseteq> K \<and> K \<subseteq> R \<union> P \<and> K \<inter> X = {}}"

definition obsc :: "'v set \<Rightarrow> 'v set \<Rightarrow> 'v set \<Rightarrow> 'v set set" where
  "obsc R P X = (if P = {} \<and> X = {} then {R} else {})"

theorem pivot_hits:
  assumes w: "wfc R P X" and u: "u \<in> V" and uR: "\<forall>r\<in>R. adj u r" and K: "K \<in> semc R P X"
  shows "\<exists>b\<in>K. b \<in> P - N u"
proof (rule ccontr)
  assume no: "\<not> (\<exists>b\<in>K. b \<in> P - N u)"
  have Km: "maxclq K" and RK: "R \<subseteq> K" and KRP: "K \<subseteq> R \<union> P" using K by (auto simp: semc_def)
  have Kc: "clique K" using Km by (simp add: maxclq_def)
  have uK: "\<forall>k\<in>K - R. adj u k" using no KRP by (auto simp: N_iff)
  have uall: "\<forall>k\<in>K. adj u k"
  proof
    fix k assume "k \<in> K"
    then show "adj u k"
    proof (cases "k \<in> R")
      case True then show ?thesis using uR by blast
    next
      case False then show ?thesis using uK \<open>k \<in> K\<close> by blast
    qed
  qed
  have unK: "u \<notin> K" using uall adj_irrefl by blast
  have "clique (insert u K)" by (rule clique_insert[OF Kc u uall])
  moreover have "u \<in> V - K" using u unK by blast
  ultimately show False using Km by (auto simp: maxclq_def)
qed

section \<open>M3: least-element ownership and the exact partition\<close>

text \<open>A relevant maximal clique is owned by the child of its least branching vertex.\<close>
lemma owner:
  assumes w: "wfc R P X" and ne: "P \<noteq> {}" and K: "K \<in> semc R P X"
  defines "v \<equiv> Min (K \<inter> brs P X)"
  shows "v \<in> brs P X" and "K \<in> semc (insert v R) (chP P X v) (chX P X v)"
proof -
  note W = wfc_parts[OF w]
  have Km: "maxclq K" and RK: "R \<subseteq> K" and KRP: "K \<subseteq> R \<union> P" and KX: "K \<inter> X = {}"
    using K by (auto simp: semc_def)
  have Kc: "clique K" using Km by (simp add: maxclq_def)
  have hit: "\<exists>b\<in>K. b \<in> P - N (piv P X)"
    using pivot_hits[OF w pivot_facts(2,3)[OF w ne] K] .
  have neKB: "K \<inter> brs P X \<noteq> {}" using hit by (auto simp: brs_def)
  have fK: "finite (K \<inter> brs P X)" using maxclq_finite[OF Km] by simp
  have vKB: "v \<in> K \<inter> brs P X" unfolding v_def by (rule Min_in[OF fK neKB])
  then show vB: "v \<in> brs P X" by blast
  have vK: "v \<in> K" using vKB by blast
  have least: "\<forall>w\<in>K \<inter> brs P X. v \<le> w" unfolding v_def using Min_le[OF fK] by blast
  have noE: "K \<inter> before P X v = {}"
  proof (rule equals0I)
    fix x assume x: "x \<in> K \<inter> before P X v"
    then have xKB: "x \<in> K \<inter> brs P X" and xv: "x < v" by (auto simp: before_def)
    have "v \<le> x" using least xKB by blast
    then show False using xv leD by blast
  qed
  have nb: "\<forall>k\<in>K. k \<noteq> v \<longrightarrow> k \<in> N v"
    using Kc vK by (auto simp: clique_def N_iff)
  have s1: "insert v R \<subseteq> K" using RK vK by blast
  have s2: "K \<subseteq> insert v R \<union> (P - before P X v) \<inter> N v"
  proof
    fix k assume k: "k \<in> K"
    show "k \<in> insert v R \<union> (P - before P X v) \<inter> N v"
    proof (cases "k = v \<or> k \<in> R")
      case True then show ?thesis by blast
    next
      case False
      then have "k \<in> P" "k \<noteq> v" using k KRP by blast+
      moreover have "k \<notin> before P X v" using noE k by blast
      moreover have "k \<in> N v" using nb k \<open>k \<noteq> v\<close> by blast
      ultimately show ?thesis by blast
    qed
  qed
  have s3: "K \<inter> ((X \<union> before P X v) \<inter> N v) = {}" using KX noE by blast
  show "K \<in> semc (insert v R) (chP P X v) (chX P X v)"
    unfolding semc_def chP_def chX_def using Km s1 s2 s3 by blast
qed

lemma child_sem_sub:
  assumes w: "wfc R P X" and v: "v \<in> brs P X"
    and K: "K \<in> semc (insert v R) (chP P X v) (chX P X v)"
  shows "K \<in> semc R P X"
proof -
  note W = wfc_parts[OF w]
  have Ks: "K \<in> semc (insert v R) ((P - before P X v) \<inter> N v) ((X \<union> before P X v) \<inter> N v)"
    using K by (simp add: chP_def chX_def)
  have Km: "maxclq K" and s1: "insert v R \<subseteq> K"
    and s2: "K \<subseteq> insert v R \<union> (P - before P X v) \<inter> N v"
    and s3: "K \<inter> ((X \<union> before P X v) \<inter> N v) = {}"
    using Ks by (auto simp: semc_def)
  have vP: "v \<in> P" using v brs_sub by blast
  have vK: "v \<in> K" using s1 by blast
  have Kc: "clique K" using Km by (simp add: maxclq_def)
  have RK: "R \<subseteq> K" using s1 by blast
  have KRP: "K \<subseteq> R \<union> P" using s2 vP by blast
  have KX: "K \<inter> X = {}"
  proof (rule equals0I)
    fix k assume k: "k \<in> K \<inter> X"
    have "k \<noteq> v" using k vP W(4) by blast
    then have "k \<in> N v" using Kc k vK by (auto simp: clique_def N_iff)
    then show False using k s3 by blast
  qed
  show ?thesis unfolding semc_def using Km RK KRP KX by blast
qed

lemma children_disjoint:
  assumes w: "wfc R P X" and v: "v \<in> brs P X" and v': "v' \<in> brs P X" and ne: "v \<noteq> v'"
    and K: "K \<in> semc (insert v R) (chP P X v) (chX P X v)"
    and K': "K \<in> semc (insert v' R) (chP P X v') (chX P X v')"
  shows False
proof -
  have A: "K \<in> semc (insert v R) ((P - before P X v) \<inter> N v) ((X \<union> before P X v) \<inter> N v)"
    using K by (simp add: chP_def chX_def)
  have B: "K \<in> semc (insert v' R) ((P - before P X v') \<inter> N v') ((X \<union> before P X v') \<inter> N v')"
    using K' by (simp add: chP_def chX_def)
  have vK: "v \<in> K" and v'K: "v' \<in> K" using A B by (auto simp: semc_def)
  have Kc: "clique K" using A by (simp add: semc_def maxclq_def)
  have adjvv: "adj v v'" "adj v' v" using Kc vK v'K ne by (auto simp: clique_def)
  show False
  proof (cases "v < v'")
    case True
    then have "v \<in> before P X v'" using v by (simp add: before_def)
    moreover have "v \<in> N v'" using adjvv by (simp add: N_iff)
    ultimately have "v \<in> K \<inter> ((X \<union> before P X v') \<inter> N v')" using vK by blast
    then show False using B unfolding semc_def by blast
  next
    case False
    then have "v' < v" using ne by simp
    then have "v' \<in> before P X v" using v' by (simp add: before_def)
    moreover have "v' \<in> N v" using adjvv by (simp add: N_iff)
    ultimately have "v' \<in> K \<inter> ((X \<union> before P X v) \<inter> N v)" using v'K by blast
    then show False using A unfolding semc_def by blast
  qed
qed

text \<open>At a search-terminal (P = {}) the semantics is the observation: R is reported iff X = {}.
  A terminal with X \<noteq> {} does not report R, because a vertex of X extends R.\<close>
theorem terminal_exact:
  assumes w: "wfc R {} X"
  shows "semc R {} X = obsc R {} X"
proof -
  note W = wfc_parts[OF w]
  have RX: "R \<inter> X = {}" using wfc_not_in_R[OF w] by blast
  have mx: "maxclq R \<longleftrightarrow> X = {}"
  proof
    assume m: "maxclq R"
    show "X = {}"
    proof (rule ccontr)
      assume "X \<noteq> {}"
      then obtain x where x: "x \<in> X" by blast
      have xV: "x \<in> V" using x W(3) by blast
      have xR: "\<forall>r\<in>R. adj x r" using x W(5) by blast
      have "x \<notin> R" using wfc_not_in_R[OF w] x by blast
      moreover have "clique (insert x R)" by (rule clique_insert[OF W(1) xV xR])
      ultimately show False using m xV by (auto simp: maxclq_def)
    qed
  next
    assume X: "X = {}"
    have "\<forall>w\<in>V - R. \<not> clique (insert w R)"
    proof (intro ballI notI)
      fix w assume wV: "w \<in> V - R" and c: "clique (insert w R)"
      have "\<forall>r\<in>R. adj w r" using c wV by (auto simp: clique_def)
      then have "w \<in> {} \<union> X" using W(6) wV by blast
      then show False using X by simp
    qed
    then show "maxclq R" using W(1) by (simp add: maxclq_def)
  qed
  have "semc R {} X = (if maxclq R then {R} else {})"
    using RX by (auto simp: semc_def)
  then show ?thesis using mx by (simp add: obsc_def)
qed

theorem split_exact:
  assumes w: "wfc R P X" and ne: "P \<noteq> {}"
  shows "semc R P X = (\<Union>v\<in>brs P X. semc (insert v R) (chP P X v) (chX P X v))"
proof (rule set_eqI, rule iffI)
  fix K assume K: "K \<in> semc R P X"
  have A: "Min (K \<inter> brs P X) \<in> brs P X" by (rule owner(1)[OF w ne K])
  have B: "K \<in> semc (insert (Min (K \<inter> brs P X)) R) (chP P X (Min (K \<inter> brs P X)))
                       (chX P X (Min (K \<inter> brs P X)))" by (rule owner(2)[OF w ne K])
  show "K \<in> (\<Union>v\<in>brs P X. semc (insert v R) (chP P X v) (chX P X v))" using A B by blast
next
  fix K assume "K \<in> (\<Union>v\<in>brs P X. semc (insert v R) (chP P X v) (chX P X v))"
  then obtain v where v: "v \<in> brs P X" and K: "K \<in> semc (insert v R) (chP P X v) (chX P X v)"
    by blast
  show "K \<in> semc R P X" by (rule child_sem_sub[OF w v K])
qed

section \<open>M4: PIR as an exact CTS\<close>

definition en_pir :: "'v pconf \<Rightarrow> 'v set" where
  "en_pir c = (case c of (R, P, X) \<Rightarrow> if wfc R P X \<and> P \<noteq> {} then brs P X else {})"

definition step_pir :: "'v pconf \<Rightarrow> 'v \<Rightarrow> 'v pconf" where
  "step_pir c v = (case c of (R, P, X) \<Rightarrow> child R P X v)"

definition mu_pir :: "'v pconf \<Rightarrow> nat" where
  "mu_pir c = (case c of (R, P, X) \<Rightarrow> card P)"

definition wf_pir :: "'v pconf \<Rightarrow> bool" where
  "wf_pir c = (case c of (R, P, X) \<Rightarrow> wfc R P X)"

definition Sem :: "'v pconf \<Rightarrow> 'v set set" where
  "Sem c = (case c of (R, P, X) \<Rightarrow> if wfc R P X then semc R P X else {})"

definition Obs :: "'v pconf \<Rightarrow> 'v set set" where
  "Obs c = (case c of (R, P, X) \<Rightarrow> if wfc R P X then obsc R P X else {})"

definition root :: "'v pconf" where
  "root = ({}, V, {})"

lemma en_pir_simp: "en_pir (R, P, X) = (if wfc R P X \<and> P \<noteq> {} then brs P X else {})"
  by (simp add: en_pir_def)

lemma step_pir_simp: "step_pir (R, P, X) v = child R P X v"
  by (simp add: step_pir_def)

lemma wf_pir_step:
  assumes "wf_pir c" "v \<in> en_pir c"
  shows "wf_pir (step_pir c v)"
proof -
  obtain R P X where c: "c = (R, P, X)" by (metis prod_cases3)
  have w: "wfc R P X" and v: "v \<in> brs P X" using assms c by (auto simp: wf_pir_def en_pir_simp split: if_splits)
  have "wfc (insert v R) (chP P X v) (chX P X v)" by (rule wfc_child[OF w v])
  then show ?thesis using c by (simp add: wf_pir_def step_pir_simp child_def)
qed

lemma en_pir_finite: "finite (en_pir c)"
proof -
  obtain R P X where c: "c = (R, P, X)" by (metis prod_cases3)
  show ?thesis
  proof (cases "wfc R P X \<and> P \<noteq> {}")
    case True
    then have "P \<subseteq> V" by (simp add: wfc_def)
    then have "finite (brs P X)" using brs_sub finV by (meson finite_subset)
    then show ?thesis using c True by (simp add: en_pir_simp)
  next
    case False
    then have "en_pir c = {}" using c by (auto simp: en_pir_simp)
    then show ?thesis by simp
  qed
qed

lemma mu_pir_dec: "v \<in> en_pir c \<Longrightarrow> mu_pir (step_pir c v) < mu_pir c"
proof -
  assume a: "v \<in> en_pir c"
  obtain R P X where c: "c = (R, P, X)" by (metis prod_cases3)
  have w: "wfc R P X" and v: "v \<in> brs P X" using a c by (auto simp: en_pir_simp split: if_splits)
  have "card (chP P X v) < card P" by (rule child_measure[OF w v])
  then show ?thesis using c by (simp add: mu_pir_def step_pir_simp child_def)
qed

lemma Sem_E1: "Sem c = Obs c \<union> (\<Union>v\<in>en_pir c. Sem (step_pir c v))"
proof -
  obtain R P X where c: "c = (R, P, X)" by (metis prod_cases3)
  show ?thesis
  proof (cases "wfc R P X")
    case False then show ?thesis using c by (simp add: Sem_def Obs_def en_pir_simp)
  next
    case w: True
    show ?thesis
    proof (cases "P = {}")
      case True
      then show ?thesis using c w terminal_exact[of R X] by (simp add: Sem_def Obs_def en_pir_simp)
    next
      case ne: False
      have kids: "\<And>v. v \<in> brs P X \<Longrightarrow> semc (insert v R) (chP P X v) (chX P X v) = Sem (step_pir c v)"
      proof -
        fix v assume v: "v \<in> brs P X"
        have "wfc (insert v R) (chP P X v) (chX P X v)" by (rule wfc_child[OF w v])
        then show "semc (insert v R) (chP P X v) (chX P X v) = Sem (step_pir c v)"
          using c by (simp add: Sem_def step_pir_simp child_def)
      qed
      have "Sem c = semc R P X" using c w by (simp add: Sem_def)
      also have "\<dots> = (\<Union>v\<in>brs P X. semc (insert v R) (chP P X v) (chX P X v))"
        by (rule split_exact[OF w ne])
      also have "\<dots> = (\<Union>v\<in>brs P X. Sem (step_pir c v))"
        by (rule SUP_cong[OF refl]) (rule kids)
      finally show ?thesis using c w ne by (simp add: Obs_def obsc_def en_pir_simp)
    qed
  qed
qed

lemma Sem_E2_obs: "v \<in> en_pir c \<Longrightarrow> Obs c \<inter> Sem (step_pir c v) = {}"
proof -
  assume a: "v \<in> en_pir c"
  obtain R P X where c: "c = (R, P, X)" by (metis prod_cases3)
  have "P \<noteq> {}" using a c by (auto simp: en_pir_simp split: if_splits)
  then show ?thesis using c by (simp add: Obs_def obsc_def)
qed

lemma Sem_E2_succ:
  assumes a: "v \<in> en_pir c" "v' \<in> en_pir c" "v \<noteq> v'"
  shows "Sem (step_pir c v) \<inter> Sem (step_pir c v') = {}"
proof (rule equals0I)
  fix K assume K: "K \<in> Sem (step_pir c v) \<inter> Sem (step_pir c v')"
  obtain R P X where c: "c = (R, P, X)" by (metis prod_cases3)
  have w: "wfc R P X" and v: "v \<in> brs P X" and v': "v' \<in> brs P X"
    using a c by (auto simp: en_pir_simp split: if_splits)
  have K1: "K \<in> semc (insert v R) (chP P X v) (chX P X v)"
    using K c by (auto simp: Sem_def step_pir_simp child_def split: if_splits)
  have K2: "K \<in> semc (insert v' R) (chP P X v') (chX P X v')"
    using K c by (auto simp: Sem_def step_pir_simp child_def split: if_splits)
  show False by (rule children_disjoint[OF w v v' a(3) K1 K2])
qed

lemma Sem_finite: "finite (Sem c)"
proof -
  have "Sem c \<subseteq> Pow V"
    by (auto simp: Sem_def semc_def maxclq_def clique_def split: prod.splits)
  then show ?thesis using finV by (meson finite_Pow_iff finite_subset)
qed

sublocale pir: cts_exact en_pir step_pir root mu_pir Sem Obs
proof unfold_locales
  fix c show "finite (en_pir c)" by (rule en_pir_finite)
next
  fix l c assume "l \<in> en_pir c" then show "mu_pir (step_pir c l) < mu_pir c" by (rule mu_pir_dec)
next
  fix c show "Sem c = Obs c \<union> (\<Union>l\<in>en_pir c. Sem (step_pir c l))" by (rule Sem_E1)
next
  fix l c assume "l \<in> en_pir c" then show "Obs c \<inter> Sem (step_pir c l) = {}" by (rule Sem_E2_obs)
next
  fix l c l' assume "l \<in> en_pir c" "l' \<in> en_pir c" "l \<noteq> l'"
  then show "Sem (step_pir c l) \<inter> Sem (step_pir c l') = {}" by (rule Sem_E2_succ)
next
  fix c show "finite (Sem c)" by (rule Sem_finite)
qed

text \<open>The counting contribution: 1 at a reporting terminal, 0 elsewhere.\<close>
definition report :: "'v pconf \<Rightarrow> nat" where
  "report c = card (Obs c)"

lemma report_simp:
  "report (R, P, X) = (if wfc R P X \<and> P = {} \<and> X = {} then 1 else 0)"
  by (simp add: report_def Obs_def obsc_def)

theorem pir_value:
  fixes \<gamma> :: "'v set \<Rightarrow> 'k::comm_monoid_add"
  assumes "wfc R P X"
  shows "pir.val (\<lambda>d. \<Sum>K\<in>Obs d. \<gamma> K) (R, P, X) = (\<Sum>K\<in>semc R P X. \<gamma> K)"
proof -
  have "pir.val (\<lambda>d. \<Sum>K\<in>Obs d. \<gamma> K) (R, P, X) = (\<Sum>K\<in>Sem (R, P, X). \<gamma> K)"
    by (rule pir.local_to_global)
  then show ?thesis using assms by (simp add: Sem_def)
qed

theorem pir_count:
  assumes "wfc R P X"
  shows "pir.val report (R, P, X) = card (semc R P X)"
proof -
  have "pir.val (\<lambda>d. card (Obs d)) (R, P, X) = card (Sem (R, P, X))"
    by (rule pir.counting_exact)
  then show ?thesis using assms by (simp add: Sem_def report_def[abs_def])
qed

lemma semc_root: "semc {} V {} = {K. maxclq K}"
  by (auto simp: semc_def maxclq_def clique_def)

text \<open>End-to-end: the valuation of the PIR CTS at the root (\<emptyset>, V, \<emptyset>) counts the maximal cliques, and for
  any commutative monoid it is the sum over the maximal cliques.\<close>
theorem pir_counts_maximal_cliques: "pir.val report root = card {K. maxclq K}"
  using pir_count[OF wfc_root] by (simp add: root_def semc_root)

theorem pir_value_root:
  fixes \<gamma> :: "'v set \<Rightarrow> 'k::comm_monoid_add"
  shows "pir.val (\<lambda>d. \<Sum>K\<in>Obs d. \<gamma> K) root = (\<Sum>K\<in>{K. maxclq K}. \<gamma> K)"
  using pir_value[OF wfc_root, of \<gamma>] by (simp add: root_def semc_root)

section \<open>M5: canonical roots\<close>

definition croot :: "'v \<Rightarrow> 'v pconf" where
  "croot v = ({v}, N v \<inter> {w. v < w}, N v \<inter> {w. w < v})"

lemma wfc_croot:
  assumes v: "v \<in> V"
  shows "wfc {v} (N v \<inter> {w. v < w}) (N v \<inter> {w. w < v})"
proof -
  have c: "clique {v}" using v by (simp add: clique_def)
  have a: "\<forall>w\<in>(N v \<inter> {w. v < w}) \<union> (N v \<inter> {w. w < v}). \<forall>r\<in>{v}. adj w r"
    using adj_sym by (auto simp: N_iff)
  have m: "\<forall>w\<in>V - {v}. (\<forall>r\<in>{v}. adj w r) \<longrightarrow> w \<in> (N v \<inter> {w. v < w}) \<union> (N v \<inter> {w. w < v})"
    using adj_sym by (auto simp: N_iff neq_iff)
  show ?thesis unfolding wfc_def using c a m N_V by auto
qed

lemma semc_croot:
  assumes v: "v \<in> V"
  shows "semc {v} (N v \<inter> {w. v < w}) (N v \<inter> {w. w < v}) = {K. maxclq K \<and> K \<noteq> {} \<and> Min K = v}"
proof (rule set_eqI, rule iffI)
  fix K assume "K \<in> semc {v} (N v \<inter> {w. v < w}) (N v \<inter> {w. w < v})"
  then have Km: "maxclq K" and vK: "v \<in> K" and sub: "K \<subseteq> {v} \<union> (N v \<inter> {w. v < w})"
    by (auto simp: semc_def)
  have fK: "finite K" by (rule maxclq_finite[OF Km])
  have "\<forall>k\<in>K. v \<le> k" using sub by (auto intro: less_imp_le)
  then have "Min K = v" using fK vK by (intro Min_eqI) auto
  then show "K \<in> {K. maxclq K \<and> K \<noteq> {} \<and> Min K = v}" using Km vK by blast
next
  fix K assume "K \<in> {K. maxclq K \<and> K \<noteq> {} \<and> Min K = v}"
  then have Km: "maxclq K" and ne: "K \<noteq> {}" and mn: "Min K = v" by auto
  have fK: "finite K" by (rule maxclq_finite[OF Km])
  have vK: "v \<in> K" using Min_in[OF fK ne] mn by simp
  have le: "\<forall>k\<in>K. v \<le> k" using Min_le[OF fK] mn by blast
  have Kc: "clique K" using Km by (simp add: maxclq_def)
  have nb: "\<forall>k\<in>K. k \<noteq> v \<longrightarrow> k \<in> N v" using Kc vK by (auto simp: clique_def N_iff)
  have sub: "K \<subseteq> {v} \<union> (N v \<inter> {w. v < w})"
  proof
    fix k assume k: "k \<in> K"
    show "k \<in> {v} \<union> (N v \<inter> {w. v < w})"
    proof (cases "k = v")
      case True then show ?thesis by simp
    next
      case False
      have "v \<le> k" using le k by blast
      then have "v < k" using False by (metis order_le_neq_trans)
      then show ?thesis using nb k False by blast
    qed
  qed
  have dis: "K \<inter> (N v \<inter> {w. w < v}) = {}" using le leD by blast
  show "K \<in> semc {v} (N v \<inter> {w. v < w}) (N v \<inter> {w. w < v})"
    unfolding semc_def using Km vK sub dis by blast
qed

text \<open>Lemma lem:owner: summed over the canonical roots, the counting valuation is the number of
  non-empty maximal cliques; each one is counted at the root of its least vertex only.\<close>
theorem canonical_roots:
  "(\<Sum>v\<in>V. pir.val report (croot v)) = card {K. maxclq K \<and> K \<noteq> {}}"
proof -
  let ?A = "\<lambda>v. {K. maxclq K \<and> K \<noteq> {} \<and> Min K = v}"
  have "(\<Sum>v\<in>V. pir.val report (croot v)) = (\<Sum>v\<in>V. card (?A v))"
  proof (rule sum.cong[OF refl])
    fix v assume v: "v \<in> V"
    have "pir.val report (croot v) = card (semc {v} (N v \<inter> {w. v < w}) (N v \<inter> {w. w < v}))"
      unfolding croot_def by (rule pir_count[OF wfc_croot[OF v]])
    then show "pir.val report (croot v) = card (?A v)" using semc_croot[OF v] by simp
  qed
  also have "\<dots> = card (\<Union>v\<in>V. ?A v)"
  proof (rule card_UN_disjoint[symmetric])
    show "finite V" by (rule finV)
    show "\<forall>v\<in>V. finite (?A v)"
    proof
      fix v
      have "?A v \<subseteq> Pow V" by (auto simp: maxclq_def clique_def)
      then show "finite (?A v)" using finV by (meson finite_Pow_iff finite_subset)
    qed
    show "\<forall>v\<in>V. \<forall>w\<in>V. v \<noteq> w \<longrightarrow> ?A v \<inter> ?A w = {}" by blast
  qed
  also have "\<dots> = card {K. maxclq K \<and> K \<noteq> {}}"
  proof -
    have "(\<Union>v\<in>V. ?A v) = {K. maxclq K \<and> K \<noteq> {}}"
    proof (rule set_eqI, rule iffI)
      fix K assume "K \<in> (\<Union>v\<in>V. ?A v)" then show "K \<in> {K. maxclq K \<and> K \<noteq> {}}" by blast
    next
      fix K assume K: "K \<in> {K. maxclq K \<and> K \<noteq> {}}"
      then have Km: "maxclq K" and ne: "K \<noteq> {}" by auto
      have "Min K \<in> K" using Min_in[OF maxclq_finite[OF Km] ne] .
      then have "Min K \<in> V" using Km by (auto simp: maxclq_def clique_def)
      then show "K \<in> (\<Union>v\<in>V. ?A v)" using Km ne by blast
    qed
    then show ?thesis by (simp only:)
  qed
  finally show ?thesis .
qed

lemma maxclq_nonempty: "V \<noteq> {} \<Longrightarrow> maxclq K \<Longrightarrow> K \<noteq> {}"
proof
  assume V: "V \<noteq> {}" and Km: "maxclq K" and K: "K = {}"
  obtain w where w: "w \<in> V" using V by blast
  have "clique {w}" using w by (simp add: clique_def)
  then show False using Km K w by (auto simp: maxclq_def)
qed

corollary canonical_roots_all:
  assumes "V \<noteq> {}"
  shows "(\<Sum>v\<in>V. pir.val report (croot v)) = card {K. maxclq K}"
proof -
  have "{K. maxclq K \<and> K \<noteq> {}} = {K. maxclq K}" using maxclq_nonempty[OF assms] by blast
  then show ?thesis using canonical_roots by simp
qed

section \<open>M6: the work-pool interpreter\<close>

text \<open>The work-pool steps of CTS_Parallel: SPLIT replaces an item by all its children at once (the
  sibling updates of the children are already in them), EVALUATE replaces an item by its value.
  Whatever the interleaving, a terminated run returns the sum of the values of the initial items.\<close>
lemma pool_invariant:
  "(pir.par_step g)\<^sup>*\<^sup>* s s' \<Longrightarrow> pir.pinv g s' = pir.pinv g s"
  by (induction rule: rtranclp_induct) (auto dest: pir.pinv_step)

theorem pool_exact:
  assumes "(pir.par_step g)\<^sup>*\<^sup>* (W0, {#}) ({#}, Res)"
  shows "sum_mset Res = sum_mset (image_mset (pir.val g) W0)"
  using pool_invariant[OF assms] by (simp add: pir.pinv_def)

corollary pool_counts_maximal_cliques:
  assumes "(pir.par_step report)\<^sup>*\<^sup>* ({#root#}, {#}) ({#}, Res)"
  shows "sum_mset Res = card {K. maxclq K}"
  using pool_exact[OF assms] pir_counts_maximal_cliques by simp

corollary pool_canonical_roots:
  assumes V: "V \<noteq> {}"
    and run: "(pir.par_step report)\<^sup>*\<^sup>* (image_mset croot (mset_set V), {#}) ({#}, Res)"
  shows "sum_mset Res = card {K. maxclq K}"
proof -
  have "sum_mset Res = sum_mset (image_mset (pir.val report) (image_mset croot (mset_set V)))"
    by (rule pool_exact[OF run])
  also have "\<dots> = (\<Sum>v\<in>V. pir.val report (croot v))"
    by (simp only: sum_mset_image_comp sum_mset_image_mset_set[OF finV])
  also have "\<dots> = card {K. maxclq K}" by (rule canonical_roots_all[OF V])
  finally show ?thesis .
qed

section \<open>Each maximal clique is reported exactly once\<close>

text \<open>Paper Thm. 7, as far as the work pool goes: run the pool with the multiset of reported cliques as
  the value of a configuration.  Whatever the interleaving, the answer is the multiset of maximal
  cliques with every clique exactly once.\<close>
lemma maxclq_set_finite: "finite {K. maxclq K}"
proof -
  have "Sem root = {K. maxclq K}" using wfc_root by (simp add: Sem_def root_def semc_root)
  then show ?thesis using Sem_finite[of root] by simp
qed

lemma sum_singletons_mset_set: "finite A \<Longrightarrow> (\<Sum>x\<in>A. {#x#}) = mset_set A"
  by (induction rule: finite_induct) auto

theorem pool_reports_maximal_cliques:
  assumes "(pir.par_step (\<lambda>d. \<Sum>K\<in>Obs d. {#K#}))\<^sup>*\<^sup>* ({#root#}, {#}) ({#}, Res)"
  shows "sum_mset Res = mset_set {K. maxclq K}"
proof -
  have "sum_mset Res = pir.val (\<lambda>d. \<Sum>K\<in>Obs d. {#K#}) root"
    using pool_exact[OF assms] by simp
  also have "\<dots> = (\<Sum>K\<in>{K. maxclq K}. {#K#})" by (rule pir_value_root)
  also have "\<dots> = mset_set {K. maxclq K}" by (rule sum_singletons_mset_set[OF maxclq_set_finite])
  finally show ?thesis .
qed

corollary pool_exactly_once:
  assumes "(pir.par_step (\<lambda>d. \<Sum>K\<in>Obs d. {#K#}))\<^sup>*\<^sup>* ({#root#}, {#}) ({#}, Res)"
  shows "count (sum_mset Res) K = (if maxclq K then 1 else 0)"
  using pool_reports_maximal_cliques[OF assms] maxclq_set_finite
  by (cases "maxclq K") (simp_all add: count_mset_set)

end

end
