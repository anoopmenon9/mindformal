import MindFormal.Tools.FiniteDecisionTests
set_option linter.style.header false

namespace MindFormal.A640Standards.MarkError
noncomputable section
open scoped BigOperators
open FiniteDecision
attribute [local instance] Classical.propDecidable

/-- Total variation of two finite mark laws, with every missing and
off-menu label retained. For probabilities this is their event-distance. -/
def tv {M : Type*} [Fintype M] (p q : M → ℝ) : ℝ := (∑ m, |p m-q m|)/2

theorem tv_nonneg {M : Type*} [Fintype M] (p q : M → ℝ) : 0 ≤ tv p q := by
  exact div_nonneg (Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)) (by norm_num)

theorem tv_symm {M : Type*} [Fintype M] (p q : M → ℝ) : tv p q = tv q p := by
  simp only [tv, abs_sub_comm]

/-- The triangle inequality retains the event-distance normalization. -/
theorem tv_triangle {M : Type*} [Fintype M] (p q r : M → ℝ) : tv p r ≤ tv p q + tv q r := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun m _ ↦ abs_sub_le (p m) (q m) (r m))
  rw [Finset.sum_add_distrib] at h
  unfold tv
  linarith

/-- The oscillation bound: equal-mass finite laws charge payoff range,
not absolute payoff size. This is the constant used in RM1.6. -/
theorem expectation {M : Type*} [Fintype M] (p q u : M → ℝ) {l r : ℝ}
    (mass : ∑ m, p m = ∑ m, q m) (hu : ∀ m, l ≤ u m ∧ u m ≤ r) :
    |mean p u-mean q u| ≤ (r-l)*tv p q := by
  have hid : mean p u-mean q u = ∑ m, (p m-q m)*(u m-(l+r)/2) := by
    simp only [mean, mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, mass]
    ring
  have hb (m : M) : |u m-(l+r)/2| ≤ (r-l)/2 := by
    rw [abs_le]
    constructor <;> linarith [hu m]
  rw [hid]
  calc
    _ ≤ ∑ m, |(p m-q m)*(u m-(l+r)/2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m, |p m-q m| * ((r-l)/2) := Finset.sum_le_sum (fun m _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb m) (abs_nonneg _))
    _ = _ := by rw [← Finset.sum_mul]; unfold tv; ring

/-- RM1.6: any specified missing-mark event moves by at most TV.
Thus the half-L1 definition above bounds every finite event. -/
theorem event_mass {M : Type*} [Fintype M] (p q : M → ℝ) (S : Finset M)
    (mass : ∑ m, p m = ∑ m, q m) :
    |(∑ m ∈ S, p m)-(∑ m ∈ S, q m)| ≤ tv p q := by
  have h := expectation p q (fun m ↦ if m ∈ S then 1 else 0) mass
    (l := 0) (r := 1) (fun m ↦ by split_ifs <;> norm_num)
  simpa [mean,Finset.sum_ite_mem] using h

/-- The finite pushforward keeps all labels, including absence. -/
def push {M C : Type*} [Fintype M] (p : M → ℝ) (f : M → C) (c : C) : ℝ :=
  ∑ m, if f m = c then p m else 0

theorem push_mean {M C : Type*} [Fintype M] [Fintype C]
    (p : M → ℝ) (f : M → C) (u : C → ℝ) :
    mean (push p f) u=mean p (fun m ↦ u (f m)) := by
  classical
  simp only [mean,push,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  simp

/-- Taking a finite marginal does not increase total variation. -/
theorem push_contraction {M C : Type*} [Fintype M] [Fintype C]
    (p q : M → ℝ) (f : M → C) : tv (push p f) (push q f) ≤ tv p q := by
  have hi (c : C) : |push p f c-push q f c| ≤
      ∑ m, if f m = c then |p m-q m| else 0 := by
    unfold push
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans_eq
    apply Finset.sum_congr rfl
    intro m _
    split_ifs <;> simp
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun c _ ↦ hi c)
  rw [Finset.sum_comm] at hs
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hs
  unfold tv
  linarith

/-- A marginal is a probability because it is computed from the
whole finite probability law. No supplied marginal law is needed. -/
theorem push_probability {M C : Type*} [Fintype M] [Fintype C]
    (p : M → ℝ) (f : M → C) (hp : Probability p) : Probability (push p f) := by
  constructor
  · intro c
    apply Finset.sum_nonneg
    intro m _
    split_ifs <;> simp [hp.1 m]
  · unfold push
    rw [Finset.sum_comm]
    simpa using hp.2

/-- The finite independent product is computed from its marginals. -/
def product {A C : Type*} [Fintype A] (p : A → C → ℝ) (s : A → C) : ℝ := ∏ i, p i (s i)

theorem product_sum {A C : Type*} [Fintype A] [Fintype C] [DecidableEq A] (p : A → C → ℝ) :
    (∑ s : A → C, product p s) = ∏ i, ∑ c, p i c := by
  simpa [product] using Finset.sum_prod_piFinset (ι := A) Finset.univ p

/-- Computed independent marginals form a probability. -/
theorem product_probability {A C : Type*} [Fintype A] [Fintype C] (p : A → C → ℝ)
    (hp : ∀ i, Probability (p i)) : Probability (product p) := by
  constructor
  · intro s
    exact Finset.prod_nonneg (fun i _ ↦ (hp i).1 (s i))
  · rw [product_sum]
    simp only [(hp _).2, Finset.prod_const_one]

/-- Changing one factor has exactly that factor's variation, because
all other factors have unit mass. This is the telescoping step in RM1.6. -/
theorem product_update {A C : Type*} [Fintype A] [Fintype C] [DecidableEq A]
    (p : A → C → ℝ) (q : C → ℝ) (hp : ∀ i, Probability (p i)) (i : A) :
    tv (product (Function.update p i q)) (product p) = tv q (p i) := by
  have hid (s : A → C) : |product (Function.update p i q) s-product p s| =
      product (Function.update p i (fun c ↦ |q c-p i c|)) s := by
    have he (v : C → ℝ) : product (Function.update p i v) s =
        v (s i) * ∏ j ∈ Finset.univ.erase i, p j (s j) := by
      rw [product, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      rw [Function.update_self]
      have ho : (∏ j ∈ Finset.univ.erase i, Function.update p i v j (s j)) =
          ∏ j ∈ Finset.univ.erase i, p j (s j) := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [ho,mul_comm]
    have hold : product p s = p i (s i) * ∏ j ∈ Finset.univ.erase i, p j (s j) := by
      simpa only [Function.update_eq_self] using he (p i)
    rw [he,he,hold,← sub_mul,abs_mul,
      abs_of_nonneg (Finset.prod_nonneg (fun j _ ↦ (hp j).1 (s j)))]
  unfold tv
  simp_rw [hid]
  rw [product_sum, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
  have ho : (∏ j ∈ Finset.univ.erase i, ∑ c, Function.update p i
      (fun c ↦ |q c-p i c|) j c) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1, (hp j).2]
  rw [ho,one_mul]

/-- RM1.6's product bound, proved by changing one marginal at a time. -/
theorem product_distance {A C : Type*} [Fintype A] [Fintype C]
    (p q : A → C → ℝ) (hp : ∀ i, Probability (p i)) (hq : ∀ i, Probability (q i)) :
    tv (product p) (product q) ≤ ∑ i, tv (p i) (q i) := by
  classical
  let hybrid (S : Finset A) (i : A) := if i ∈ S then p i else q i
  have hh (S : Finset A) (i : A) : Probability (hybrid S i) := by
    dsimp [hybrid]
    split_ifs <;> first | exact hp i | exact hq i
  have hs (S : Finset A) : tv (product (hybrid S)) (product q) ≤ ∑ i ∈ S, tv (p i) (q i) := by
    induction S using Finset.induction_on with
    | empty => simp [hybrid,tv]
    | @insert i S hi ih =>
      have he : hybrid (insert i S) = Function.update (hybrid S) i (p i) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [hybrid]
        · simp [hybrid, hj]
      calc
        _ ≤ tv (product (hybrid (insert i S))) (product (hybrid S)) +
            tv (product (hybrid S)) (product q) := tv_triangle _ _ _
        _ = tv (p i) (q i) + tv (product (hybrid S)) (product q) := by
          rw [he,product_update _ _ (hh S)]
          simp [hybrid,hi]
        _ ≤ tv (p i) (q i) + ∑ j ∈ S, tv (p j) (q j) := add_le_add_right ih _
        _ = _ := by rw [Finset.sum_insert hi]
  simpa [hybrid] using hs Finset.univ

/-- RM1.6: the product of J actual marginals moves by at most J times
the mark-law error, with every label retained in every marginal. -/
theorem marginal_product_distance {M A C : Type*} [Fintype M] [Fintype A] [Fintype C]
    (p q : M → ℝ) (f : M → A → C) (hp : Probability p) (hq : Probability q) :
    tv (product (fun i ↦ push p (fun m ↦ f m i)))
      (product (fun i ↦ push q (fun m ↦ f m i))) ≤ (Fintype.card A : ℝ)*tv p q := by
  apply (product_distance _ _ (fun i ↦ push_probability p _ hp)
    (fun i ↦ push_probability q _ hq)).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ push_contraction p q (fun m ↦ f m i))

/-- The distance from a joint law to its product marginals changes by
at most (J+1) times the original finite mark-law variation. -/
theorem product_defect {M A C : Type*} [Fintype M] [Fintype A] [Fintype C]
    (p q : M → ℝ) (f : M → A → C) (hp : Probability p) (hq : Probability q) :
    |tv (push p f) (product (fun i ↦ push p (fun m ↦ f m i))) -
      tv (push q f) (product (fun i ↦ push q (fun m ↦ f m i)))| ≤
      ((Fintype.card A : ℝ)+1)*tv p q := by
  let P := product (fun i ↦ push p (fun m ↦ f m i))
  let Q := product (fun i ↦ push q (fun m ↦ f m i))
  have hj := push_contraction p q f
  have hm := marginal_product_distance p q f hp hq
  have h1 := tv_triangle (push p f) (push q f) P
  have h2 := tv_triangle (push q f) Q P
  have h3 := tv_triangle (push q f) (push p f) Q
  have h4 := tv_triangle (push p f) P Q
  rw [tv_symm Q P] at h2
  rw [tv_symm (push q f) (push p f)] at h3
  change tv P Q ≤ _ at hm
  change |tv (push p f) P-tv (push q f) Q| ≤ _
  rw [abs_le]
  constructor <;> nlinarith

/-- A finite supremum inherits a common bound on its entries. -/
theorem max_error {D : Type*} [Fintype D] [Nonempty D] (u v : D → ℝ) {e : ℝ}
    (he : ∀ d, |u d - v d| ≤ e) :
    |Finset.univ.sup' Finset.univ_nonempty u - Finset.univ.sup' Finset.univ_nonempty v| ≤ e := by
  have hu : Finset.univ.sup' Finset.univ_nonempty u ≤
      Finset.univ.sup' Finset.univ_nonempty v + e := by
    apply (Finset.sup'_le_iff _ _).mpr
    intro d _
    have hh := (abs_le.mp (he d)).2
    have hm := Finset.le_sup' v (Finset.mem_univ d)
    linarith
  have hv : Finset.univ.sup' Finset.univ_nonempty v ≤
      Finset.univ.sup' Finset.univ_nonempty u + e := by
    apply (Finset.sup'_le_iff _ _).mpr
    intro d _
    have hh := (abs_le.mp (he d)).1
    have hm := Finset.le_sup' u (Finset.mem_univ d)
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- Regret against a finite list of deviations, on the stated law.
For a player use u(d,s)=U(update s player d) and stay(s)=U(s). -/
def regret {M D : Type*} [Fintype M] [Fintype D] [Nonempty D]
    (p : M → ℝ) (u : D → M → ℝ) (stay : M → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun d ↦ mean p (u d))-mean p stay

/-- RM1.6: a deviation tested directly against the joint law pays
twice its payoff range times TV. All payoffs, including any missing-mark
extensions, must lie in the declared interval. -/
theorem joint_regret {M D : Type*} [Fintype M] [Fintype D] [Nonempty D]
    (p q : M → ℝ) (u : D → M → ℝ) (stay : M → ℝ) {l r : ℝ}
    (mass : ∑ m, p m = ∑ m, q m)
    (hu : ∀ d m, l ≤ u d m ∧ u d m ≤ r) (hs : ∀ m, l ≤ stay m ∧ stay m ≤ r) :
    |regret p u stay-regret q u stay| ≤ 2*(r-l)*tv p q := by
  have hmax := max_error (fun d ↦ mean p (u d)) (fun d ↦ mean q (u d))
    (fun d ↦ expectation p q (u d) mass (hu d))
  have hstay := expectation p q stay mass hs
  unfold regret
  rw [abs_le] at hmax hstay ⊢
  constructor <;> linarith

/-- RM1.6's unilateral-regret bill under the computed products of
J marginals: exactly 2 J range Delta. The assumption Delta bounds the
two finite mark laws, not any supplied equilibrium or product law. -/
theorem product_regret {M A C D : Type*} [Fintype M] [Fintype A] [Fintype C]
    [Fintype D] [Nonempty D] (p q : M → ℝ) (f : M → A → C)
    (hp : Probability p) (hq : Probability q) (u : D → (A → C) → ℝ)
    (stay : (A → C) → ℝ) {l r Δ : ℝ} (hr : l ≤ r) (hΔ : tv p q ≤ Δ)
    (hu : ∀ d s, l ≤ u d s ∧ u d s ≤ r) (hs : ∀ s, l ≤ stay s ∧ stay s ≤ r) :
    |regret (product (fun i ↦ push p (fun m ↦ f m i))) u stay -
      regret (product (fun i ↦ push q (fun m ↦ f m i))) u stay| ≤
      2*(Fintype.card A : ℝ)*(r-l)*Δ := by
  have hpp := product_probability _ (fun i ↦ push_probability p (fun m ↦ f m i) hp)
  have hqp := product_probability _ (fun i ↦ push_probability q (fun m ↦ f m i) hq)
  have hreg := joint_regret _ _ u stay (hpp.2.trans hqp.2.symm) hu hs
  have hprod := marginal_product_distance p q f hp hq
  have hbound := mul_le_mul_of_nonneg_left (hprod.trans
    (mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg _))) (by positivity : 0 ≤ 2*(r-l))
  exact hreg.trans (by nlinarith)

end
end MindFormal.A640Standards.MarkError
