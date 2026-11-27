import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
set_option linter.style.header false

/-! Complete binary-unit budgets and simultaneous response bounds. -/

namespace MindFormal.MarketComparisonMath
noncomputable section
open Set

/-- One indivisible unit and nonnegative divisible money, in one money unit. -/
def holding (h : Bool) : ℝ := if h then 1 else 0

def Affordable (p w : ℝ) (h : Bool) (m : ℝ) : Prop :=
  0 ≤ m ∧ p * holding h + m ≤ w

def BudgetMaximum (J : Bool → ℝ → ℝ) (p w : ℝ) (h : Bool) (m : ℝ) : Prop :=
  Affordable p w h m ∧ ∀ k c, Affordable p w k c → J k c ≤ J h m

/-- Positive money slope reduces the complete selling budget to its two best cash balances. -/
theorem selling_maximum_iff (J : Bool → ℝ → ℝ) (p w b s o : ℝ)
    (hp : 0 ≤ p) (hpw : p ≤ w) (hs : 0 < s)
    (hJ : ∀ h m, Affordable p w h m → J h m = s * (b * holding h + m) + o) :
    BudgetMaximum J p w false w ↔ b ≤ p := by
  have hw : 0 ≤ w := hp.trans hpw
  have h0 : Affordable p w false w := by simp [Affordable, holding, hw]
  have h1 : Affordable p w true (w-p) := by
    constructor
    · linarith
    · simp [holding]
  constructor
  · intro h
    have hcmp := h.2 true (w-p) h1
    rw [hJ _ _ h1,hJ _ _ h0] at hcmp
    simp only [holding, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add,
      mul_one] at hcmp
    nlinarith
  · intro hb
    refine ⟨h0,?_⟩
    intro k c hc
    rw [hJ _ _ hc,hJ _ _ h0]
    refine add_le_add ?_ le_rfl
    apply mul_le_mul_of_nonneg_left _ hs.le
    cases k with
    | false => simpa [Affordable, holding] using hc.2
    | true =>
      have hcost : p+c ≤ w := by simpa [holding] using hc.2
      simpa [holding] using (show b+c ≤ w by linarith)

/-- The buying budget uses the same denominator/price and every affordable bundle. -/
theorem buying_maximum_iff (J : Bool → ℝ → ℝ) (p w b s o : ℝ)
    (hp : 0 ≤ p) (hpw : p ≤ w) (hs : 0 < s)
    (hJ : ∀ h m, Affordable p w h m → J h m = s * (b * holding h + m) + o) :
    BudgetMaximum J p w true (w-p) ↔ p ≤ b := by
  have hw : 0 ≤ w := hp.trans hpw
  have h0 : Affordable p w false w := by simp [Affordable, holding, hw]
  have h1 : Affordable p w true (w-p) := by
    constructor
    · linarith
    · simp [holding]
  constructor
  · intro h
    have hcmp := h.2 false w h0
    rw [hJ _ _ h0,hJ _ _ h1] at hcmp
    simp only [holding, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add,
      mul_one] at hcmp
    nlinarith
  · intro hb
    refine ⟨h1,?_⟩
    intro k c hc
    rw [hJ _ _ hc,hJ _ _ h1]
    refine add_le_add ?_ le_rfl
    apply mul_le_mul_of_nonneg_left _ hs.le
    cases k with
    | false =>
      have hcost : c ≤ w := by simpa [holding] using hc.2
      simpa [holding] using (show c ≤ b+(w-p) by linarith)
    | true =>
      have hcost : p+c ≤ w := by simpa [holding] using hc.2
      simpa [holding] using (show b+c ≤ b+(w-p) by linarith)

def UniformBand (P : Set ℝ) (b : ℝ → ℝ) (b0 chi d e : ℝ) : Prop :=
  0 ≤ e ∧ ∀ p ∈ P, |b p-(b0+chi*(d-p))| ≤ e

/-- Undivided outer and inner tests remain meaningful at every coefficient sign. -/
theorem band_tests {P : Set ℝ} {b : ℝ → ℝ} {b0 chi d e p : ℝ}
    (h : UniformBand P b b0 chi d e) (hp : p ∈ P) :
    (b p ≤ p → b0+chi*d-e ≤ (1+chi)*p) ∧
    (p ≤ b p → (1+chi)*p ≤ b0+chi*d+e) ∧
    (b0+chi*d+e ≤ (1+chi)*p → b p ≤ p) ∧
    ((1+chi)*p ≤ b0+chi*d-e → p ≤ b p) ∧
    (b0+chi*d+e < (1+chi)*p → b p < p) ∧
    ((1+chi)*p < b0+chi*d-e → p < b p) := by
  have hb := abs_le.mp (h.2 p hp)
  constructor
  · intro hbp; nlinarith [hb.1]
  constructor
  · intro hpb; nlinarith [hb.2]
  constructor
  · intro hc; nlinarith [hb.2]
  constructor
  · intro hc; nlinarith [hb.1]
  constructor
  · intro hc; nlinarith [hb.2]
  · intro hc; nlinarith [hb.1]

/-- The same undivided inequality reverses for a negative coefficient and is
a constant feasibility test at zero; no division by those coefficients is used. -/
theorem signed_linear_tests (A c p : ℝ) :
    (0 < c → (A ≤ c*p ↔ A/c ≤ p) ∧ (c*p ≤ A ↔ p ≤ A/c)) ∧
    (c < 0 → (A ≤ c*p ↔ p ≤ A/c) ∧ (c*p ≤ A ↔ A/c ≤ p)) ∧
    (c=0 → (A ≤ c*p ↔ A ≤ 0) ∧ (c*p ≤ A ↔ 0 ≤ A)) := by
  refine ⟨?_,?_,?_⟩
  · intro hc
    constructor <;> simp only [div_le_iff₀ hc, le_div_iff₀ hc, mul_comm]
  · intro hc
    constructor <;> simp only [div_le_iff_of_neg hc, le_div_iff_of_neg hc, mul_comm]
  · intro hc
    simp [hc]

/-- IVT for the given coupled response family, including its endpoint cases. -/
theorem midpoint_support {lo hi delta : ℝ} {b1 b2 : ℝ → ℝ}
    (hlohi : lo ≤ hi) (hdelta : 0 < delta)
    (h1 : ContinuousOn b1 (Icc lo hi)) (h2 : ContinuousOn b2 (Icc lo hi))
    (hgap : ∀ p ∈ Icc lo hi, 2 * delta ≤ b2 p - b1 p)
    (hlo : lo ≤ (b1 lo + b2 lo) / 2) (hhi : (b1 hi + b2 hi) / 2 ≤ hi) :
    ∃ p ∈ Icc lo hi, p=(b1 p+b2 p)/2 ∧
      b1 p ≤ p-delta ∧ p+delta ≤ b2 p ∧ b1 p < p ∧ p < b2 p := by
  let f := fun p ↦ (b1 p+b2 p)/2-p
  have hf : ContinuousOn f (Icc lo hi) :=
    ((h1.add h2).div_const 2).sub continuousOn_id
  have hz : (0 : ℝ) ∈ Icc (f hi) (f lo) := by
    constructor <;> dsimp [f] <;> linarith
  obtain ⟨p,hp,hp0⟩ := intermediate_value_Icc' hlohi hf hz
  have hg := hgap p hp
  dsimp [f] at hp0
  exact ⟨p,hp,by linarith,by linarith,by linarith,by linarith,by linarith⟩

end
end MindFormal.MarketComparisonMath
