import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic
set_option linter.style.header false

namespace MindFormal.CalibrationTransfer
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-- Outcome, presented bit, selected coordinate, and a private mixture coin.
Only the first three coordinates are accessible to the response program. -/
abbrev CoupledCase := Bool × Bool × Bool × Bool
abbrev JointCase := Bool × Bool × Bool
abbrev PresentedCase := Bool × Bool × Bool

/-- Algebraically simplified mixture weights. The zero branch is kept;
at mu=1/2 the remaining off-diagonal non-outcome branch has zero mass. -/
def caseWeight (μ : ℝ) (z : CoupledCase) : ℝ :=
  if z.1 then (if z.2.2.2 then 0 else μ / 4)
  else if z.2.2.2 then μ / 4 else (1 - 2 * μ) / 4

def pairFrom (h b s other : Bool) : JointCase :=
  if s then (h, other, b) else (h, b, other)

def plusCase (z : CoupledCase) : JointCase :=
  pairFrom z.1 z.2.1 z.2.2.1 (if z.1 then z.2.1 else !z.2.1)

def minusCase (z : CoupledCase) : JointCase :=
  pairFrom z.1 z.2.1 z.2.2.1
    (if z.1 then !z.2.1 else if z.2.2.2 then z.2.1 else !z.2.1)

def presented (s : Bool) (z : JointCase) : PresentedCase :=
  (z.1, (if s then z.2.2 else z.2.1), s)

theorem caseWeight_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (hhalf : μ ≤ 1 / 2)
    (z : CoupledCase) : 0 ≤ caseWeight μ z := by
  rcases z with ⟨h, b, s, d⟩
  cases h <;> cases d <;> simp only [caseWeight, Bool.false_eq_true, ↓reduceIte]
  <;> linarith

theorem caseWeight_sum (μ : ℝ) : ∑ z : CoupledCase, caseWeight μ z = 1 := by
  simp [Fintype.sum_prod_type, caseWeight]
  ring

def casePMF (μ : ℝ) (hμ : 0 ≤ μ) (hhalf : μ ≤ 1 / 2) : PMF CoupledCase :=
  PMF.ofFintype (fun z ↦ ENNReal.ofReal (caseWeight μ z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ caseWeight_nonneg hμ hhalf z),
      caseWeight_sum, ENNReal.ofReal_one])

/-- The selected coordinate is independent and fair; the fresh outcome has
prevalence mu; either presented bit is fair conditional on the outcome. -/
def presentedWeight (μ : ℝ) (z : PresentedCase) : ℝ :=
  if z.1 then μ / 4 else (1 - μ) / 4

def plusWeight (μ : ℝ) (z : JointCase) : ℝ :=
  if z.1 then (if z.2.1 = z.2.2 then μ / 2 else 0)
  else if z.2.1 = z.2.2 then 0 else (1 - μ) / 2

def minusWeight (μ : ℝ) (z : JointCase) : ℝ :=
  if z.1 then (if z.2.1 = z.2.2 then 0 else μ / 2)
  else if z.2.1 = z.2.2 then μ / 2 else (1 - 2 * μ) / 2

def mass {α : Type*} [Fintype α] (w : α → ℝ) (P : α → Prop)
    [DecidablePred P] : ℝ := ∑ z, if P z then w z else 0

theorem plus_marginal (μ : ℝ) (z : JointCase) :
    mass (caseWeight μ) (fun c ↦ plusCase c = z) = plusWeight μ z := by
  rcases z with ⟨h,e,f⟩
  cases h <;> cases e <;> cases f <;>
    simp [mass, Fintype.sum_prod_type, caseWeight, plusCase,
      pairFrom, plusWeight] <;> ring

theorem minus_marginal (μ : ℝ) (z : JointCase) :
    mass (caseWeight μ) (fun c ↦ minusCase c = z) = minusWeight μ z := by
  rcases z with ⟨h,e,f⟩
  cases h <;> cases e <;> cases f <;>
    simp [mass, Fintype.sum_prod_type, caseWeight, minusCase,
      pairFrom, minusWeight] <;> ring

/-- The independently selected coordinate is fair even conditional on the
whole hidden joint case. In particular training cannot encode the other bit
through its selector. -/
theorem selector_independent (μ : ℝ) (z : JointCase) (s : Bool) :
    mass (caseWeight μ) (fun c ↦ plusCase c = z ∧ c.2.2.1 = s) = plusWeight μ z / 2 ∧
    mass (caseWeight μ) (fun c ↦ minusCase c = z ∧ c.2.2.1 = s) = minusWeight μ z / 2 := by
  rcases z with ⟨h, e, f⟩
  cases h <;> cases e <;> cases f <;> cases s <;>
    simp [mass, Fintype.sum_prod_type, caseWeight, plusCase, minusCase,
      pairFrom, plusWeight, minusWeight] <;> ring_nf <;> trivial

/-- The PMF pushforward is the finite real marginal computed above.
This connects the displayed tables to genuine probability laws. -/
theorem casePMF_map {Y : Type*} [DecidableEq Y]
    {μ : ℝ} (hμ : 0 ≤ μ) (hhalf : μ ≤ 1 / 2)
    (f : CoupledCase → Y) (y : Y) :
    ((casePMF μ hμ hhalf).map f) y =
      ENNReal.ofReal (mass (caseWeight μ) (fun c ↦ f c = y)) := by
  rw [PMF.map_apply, tsum_fintype]
  unfold mass
  rw [ENNReal.ofReal_sum_of_nonneg (by
    intro c _
    split_ifs
    · exact caseWeight_nonneg hμ hhalf c
    · exact le_rfl)]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : f c = y
  · simp only [hc, ite_true, casePMF, PMF.ofFintype_apply]
  · simp only [hc, Ne.symm hc, ite_false, ENNReal.ofReal_zero]

/-- Pointwise coupling of all presented data, including which bit was
chosen. Equality is derived from the two hidden completions. -/
theorem presented_equal (c : CoupledCase) :
    presented c.2.2.1 (plusCase c) = presented c.2.2.1 (minusCase c) := by
  rcases c with ⟨h,b,s,d⟩
  cases s <;> simp [presented, plusCase, minusCase, pairFrom]

theorem presented_formula (c : CoupledCase) :
    presented c.2.2.1 (plusCase c) = (c.1, c.2.1, c.2.2.1) := by
  rcases c with ⟨h,b,s,d⟩
  cases s <;> simp [presented, plusCase, pairFrom]

theorem presented_marginal (μ : ℝ) (z : PresentedCase) :
    mass (caseWeight μ) (fun c ↦ presented c.2.2.1 (plusCase c) = z) =
      presentedWeight μ z := by
  simp only [presented_formula]
  rcases z with ⟨h,b,s⟩
  cases h <;> cases b <;> cases s <;>
    simp [mass, Fintype.sum_prod_type, caseWeight, presentedWeight] <;> ring

/-- Each individual bit is fair conditional on either outcome, in
both worlds. This includes the rare and the nonrare outcomes. -/
theorem individual_bits (μ : ℝ) (h b : Bool) :
    mass (plusWeight μ) (fun z ↦ z.1 = h ∧ z.2.1 = b) =
        (if h then μ else 1 - μ) / 2 ∧
    mass (plusWeight μ) (fun z ↦ z.1 = h ∧ z.2.2 = b) =
        (if h then μ else 1 - μ) / 2 ∧
    mass (minusWeight μ) (fun z ↦ z.1 = h ∧ z.2.1 = b) =
        (if h then μ else 1 - μ) / 2 ∧
    mass (minusWeight μ) (fun z ↦ z.1 = h ∧ z.2.2 = b) =
        (if h then μ else 1 - μ) / 2 := by
  cases h <;> cases b <;>
    simp [mass, Fintype.sum_prod_type, plusWeight, minusWeight] <;> ring

/-- The non-outcome diagonal mixture in the minus world has exactly the
printed weight mu/(1-mu); the remaining branch is nonnegative. -/
theorem minus_mixture {μ : ℝ} (hμ : 0 < μ) (hhalf : μ ≤ 1 / 2) :
    0 ≤ μ / (1 - μ) ∧ μ / (1 - μ) ≤ 1 ∧
      (1 - μ) * (μ / (1 - μ)) / 2 = μ / 2 ∧
      (1 - μ) * (1 - μ / (1 - μ)) / 2 = (1 - 2 * μ) / 2 := by
  have hd : 0 < 1 - μ := by linarith
  refine ⟨div_nonneg hμ.le hd.le, (div_le_one hd).mpr (by linarith), ?_, ?_⟩
  · field_simp
  · field_simp
    ring

/-- Both test cells have positive mass mu/2, while their outcome masses
are respectively mu/2 and zero. -/
theorem test_cell (μ : ℝ) :
    mass (plusWeight μ) (fun z ↦ z.2.1 = true ∧ z.2.2 = true) = μ / 2 ∧
    mass (minusWeight μ) (fun z ↦ z.2.1 = true ∧ z.2.2 = true) = μ / 2 ∧
    mass (plusWeight μ) (fun z ↦ z.1 = true ∧ z.2.1 = true ∧ z.2.2 = true) = μ / 2 ∧
    mass (minusWeight μ) (fun z ↦ z.1 = true ∧ z.2.1 = true ∧ z.2.2 = true) = 0 := by
  simp [mass, Fintype.sum_prod_type, plusWeight, minusWeight]

theorem test_posterior {μ : ℝ} (hμ : 0 < μ) :
    mass (plusWeight μ) (fun z ↦ z.1 = true ∧ z.2.1 = true ∧ z.2.2 = true) /
        mass (plusWeight μ) (fun z ↦ z.2.1 = true ∧ z.2.2 = true) = 1 ∧
      mass (minusWeight μ) (fun z ↦ z.1 = true ∧ z.2.1 = true ∧ z.2.2 = true) /
        mass (minusWeight μ) (fun z ↦ z.2.1 = true ∧ z.2.2 = true) = 0 := by
  obtain ⟨hP,hM,hPH,hMH⟩ := test_cell μ
  rw [hP,hM,hPH,hMH]
  exact ⟨div_self (by positivity), zero_div _⟩

/-- Infinitely many fresh paired cases, not a finite training restriction. -/
def caseStream (μ : ℝ) (hμ : 0 ≤ μ) (hhalf : μ ≤ 1 / 2) :
    Measure (ℕ → CoupledCase) :=
  Measure.infinitePi (fun _ : ℕ ↦ (casePMF μ hμ hhalf).toMeasure)

def plusPresented (c : ℕ → CoupledCase) : ℕ → PresentedCase :=
  fun n ↦ presented (c n).2.2.1 (plusCase (c n))

def minusPresented (c : ℕ → CoupledCase) : ℕ → PresentedCase :=
  fun n ↦ presented (c n).2.2.1 (minusCase (c n))

theorem stream_presented_equal : plusPresented = minusPresented := by
  funext c n
  exact presented_equal (c n)

/-- Any causal or noncausal response using only the complete presented
stream and the original common innovation seed agrees pointwise. The
response may contain the whole native path, both clocks, all acts and
returned inputs; it has no argument for an unpresented bit. -/
theorem full_response_equal {Seed History : Type*}
    (response : (ℕ → PresentedCase) → Seed → History)
    (c : ℕ → CoupledCase) (ω : Seed) :
    response (plusPresented c) ω = response (minusPresented c) ω := by
  rw [stream_presented_equal]

/-- Identical response kernels also give exactly the same full-history law,
without selecting a deterministic realization of a randomized kernel. -/
theorem full_kernel_equal {Seed History : Type*} [MeasurableSpace Seed]
    [MeasurableSpace History] (ρ : Measure ((ℕ → CoupledCase) × Seed))
    (K : Kernel ((ℕ → PresentedCase) × Seed) History) :
    K ∘ₘ ρ.map (fun z ↦ (plusPresented z.1, z.2)) =
      K ∘ₘ ρ.map (fun z ↦ (minusPresented z.1, z.2)) := by
  rw [stream_presented_equal]

end
end MindFormal.CalibrationTransfer
