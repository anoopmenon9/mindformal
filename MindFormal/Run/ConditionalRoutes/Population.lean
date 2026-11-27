import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The two-preparation PI2.2 arithmetic. Native answer probabilities and
their separate prices must be proved before using this comparison. -/
namespace MindFormal.ConditionalRoutes
noncomputable section

def preparationMean (θ : ℝ) (f : Bool → ℝ) : ℝ := θ * f true + (1-θ) * f false

def referenceAnswer (forward task : Bool) : ℝ :=
  if task then (if forward then 0 else 1) else (if forward then 1 else 0)

def populationGap (θ : ℝ) (p : Bool → Bool → ℝ) : ℝ :=
  preparationMean θ (fun a ↦ p a false) - preparationMean θ (fun a ↦ p a true)

def pairedPrice (θ : ℝ) (q : Bool → Bool → ℝ) : ℝ :=
  preparationMean θ (fun a ↦ q a false) + preparationMean θ (fun a ↦ q a true)

theorem preparationMean_error {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (p r q : Bool → ℝ) (hp : ∀ a, |p a-r a| ≤ q a) :
    |preparationMean θ p-preparationMean θ r| ≤ preparationMean θ q := by
  have hs : preparationMean θ p-preparationMean θ r =
      θ*(p true-r true)+(1-θ)*(p false-r false) := by
    unfold preparationMean
    ring
  rw [hs]
  calc
    |θ*(p true-r true)+(1-θ)*(p false-r false)| ≤
        |θ*(p true-r true)|+|(1-θ)*(p false-r false)| := abs_add_le _ _
    _ = θ*|p true-r true|+(1-θ)*|p false-r false| := by
      rw [abs_mul,abs_mul,abs_of_nonneg hθ,abs_of_nonneg (sub_nonneg.mpr hθ')]
    _ ≤ preparationMean θ q := add_le_add
      (mul_le_mul_of_nonneg_left (hp true) hθ)
      (mul_le_mul_of_nonneg_left (hp false) (sub_nonneg.mpr hθ'))

theorem reference_population_gap (θ : ℝ) :
    populationGap θ referenceAnswer = 2*θ-1 := by
  simp [populationGap,preparationMean,referenceAnswer]
  ring

/-- PI2.2, with a separate native binary-comparison price for each task
and each acquired preparation. No successful response or price is proved
by this arithmetic lemma. -/
theorem population_gap_error {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (p q : Bool → Bool → ℝ)
    (hp : ∀ a b, |p a b-referenceAnswer a b| ≤ q a b) :
    |populationGap θ p-(2*θ-1)| ≤ pairedPrice θ q := by
  have hmp := preparationMean_error hθ hθ' (fun a ↦ p a false)
    (fun a ↦ referenceAnswer a false) (fun a ↦ q a false) (fun a ↦ hp a false)
  have hmt := preparationMean_error hθ hθ' (fun a ↦ p a true)
    (fun a ↦ referenceAnswer a true) (fun a ↦ q a true) (fun a ↦ hp a true)
  rw [← reference_population_gap θ]
  change |(_-_)-(_-_)| ≤ _
  have he : populationGap θ p-populationGap θ referenceAnswer =
      (preparationMean θ (fun a ↦ p a false)-
        preparationMean θ (fun a ↦ referenceAnswer a false))-
        (preparationMean θ (fun a ↦ p a true)-
          preparationMean θ (fun a ↦ referenceAnswer a true)) := by
    unfold populationGap
    ring
  change |populationGap θ p-populationGap θ referenceAnswer| ≤ _
  rw [he]
  exact (abs_sub _ _).trans (add_le_add hmp hmt)

/-- Two explicit distributions give opposite actual population signs
once each paired native error is smaller than its reference gap 1/2. -/
theorem opposite_population_signs (p q : Bool → Bool → ℝ)
    (hp : ∀ a b, |p a b-referenceAnswer a b| ≤ q a b)
    (hforward : pairedPrice (3/4) q < 1/2)
    (hnegative : pairedPrice (1/4) q < 1/2) :
    0 < populationGap (3/4) p ∧ populationGap (1/4) p < 0 := by
  have hf := abs_le.mp (population_gap_error (by norm_num : (0 : ℝ) ≤ 3/4)
    (by norm_num : (3/4 : ℝ) ≤ 1) p q hp)
  have hn := abs_le.mp (population_gap_error (by norm_num : (0 : ℝ) ≤ 1/4)
    (by norm_num : (1/4 : ℝ) ≤ 1) p q hp)
  constructor <;> linarith

end
end MindFormal.ConditionalRoutes
