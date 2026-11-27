import MindTag
import MindFormal.Chapters.Ch17.PartnerInformation
import MindFormal.Run.A640Standards.Encounter

set_option linter.style.header false

namespace MindFormal.A640Standards
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld NativeRows
open scoped NNReal ENNReal

/-- A source-declared instrument counterexample, not a claimed acquired
native distribution: one event has calibrated mean one but an off majority
at every bar in (0,1]. -/
def meanComparisonLaw : Measure Bool :=
  (3/4 : ℝ≥0) • Measure.dirac false + (1/4 : ℝ≥0) • Measure.dirac true

instance meanComparisonLaw_probability : IsProbabilityMeasure meanComparisonLaw := by
  constructor
  have h : (3/4 : ℝ≥0) + 1/4 = 1 := by norm_num
  simpa [meanComparisonLaw,Measure.add_apply,Measure.smul_apply,ENNReal.coe_add] using
    congrArg ((↑) : ℝ≥0 → ℝ≥0∞) h

def meanComparisonRead (b : Bool) : ℝ := if b then 4 else 0

/-- Frequency calibration in mean does not imply a trialwise read or
semantic majority, even for a nonnegative, normalized mean on one atom. -/
@[clause "19.22" 71]
theorem result_19_22_71_L641 :
    (∀ b, 0 ≤ meanComparisonRead b) ∧
    (∫ b, meanComparisonRead b ∂meanComparisonLaw)=1 ∧
    (∀ bar : ℝ, 0 < bar → bar ≤ 1 →
      meanComparisonLaw.real {b | bar ≤ meanComparisonRead b}=1/4) ∧
    ¬ (∀ᵐ b ∂meanComparisonLaw, meanComparisonRead b=1) := by
  refine ⟨by intro b; cases b <;> norm_num [meanComparisonRead],?_,?_,?_⟩
  · rw [meanComparisonLaw,integral_add_measure]
    · norm_num [integral_smul_measure,meanComparisonRead,NNReal.smul_def,smul_eq_mul]
    · exact Integrable.of_finite
    · exact Integrable.of_finite
  · intro bar hb hb1
    have he : {b | bar ≤ meanComparisonRead b}={true} := by
      ext b
      cases b <;> simp [meanComparisonRead] <;> linarith
    rw [he]
    norm_num [measureReal_def,meanComparisonLaw,Measure.add_apply,Measure.smul_apply]
  · intro h
    have hz : ∀ᵐ b ∂meanComparisonLaw, False := h.mono (fun b hb ↦ by
      cases b <;> norm_num [meanComparisonRead] at hb)
    have he : meanComparisonLaw = 0 := by simpa using hz
    exact (NeZero.ne meanComparisonLaw) he

section Records
variable {Ω A J X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- GO6 applies to the complete controlled records of two actual native
continuations. It includes physical paths, floor pushes, received inputs,
duration and both timed act records; it is not an input-marginal estimate. -/
@[clause "19.22" 72]
theorem result_19_22_72_L641
    (E₀ E₁ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (p₀ p₁ : EncounterProtocol (Ω := Ω) (A := A) (N := N) (n := n)
      (V := V) (Λ := Λ) (X := X))
    (π₀ π₁ : Measure X) [IsProbabilityMeasure π₀] [IsProbabilityMeasure π₁]
    (decision : Set (OfferRecord A N n V Λ Unit)) (hd : MeasurableSet decision) :
    1-Page.totalVariation (p₀.kernel E₀ ∘ₘ π₀) (p₁.kernel E₁ ∘ₘ π₁) ≤
      (p₀.kernel E₀ ∘ₘ π₀).real decision +
        (p₁.kernel E₁ ∘ₘ π₁).real decisionᶜ :=
  Page.binary_errors_lower _ _ hd

end Records
end
end MindFormal.A640Standards
