import MindFormal.Example.A617Choice.TrainingPairedChoices

set_option linter.style.header false

namespace MindFormal.A617Choice.TrainingFamily.General.ChoicePlan
noncomputable section
open Set MeasureTheory A617Judgment
open scoped NNReal
variable {Qu δ tol bmin p : ℝ} {query : ℝ≥0}
  (C : ChoicePlan (9 / 10) sellingZ pairNeed 1 Qu δ tol bmin p query)
  {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (PageFamily.Coord 5)) (hB : CompletedEquationGround B)
  (clock : ClockSource B C.clockRate C.clockLaw)

/-- Choice is native. The selling response is independently calibrated,
with its own complete successful-price error and failure budget. -/
def SellingWorks : Prop :=
  C.MenuWorks B hB clock () 0 (fun _ ↦ true) 0 ∧
  ∀ (price : Ω → Fin 2 → ℝ) (f : ℝ → ℝ) (ep qp : ℝ), StrictMono f →
    0 ≤ ep → f (4 / 5) + 2 * ep < f (9 / 10) →
    ∀ instrument : Set Ω, MeasurableSet instrument → 1 - qp ≤ B.μ.real instrument →
      (∀ ω ∈ instrument, ∀ i, |price ω i - f (1 - pairNeed () i)| ≤ ep) →
      let u := menuInput C.σ 1 C.recipe.ε 0 (fun _ ↦ true)
      ∃ hu : 0 ≤ u, ∃ good : Set Ω, MeasurableSet good ∧
        1 - (p + qp) ≤ B.μ.real good ∧ ∀ ω ∈ good,
          C.Acquired () ((C.queryExperiment B hB clock () u hu).supportHistory ω) ∧
            C.Wins B hB clock () u hu 0 ω ∧ price ω 0 < price ω 1

theorem selling_works
    (hm : C.MenuWorks B hB clock () 0 (fun _ ↦ true) 0) : C.SellingWorks B hB clock := by
  refine ⟨hm, ?_⟩
  intro price f ep qp hf hep hgap instrument hi hμi hcal
  obtain ⟨hu, _, S, hS, hμS, hs⟩ := hm
  let := B.probability
  refine ⟨hu, S ∩ instrument, hS.inter hi, ?_, ?_⟩
  · apply le_trans ?_ (pair_event_mass B.μ S instrument hS hi hμS hμi)
    linarith [min_le_right (1 : ℝ) (p + qp)]
  · intro ω hω
    refine ⟨(hs ω hω.1).1, (hs ω hω.1).2, ?_⟩
    have h0 := (abs_le.mp (hcal ω hω.2 0)).2
    have h1 := (abs_le.mp (hcal ω hω.2 1)).1
    have hmono := hf (by norm_num : (4 / 5 : ℝ) < 9 / 10)
    norm_num only [pairNeed, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num,
      show (1 : ℝ) - 1 / 10 = 9 / 10 by norm_num] at h0 h1
    linarith

end
end MindFormal.A617Choice.TrainingFamily.General.ChoicePlan
