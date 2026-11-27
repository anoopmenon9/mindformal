import MindFormal.Tools.A914PrimitiveLaw.Augment
import MindFormal.Run.A914PrimitiveLaw.Transport
import MindFormal.Run.A709HeldConcepts.ScalarPassage
set_option linter.style.header false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 8

/-! Any complete experiment, on any ground, read on the usual augmentation of
that ground: the same samples completed, the filtration with every null set
and right limits, the same sources. Its paths, pushes, inputs and both records
are the same functions; its arrival chances are unchanged. -/

namespace MindFormal.A914PrimitiveLaw
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- **The experiment on the usual augmentation of its ground.** -/
def lift (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) :
    CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (aug_brownian hB) :=
  completeExperiment_enlarge compl_le_aug (aug_brownian hB)
    (A897RecallCompletion.completeExperiment_pullback E measurePreserving_ofCompl)

theorem floorOnly_lift (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (floor : A674GeneralNoise.FloorOnly E) : A674GeneralNoise.FloorOnly (lift E) :=
  floorOnly_enlarge compl_le_aug (aug_brownian hB) _
    (A897RecallCompletion.floorOnly_pullback E measurePreserving_ofCompl floor)

theorem nativePassage_lift
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (i : Fin (N a)) (H : ℝ≥0) (α : ℝ) :
    A709HeldConcepts.nativePassage (lift E) a i H α =
      A709HeldConcepts.nativePassage E a i H α := by
  unfold A709HeldConcepts.nativePassage
  rw [Measure.real, Measure.real, Measure.coe_completion]
  rfl

theorem lift_path (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (t : ℝ≥0) (ω : Ω) : (lift E).observed.path a t ω = E.observed.path a t ω := rfl

theorem lift_input (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (t : ℝ≥0) (ω : Ω) : (lift E).observed.input t ω = E.observed.input t ω := rfl

end
end MindFormal.A914PrimitiveLaw
