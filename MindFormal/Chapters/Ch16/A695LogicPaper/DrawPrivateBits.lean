import MindFormal.Chapters.Ch16.A695LogicPaper.DrawIterationEvents
import MindFormal.Tools.A695LogicPaper.DrawPrivacy

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory ProbabilityTheory A595Paper Logic.L82.Paper
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Γ Ω : Type*} [Fintype Γ] [mΩ : MeasurableSpace Ω]

/-- Original independent activity innovations give the full ideal word law
conditional on permitted pre-choice information. The information must be
available before this private computation, or the opponent must already be
committed there; observing its bit-dependent paper or timing later does not
satisfy this inclusion. No fairness premise is supplied by the world. -/
theorem paper_private_bits (P : EnvelopeParameters (viewCount Γ)) {σs : ℝ}
    (hs : P.parameters.σ ≤ σs)
    (E : StateExperiment Ω (viewCount Γ+4) 2 Unit Unit (PageFamily.Coord (viewCount Γ+4)))
    (information : {m : MeasurableSpace Ω // m ≤ (letI := mΩ; E.ground.filtration 0)})
    {B : Set Ω} (hB : MeasurableSet[information.val] B) (word : ℕ → Bool) (count : ℕ) :
    E.ground.μ.real (B ∩ bitWordEvent (idealBit P σs E) word count)=
      (1/2 : ℝ)^count*E.ground.μ.real B := by
  let := E.ground.probability
  have hsp := P.parameters.σ_pos.trans_le hs
  have hν : 0<P.parameters.ν := by linarith [P.parameters.ν_lower]
  have hv : (bitScale P.parameters.ν σs^2).toNNReal≠0 :=
    ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_pos (bit_scale_pos hν hsp)))
  apply conditional_word_probability E.ground.filtration (idealBit P σs E)
    (ideal_bit_known P σs E) ?_ (information.property _ hB) word count
  intro k A hA b
  have hτ := isStoppingTime_const E.ground.filtration (k : ℝ≥0)
  have hl := comparison_law (viewCount Γ) P hsp E hτ
  have hz : Measurable (comparison (viewCount Γ) P σs E (fun _ ↦ k)) :=
    (freshContrast_at_known E (k : ℝ≥0)
      (contrastRow (activitySource (2 : Fin (viewCount Γ+4))) (activitySource 1))
      P.parameters.ν (Real.sqrt 2*σs) 1).mono (E.ground.filtration.le _) le_rfl
  have hA' : MeasurableSet[hτ.measurableSpace] A := by
    change MeasurableSet[(isStoppingTime_const E.ground.filtration (k : ℝ≥0)).measurableSpace] A
    rw [IsStoppingTime.measurableSpace_const]
    exact hA
  exact conditional_fair_bit (mΩ := mΩ) hl.1 hz hv hl.2 hA' b

end
end MindFormal.A695LogicPaper.PrivatePaper
