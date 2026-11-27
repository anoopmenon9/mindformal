import MindFormal.Chapters.Ch16.A695LogicPaper.DrawPrivateBits
import MindFormal.Tools.A695LogicPaper.SelectedBits

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory ProbabilityTheory A595Paper Logic.L82.Paper
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Γ Ω : Type*} [Fintype Γ] [mΩ : MeasurableSpace Ω]

/-- The native program's deterministically selected Draw slots retain the
full joint fair-bit distribution, conditional on the complete permitted past.
The comparison is built from the original private activity innovations. -/
theorem paper_selected_bits (P : EnvelopeParameters (viewCount Γ)) {σs : ℝ}
    (hs : P.parameters.σ ≤ σs)
    (E : StateExperiment Ω (viewCount Γ+4) 2 Unit Unit (PageFamily.Coord (viewCount Γ+4)))
    (time : ℕ → ℕ) (hnext : ∀ k,time k+1≤time (k+1))
    (information : {m : MeasurableSpace Ω // m ≤ (letI := mΩ; E.ground.filtration 0)})
    {B : Set Ω} (hB : MeasurableSet[information.val] B) (word : ℕ → Bool) (count : ℕ) :
    E.ground.μ.real (B ∩ bitWordEvent (fun k ↦ idealBit P σs E (time k)) word count)=
      (1/2 : ℝ)^count*E.ground.μ.real B := by
  let := E.ground.probability
  have hsp := P.parameters.σ_pos.trans_le hs
  have hν : 0<P.parameters.ν := by linarith [P.parameters.ν_lower]
  have hv : (bitScale P.parameters.ν σs^2).toNNReal≠0 :=
    ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_pos (bit_scale_pos hν hsp)))
  apply selected_word_probability E.ground.μ E.ground.filtration time hnext
    (fun k ↦ idealBit P σs E (time k)) (fun k ↦ ideal_bit_known P σs E (time k)) ?_
      ((E.ground.filtration.mono (show (0 : ℝ≥0)≤time 0 from bot_le)) _
        (information.property _ hB)) word count
  intro k A hA b
  have hτ := isStoppingTime_const E.ground.filtration (time k : ℝ≥0)
  have hl := comparison_law (viewCount Γ) P hsp E hτ
  have hz : Measurable (comparison (viewCount Γ) P σs E (fun _ ↦ time k)) :=
    (freshContrast_at_known E (time k : ℝ≥0)
      (contrastRow (activitySource (2 : Fin (viewCount Γ+4))) (activitySource 1))
      P.parameters.ν (Real.sqrt 2*σs) 1).mono (E.ground.filtration.le _) le_rfl
  have hA' : MeasurableSet[hτ.measurableSpace] A := by
    change MeasurableSet[(isStoppingTime_const E.ground.filtration
      (time k : ℝ≥0)).measurableSpace] A
    rw [IsStoppingTime.measurableSpace_const]
    exact hA
  exact conditional_fair_bit (mΩ := mΩ) hl.1 hz hv hl.2 hA' b

end
end MindFormal.A695LogicPaper.PrivatePaper
