import MindFormal.Run.ScoreCorridor
import MindFormal.Tools.RetellingSeparation.ConvolutionLead
set_option linter.style.header false

namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory

/-- Both reflected activities retain their original innovations. The four-noise
allowance follows from comparison with each coordinate's own target convolution. -/
theorem activity_lead_after {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (R : PhysicalGlobalData N n T Λ) (i j : Fin N) {a t c b : ℝ}
    (ha : 0 ≤ a) (hat : a < t) (hstart : -1 ≤ mindActivity (R.state 0) i - mindActivity (R.state
      0) j)
    (hb : ∀ u ∈ Icc 0 t, ∀ k, |R.driver u.toNNReal (.inr (.inl k))| ≤ b)
    (hlead : ∀ u ∈ Icc a t, c ≤ R.target i u - R.target j u) :
    c-(1+c)*Real.exp (-R.data.activity.ν*(t-a))-4*b ≤ 
      mindActivity (R.state t) i-mindActivity (R.state t) j := by
  have ht := ha.trans hat.le
  have hp := expConv_lead_after R.data.activity.ν_pos ha hat hstart
    (R.target_integrable i ht) (R.target_integrable j ht) (by
      intro u _
      linarith [(R.target_bounds i u).1,(R.target_bounds j u).2,R.data.activity.g_pos]) hlead
  have hi := R.activity_near_targetConv i (fun u hu ↦ hb u hu i) t ⟨ht,le_rfl⟩
  have hj := R.activity_near_targetConv j (fun u hu ↦ hb u hu j) t ⟨ht,le_rfl⟩
  change _ ≤ R.targetConv i t-R.targetConv j t at hp
  linarith [(abs_le.mp hi).1,(abs_le.mp hj).2]

end
end MindFormal.RetellingSeparation
