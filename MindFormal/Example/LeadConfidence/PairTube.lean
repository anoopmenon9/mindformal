import MindFormal.Example.LeadConfidence.Activity
import MindFormal.Example.LeadConfidence.Reference
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Each original answer coordinate is compared with the reconstructed OU
path. Reflection is retained in the comparison theorem and then excluded by
the source interior margin. The loading residual cancels only the specified
common Brownian part. -/
theorem pair_coordinate_tube {Ω : Type*} (G : PhysicalGlobalData N n T Λ)
    (H : ℝ≥0) (i : Fin N) (B : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun t ↦ B t ω) (h0 : ∀ ω, B 0 ω=0) (ω : Ω)
    {d S υ sign L d₀ dT b : ℝ} (hsign : sign=1 ∨ sign=-1)
    (hd₀ : 0 ≤ d₀) (hdT : 0 ≤ dT) (hb : 0 ≤ b)
    (margin : L+4*(d₀+dT+2*b) < S)
    (inside : ∀ t ≤ H, |ScalarExit.ouPath G.data.activity.ν d 0 (2*υ) B t ω| ≤ L+2*(d₀+dT+2*b))
    (start : |mindActivity (G.state 0) i-S/2| ≤ d₀)
    (residual : ∀ t ≤ H, |G.driver t (.inr (.inl i))-sign*υ*B t ω| ≤ b)
    (target : ∀ t ∈ Icc (0:ℝ) H, |G.target i t-(S+sign*d)/2| ≤ dT)
    (t : HorizonTime (H:ℝ)) :
    |mindActivity (G.state t) i-
      (S+sign*ScalarExit.ouPath G.data.activity.ν d 0 (2*υ) B (t:ℝ).toNNReal ω)/2| ≤ d₀+dT+2*b := by
  apply activity_reference_tube G H i hd₀ hdT hb
    (raceActivity G.data.activity.ν d S υ sign B hc H ω)
    (raceDriver υ sign B hc H ω)
    (race_integrable G.data.activity.ν d S υ sign B hc H ω)
    (race_equation G.data.activity.ν d S υ sign B hc h0 H ω)
  · intro s
    have hst : (s:ℝ).toNNReal ≤ H := by
      exact Real.toNNReal_le_iff_le_coe.mpr s.property.2
    have hi := ScalarExit.reconstructed_interior margin (inside _ hst)
    change d₀+dT ≤ (S+sign*ScalarExit.ouPath G.data.activity.ν d 0 (2*υ) B (s:ℝ).toNNReal ω)/2
    rcases hsign with hs | hs <;> rw [hs] <;> simp only [one_mul,neg_one_mul]
    · linarith [hi.1]
    · linarith [hi.2]
  · rw [race_initial _ _ _ _ _ _ _ h0]
    exact start
  · intro s
    have hh := residual (s:ℝ).toNNReal (Real.toNNReal_le_iff_le_coe.mpr s.property.2)
    simpa only [raceDriver,ContinuousMap.coe_mk,Real.toNNReal_zero,h0,mul_zero,sub_zero] using hh
  · exact target

end
end MindFormal.LeadConfidence
