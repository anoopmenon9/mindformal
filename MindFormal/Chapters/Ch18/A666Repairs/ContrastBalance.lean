import MindFormal.Run.A641Practice.ContrastBalance
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A666Repairs
noncomputable section
open Set MeasureTheory ProbabilityTheory A641Practice
open scoped NNReal
variable {Ω T Λ J : Type*} [MeasurableSpace Ω] {N n : ℕ}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- P: CA10's centered stationary contrast balance.
H: Integrable initial contrast, full signed forcing,
loss product and original contrast innovation at a
positive native horizon, equal endpoint laws, and
the actual innovation's zero integral at that horizon.
C: Mean loss times mean contrast equals mean forcing
minus the loss-contrast covariance. Positive mean
loss also gives the divided form. The forcing keeps
both II writers and the moving gain inside products. -/
@[clause "24.17" 31]
theorem result_24_17_31_L667 (E : StateExperiment Ω N n T Λ J) (i j k : Fin N)
    (H : ℝ≥0) (hwindow : H=E.horizon) (hH : 0 < (H:ℝ))
    (h0 : Integrable (fun ω ↦ contrast (E.supportHistory ω) i j k 0) E.ground.μ)
    (hF : Integrable (fun ω ↦ ∫ s in (0:ℝ)..(H:ℝ),
      contrastForcing (E.supportHistory ω) i j k s) E.ground.μ)
    (hP : Integrable (fun ω ↦ ∫ s in (0:ℝ)..(H:ℝ),
      contrastLoss (E.supportHistory ω) i s*contrast (E.supportHistory ω) i j k s) E.ground.μ)
    (hN : Integrable (fun ω ↦ contrastNoise (E.supportHistory ω) i j k H) E.ground.μ)
    (hz : (∫ ω, contrastNoise (E.supportHistory ω) i j k H ∂E.ground.μ)=0)
    (stationary : IdentDistrib (fun ω ↦ contrast (E.supportHistory ω) i j k H)
      (fun ω ↦ contrast (E.supportHistory ω) i j k 0) E.ground.μ E.ground.μ) :
    let γ := historyMean E.ground.μ H (fun s ω ↦ contrastLoss (E.supportHistory ω) i s)
    let w := historyMean E.ground.μ H (fun s ω ↦ contrast (E.supportHistory ω) i j k s)
    let F := historyMean E.ground.μ H (fun s ω ↦ contrastForcing (E.supportHistory ω) i j k s)
    let cov := historyCov E.ground.μ H (fun s ω ↦ contrastLoss (E.supportHistory ω) i s)
      (fun s ω ↦ contrast (E.supportHistory ω) i j k s)
    γ*w=F-cov ∧ (0 < γ → w=(F-cov)/γ) := by
  subst H
  dsimp only
  have hb := contrast_mean_balance E i j k hH h0 hF hP hN stationary
  rw [hz,zero_div,add_zero] at hb
  exact ⟨hb,fun hγ ↦ (eq_div_iff hγ.ne').mpr (by simpa only [mul_comm] using hb)⟩

end
end MindFormal.A666Repairs
