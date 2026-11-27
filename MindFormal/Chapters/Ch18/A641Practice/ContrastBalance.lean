import MindFormal.Run.A641Practice.ContrastBalance
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω T Λ J : Type*} [MeasurableSpace Ω] {N n : ℕ}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- CA10, retaining the original innovation unless its actual process is
a true martingale. All loss/contrast products and forcing are native.
An invariant augmented occupation supplies the stated coordinate law. -/
@[clause "24.17" 31]
theorem result_24_17_31_L646 (E : StateExperiment Ω N n T Λ J) (i j k : Fin N)
    (H : ℝ≥0) (hwindow : H=E.horizon) (hH : 0 < (H:ℝ))
    (h0 : Integrable (fun ω ↦ contrast (E.supportHistory ω) i j k 0) E.ground.μ)
    (hF : Integrable (fun ω ↦ ∫ s in (0:ℝ)..(H:ℝ),
      contrastForcing (E.supportHistory ω) i j k s) E.ground.μ)
    (hP : Integrable (fun ω ↦ ∫ s in (0:ℝ)..(H:ℝ),
      contrastLoss (E.supportHistory ω) i s*contrast (E.supportHistory ω) i j k s) E.ground.μ)
    (hN : Integrable (fun ω ↦ contrastNoise (E.supportHistory ω) i j k H) E.ground.μ)
    (stationary : IdentDistrib (fun ω ↦ contrast (E.supportHistory ω) i j k H)
      (fun ω ↦ contrast (E.supportHistory ω) i j k 0) E.ground.μ E.ground.μ)
    (hγ : 0 < historyMean E.ground.μ H (fun s ω ↦ contrastLoss (E.supportHistory ω) i s)) :
    let γ := historyMean E.ground.μ H (fun s ω ↦ contrastLoss (E.supportHistory ω) i s)
    let w := historyMean E.ground.μ H (fun s ω ↦ contrast (E.supportHistory ω) i j k s)
    let F := historyMean E.ground.μ H (fun s ω ↦ contrastForcing (E.supportHistory ω) i j k s)
    let cov := historyCov E.ground.μ H (fun s ω ↦ contrastLoss (E.supportHistory ω) i s)
      (fun s ω ↦ contrast (E.supportHistory ω) i j k s)
    let innovation := (∫ ω, contrastNoise (E.supportHistory ω) i j k H ∂E.ground.μ)/(H:ℝ)
    γ*w=F-cov+innovation ∧ w=(F-cov+innovation)/γ ∧
      (Martingale (fun t : ℝ≥0 ↦ fun ω ↦ contrastNoise (E.supportHistory ω) i j k t)
        E.ground.filtration E.ground.μ → γ*w=F-cov) := by
  subst H
  dsimp only
  have hb := contrast_mean_balance E i j k hH h0 hF hP hN stationary
  refine ⟨hb, (eq_div_iff hγ.ne').mpr (by simpa only [mul_comm] using hb), ?_⟩
  intro hM
  rw [contrast_noise_mean_of_martingale E i j k hM E.horizon,zero_div,add_zero] at hb
  exact hb

end
end MindFormal.A641Practice
