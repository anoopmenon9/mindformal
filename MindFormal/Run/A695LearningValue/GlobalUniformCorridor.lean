import MindFormal.Run.A695LearningValue.NativeWindow
import MindFormal.Run.A695LearningValue.UniformCorridor

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem global_controlled_uniform (G : PhysicalGlobalData N n T Λ)
    {a : ℝ} (ha : 0 ≤ a) (H : ℝ≥0)
    (d : MindDriftData (Fin N) n T Λ) (hd : PhysicalCoefficientRegularity d)
    (hdata : G.data = d) (R : ControlledPath d H) (K : ℝ≥0)
    {B C d0 dw : ℝ} (hC : 0 ≤ C) (hd0 : 0 ≤ d0) (hdw : 0 ≤ dw)
    (href : ∀ t, ‖R.path t‖ ≤ B)
    (hlip : ∀ t : HorizonTime (H:ℝ), LipschitzOnWith K
      (assembledDrift d (R.input t) (R.mode t))
      {s | ‖s‖ ≤ B+C ∧ ∀ i, 0 ≤ mindTrace s i})
    (hu : ∀ t ∈ Ioc 0 (H:ℝ), G.input (a+t)=R.input t)
    (hq : ∀ t ∈ Ioc 0 (H:ℝ), G.pulse (a+t)=R.mode t)
    (hs : ‖G.state a-R.start.val‖ ≤ d0)
    (hw : ∀ t : HorizonTime (H:ℝ),
      ‖G.driver (a+(t:ℝ)).toNNReal-G.driver a.toNNReal-R.requiredDriver hd t‖ ≤ dw)
    (hclose : 2*(d0+dw)*Real.exp (2*K*H) < C) :
    ∀ t : HorizonTime (H:ℝ),
      ‖G.state (a+t)-R.path t‖ ≤ 2*(d0+dw)*Real.exp (2*K*H) ∧
        ‖G.state (a+t)-R.path t‖ < C := by
  have hx := native_window_solution G ha H.coe_nonneg
  rw [hdata] at hx
  have he := AstraCarried.fixed_solution_congr_Ioc hx hu hq
  exact fixed_controlled_uniform H d hd R (G.state a)
    (nativeWindowDriver G a H) (nativeWindowPath G a H) he K hC hd0 hdw
    href hlip hs hw hclose

end
end MindFormal.A695LearningValue
