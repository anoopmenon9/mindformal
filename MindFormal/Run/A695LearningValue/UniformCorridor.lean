import MindFormal.Run.A695LearningValue.ControlledPath
import MindFormal.Run.AstraCarried.Continuation

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Complete controlled comparison with a proved common coefficient
constant. This permits a positive family of learning scales to use one
bound; the required driver still subtracts every actual writer. -/
theorem fixed_controlled_uniform (H : ℝ≥0)
    (d : MindDriftData (Fin N) n T Λ) (hd : PhysicalCoefficientRegularity d)
    (R : ControlledPath d H) (start : MindState (Fin N) n T Λ)
    (w x : C(HorizonTime (H : ℝ), MindState (Fin N) n T Λ))
    (hx : PhysicalFixedSolution H.coe_nonneg d R.input R.mode start w x)
    (K : ℝ≥0) {B C d0 dw : ℝ} (hC : 0 ≤ C)
    (hd0 : 0 ≤ d0) (hdw : 0 ≤ dw)
    (href : ∀ t, ‖R.path t‖ ≤ B)
    (hlip : ∀ t : HorizonTime (H : ℝ), LipschitzOnWith K
      (assembledDrift d (R.input t) (R.mode t))
      {s | ‖s‖ ≤ B+C ∧ ∀ i, 0 ≤ mindTrace s i})
    (hstart : ‖start-R.start.val‖ ≤ d0)
    (hdriver : ∀ t, ‖w t-R.requiredDriver hd t‖ ≤ dw)
    (hclose : 2*(d0+dw)*Real.exp (2*K*H) < C) :
    ∀ t, ‖x t-R.path t‖ ≤ 2*(d0+dw)*Real.exp (2*K*H) ∧
      ‖x t-R.path t‖ < C := by
  let f := fun t ↦ assembledDrift d (R.input t) (R.mode t) (x.IccExtend H.coe_nonneg t)
  let g := learningForcing d H.coe_nonneg R.input R.mode R.path
  obtain ⟨hx0,hxp,hf,he⟩ := hx
  have hlocal (t : HorizonTime (H : ℝ)) (ht : ‖x t-R.path t‖ ≤ C) :
      ‖f t-g t‖ ≤ K*‖x t-R.path t‖+(0:ℝ) := by
    have hxb : ‖x t‖ ≤ B+C := by
      have hh := norm_le_norm_sub_add (x t) (R.path t)
      linarith [href t]
    have hrb : ‖R.path t‖ ≤ B+C := (href t).trans (le_add_of_nonneg_right hC)
    have hh := (hlip t).dist_le_mul (x t) ⟨hxb,(hxp t).2⟩
      (R.path t) ⟨hrb,(R.physical t).2⟩
    dsimp only [f,g,learningForcing]
    rw [show x.IccExtend H.coe_nonneg (t:ℝ)=x t from Set.IccExtend_val H.coe_nonneg x t,
      show R.path.IccExtend H.coe_nonneg (t:ℝ)=R.path t from
        Set.IccExtend_val H.coe_nonneg R.path t]
    simpa only [dist_eq_norm,add_zero] using hh
  have hz : ‖x ⟨0,le_rfl,H.coe_nonneg⟩-R.path ⟨0,le_rfl,H.coe_nonneg⟩‖ < C := by
    rw [hx0,R.initial]
    have hex : 1 ≤ Real.exp (2*K*H) := Real.one_le_exp (by positivity)
    have hh := mul_le_mul_of_nonneg_left hex (by positivity : 0 ≤ 2*(d0+dw))
    exact hstart.trans_lt (by nlinarith)
  simpa only [add_zero] using
    reflectedForcing_corridor_closed H.coe_nonneg mindFloor f g hf
      (R.forcing_integrable hd) start R.start.val w (R.requiredDriver hd) x R.path
      he (R.equation hd) hd0 hdw K.coe_nonneg le_rfl hstart
      (fun _ _ t _ ↦ hdriver t) (fun _ ↦ (0:ℝ)) intervalIntegrable_const
      (fun t ↦ by simp) hlocal hz (by simpa only [add_zero] using hclose)

end
end MindFormal.A695LearningValue
