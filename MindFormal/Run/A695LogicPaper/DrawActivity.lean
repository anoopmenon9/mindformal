import MindFormal.Run.NativeWriterKernel
import MindFormal.Run.RestartedActivity
import MindFormal.Tools.A695LogicPaper.DrawKernel

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Clearance removes only the original zero-floor push on this interval.
The identity is subtracted from two equations of the same continuing path. -/
theorem positive_activity_increment (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hp : ∀ s ∈ Icc a b,0<G.x s i) :
    G.x b i=G.x a i+
      (∫ s in a..b,G.data.activity.ν*(G.target i s-G.x s i))+
      (G.driver b.toNNReal (.inr (.inl i))-G.driver a.toNNReal (.inr (.inl i))) := by
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (physicalGlobal_drift_coordinate_integrable G (.inr (.inl i)) le_rfl ha)
    (physicalGlobal_drift_coordinate_integrable G (.inr (.inl i)) ha hab)
  have e1 := physicalGlobal_coordinate_equation G b (ha.trans hab) (.inr (.inl i))
  have e0 := physicalGlobal_coordinate_equation G a ha (.inr (.inl i))
  have hpush := (physicalGlobal_reflection_field G i).2.2.2 a b ha hab hp
  change G.x b i=G.x 0 i+_+_+G.realPush b i at e1
  change G.x a i=G.x 0 i+_+_+G.realPush a i at e0
  have he : (∫ s in a..b,assembledDrift G.data (G.input s) (G.pulse s) (G.state s)
      (.inr (.inl i)))=(∫ s in a..b,G.data.activity.ν*(G.target i s-G.x s i)) := rfl
  rw [he] at hi
  linarith

def activityFilter (G : PhysicalGlobalData N n T Λ) (a : ℝ) (i : Fin N) (t : ℝ) : ℝ :=
  let ξ := fun s ↦ G.driver (a+s).toNNReal (.inr (.inl i))-
    G.driver a.toNNReal (.inr (.inl i))
  ξ t-∫ s in (0 : ℝ)..t,Real.exp (-G.data.activity.ν*(t-s))*G.data.activity.ν*ξ s

theorem activity_target_integrable (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    {a H : ℝ} (ha : 0 ≤ a) (hH : 0 ≤ H) :
    IntervalIntegrable (fun s ↦ G.data.activity.ν*G.target i (a+s)) volume 0 H := by
  have hi := physicalGlobal_drift_coordinate_integrable G (.inr (.inl i)) ha
    (le_add_of_nonneg_right hH)
  have hc : Continuous (fun s ↦ G.data.activity.ν*G.x s i) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  have he := hi.add (hc.intervalIntegrable a (a+H))
  have hf : IntervalIntegrable (fun s ↦ G.data.activity.ν*G.target i s) volume a (a+H) := by
    apply he.congr
    intro s _
    change G.data.activity.ν*(G.target i s-G.x s i)+G.data.activity.ν*G.x s i=_
    ring
  simpa only [sub_self,add_sub_cancel_left] using hf.comp_add_left a

/-- Exact filtered-innovation formula on the cleared native activity window.
All target dependence on the full pool, focus, values and signed rows stays
inside the displayed ordinary integral. -/
theorem activity_filter_equation (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    {a H : ℝ} (ha : 0 ≤ a) (hH : 0 ≤ H)
    (hp : ∀ s ∈ Icc (0 : ℝ) H,0<G.x (a+s) i) :
    G.x (a+H) i=Real.exp (-G.data.activity.ν*H)*G.x a i+
      (∫ s in (0 : ℝ)..H,Real.exp (-G.data.activity.ν*(H-s))*
        (G.data.activity.ν*G.target i (a+s)))+activityFilter G a i H := by
  let ξ := fun s ↦ G.driver (a+s).toNNReal (.inr (.inl i))-
    G.driver a.toNNReal (.inr (.inl i))
  have he := linear_variation_kernel (W0 := G.x a i) hH (fun s ↦ G.x (a+s) i) ξ
    (fun _ ↦ G.data.activity.ν) (fun s ↦ G.data.activity.ν*G.target i (a+s))
    intervalIntegrable_const (activity_target_integrable G i ha hH)
    (by unfold PhysicalGlobalData.x mindActivity; fun_prop) (by dsimp [ξ]; fun_prop) ?_
  · simp only [doseRetention,doseKernel,intervalIntegral.integral_const,sub_zero,
      smul_eq_mul] at he
    simp_rw [show ∀ s : ℝ,-(H*G.data.activity.ν)+s*G.data.activity.ν=
      -G.data.activity.ν*(H-s) from fun s ↦ by ring] at he
    simpa only [mul_comm H,neg_mul,activityFilter,ξ] using he
  · intro s hs
    have hi := positive_activity_increment G i ha (le_add_of_nonneg_right hs.1)
      (fun r hr ↦ by
        have hh := hp (r-a) ⟨by linarith [hr.1],by linarith [hr.2,hs.2]⟩
        simpa only [add_sub_cancel] using hh)
    have hint := intervalIntegral.integral_comp_add_left
      (fun u ↦ G.data.activity.ν*(G.target i u-G.x u i)) a (a := 0) (b := s)
    simp only [add_zero] at hint
    rw [← hint] at hi
    dsimp only [ξ]
    convert hi using 2
    congr 1
    apply intervalIntegral.integral_congr
    intro u _
    ring

/-- An exact contrast bound on the original activity pair. Clearance,
target discrepancy and entry bounds are later supplied by the native
joint stop; no Gaussian approximation is made for the nonlinear state. -/
theorem activity_contrast_error (G : PhysicalGlobalData N n T Λ) (i j : Fin N)
    {a H b e : ℝ} (ha : 0 ≤ a) (hH : 0 ≤ H) (hb : 0 ≤ b)
    (hp : ∀ s ∈ Icc (0 : ℝ) H,0<G.x (a+s) i ∧ 0<G.x (a+s) j)
    (ht : ∀ s ∈ Ioc (0 : ℝ) H,|G.target i (a+s)-G.target j (a+s)| ≤ b)
    (hentry : |G.x a i-G.x a j| ≤ e) :
    |G.x (a+H) i-G.x (a+H) j-(activityFilter G a i H-activityFilter G a j H)| ≤
      Real.exp (-G.data.activity.ν*H)*e+b := by
  let ν := G.data.activity.ν
  let μ : ℝ → ℝ := fun _ ↦ ν
  let F := fun s ↦ ν*G.target i (a+s)-ν*G.target j (a+s)
  have hf : IntervalIntegrable F volume 0 H :=
    (activity_target_integrable G i ha hH).sub (activity_target_integrable G j ha hH)
  have hi := forcing_contrast_bound hH G.data.activity.ν_pos.le hb hf (fun s hs ↦ by
    change |ν*G.target i (a+s)-ν*G.target j (a+s)| ≤ ν*b
    rw [← mul_sub,abs_mul,abs_of_pos G.data.activity.ν_pos]
    exact mul_le_mul_of_nonneg_left (ht s hs) G.data.activity.ν_pos.le)
  have hki (k : Fin N) : IntervalIntegrable
      (fun s ↦ Real.exp (-ν*(H-s))*(ν*G.target k (a+s))) volume 0 H :=
    (activity_target_integrable G k ha hH).continuousOn_mul (by fun_prop)
  have heq : (∫ s in (0 : ℝ)..H,Real.exp (-ν*(H-s))*(ν*G.target i (a+s)))-
      (∫ s in (0 : ℝ)..H,Real.exp (-ν*(H-s))*(ν*G.target j (a+s)))=
      ∫ s in (0 : ℝ)..H,doseKernel μ H s*F s := by
    rw [← intervalIntegral.integral_sub (hki i) (hki j)]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [doseKernel,μ,intervalIntegral.integral_const,sub_zero,smul_eq_mul,F]
    ring_nf
  have ei := activity_filter_equation G i ha hH (fun s hs ↦ (hp s hs).1)
  have ej := activity_filter_equation G j ha hH (fun s hs ↦ (hp s hs).2)
  have he : G.x (a+H) i-G.x (a+H) j-(activityFilter G a i H-activityFilter G a j H)=
      Real.exp (-ν*H)*(G.x a i-G.x a j)+∫ s in (0 : ℝ)..H,doseKernel μ H s*F s := by
    dsimp only [ν] at *
    linarith
  rw [he]
  exact (abs_add_le _ _).trans (by
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact add_le_add (mul_le_mul_of_nonneg_left hentry (Real.exp_pos _).le) hi)

end
end MindFormal.A695LogicPaper.PrivatePaper
