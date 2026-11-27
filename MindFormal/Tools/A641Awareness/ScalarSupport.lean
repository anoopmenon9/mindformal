import MindFormal.Tools.ScalarOU
import Mathlib.MeasureTheory.Measure.Continuity

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal

def curveControl {H : ℝ} (hH : 0≤H) (ν : ℝ)
    (x : C(HorizonTime H,ℝ)) (s : ℝ) : ℝ :=
  x.IccExtend hH s-x ⟨0,le_rfl,hH⟩+
    ∫ t in (0:ℝ)..s,ν*x.IccExtend hH t

theorem curveControl_continuous {H : ℝ} (hH : 0≤H) (ν : ℝ)
    (x : C(HorizonTime H,ℝ)) : Continuous (curveControl hH ν x) := by
  unfold curveControl
  exact ((x.IccExtend hH).continuous.sub continuous_const).add
    (intervalIntegral.continuous_primitive (fun a b ↦
      (continuous_const.mul (x.IccExtend hH).continuous).intervalIntegrable a b) (a:=0))

theorem curveControl_zero {H : ℝ} (hH : 0≤H) (ν : ℝ)
    (x : C(HorizonTime H,ℝ)) : curveControl hH ν x 0=0 := by
  simp [curveControl,show x.IccExtend hH 0=x ⟨0,le_rfl,hH⟩ from
    Set.IccExtend_val hH x ⟨0,le_rfl,hH⟩]

def curveDriver {H : ℝ} (hH : 0≤H) (ν : ℝ) (x : C(HorizonTime H,ℝ)) :
    C(HorizonTime H,ℝ) :=
  ⟨fun s ↦ curveControl hH ν x s,
    (curveControl_continuous hH ν x).comp continuous_subtype_val⟩

theorem curve_dynamics {H : ℝ} (hH : 0≤H) (ν : ℝ)
    (x : C(HorizonTime H,ℝ)) (hx : ∀ s,0≤x s) :
    ScalarDynamics hH x (curveDriver hH ν x)
      (fun s ↦ ν*(0-x.IccExtend hH s)) := by
  have hi : IntervalIntegrable (fun s ↦ ν*(0-x.IccExtend hH s)) volume 0 H :=
    (by fun_prop : Continuous (fun s ↦ ν*(0-x.IccExtend hH s))).intervalIntegrable _ _
  refine ⟨hi,⟨0,by simp,monotone_const,fun _ _ _ _ ↦ rfl,?_⟩,hx⟩
  intro s
  change x s=x ⟨0,le_rfl,hH⟩+_+
    (curveControl hH ν x s-curveControl hH ν x 0)+0
  rw [curveControl_zero]
  have he : (∫ t in (0:ℝ)..(s:ℝ),ν*(0-x.IccExtend hH t))=
      -(∫ t in (0:ℝ)..(s:ℝ),ν*x.IccExtend hH t) := by
    simp only [zero_sub,mul_neg,intervalIntegral.integral_neg]
  rw [he]
  unfold curveControl
  rw [show x.IccExtend hH (s:ℝ)=x s from Set.IccExtend_val hH x s]
  ring

/-- Uniform control of the original centered driver transfers any
nonnegative continuous comparison curve to the reflected scalar solver.
The curve is an analyst control, not a held target or a supplied native path. -/
theorem scalar_curve_close {H : ℝ} (hH : 0≤H) (ν : ℝ≥0)
    (x w : C(HorizonTime H,ℝ)) (hx : ∀ s,0≤x s) {δ : ℝ} (hδ : 0≤δ)
    (hd : ∀ s,|(w s-w ⟨0,le_rfl,hH⟩)-curveControl hH ν x s|≤δ) :
    ∀ s,|scalarOU hH ν 0 (x ⟨0,le_rfl,hH⟩) w s-x s|≤2*δ := by
  let y := scalarOU hH ν 0 (x ⟨0,le_rfl,hH⟩) w
  have hy := scalarOU_dynamics hH ν 0 (hx ⟨0,le_rfl,hH⟩) w
  have he := curve_dynamics hH (ν:ℝ) x hx
  have hy0 : y ⟨0,le_rfl,hH⟩=x ⟨0,le_rfl,hH⟩ :=
    scalarOU_initial hH ν 0 (hx _) w
  intro s
  have h₁ := scalar_dissipative_comparison hH y x w (curveDriver hH ν x) _ _ hy he s hδ
    (by rw [hy0];linarith)
    (fun t _ ↦ by
      simpa only [curveDriver,ContinuousMap.coe_mk,curveControl_zero,sub_zero] using hd t)
    (by
      intro t _ ht
      change (ν:ℝ)*(0-y.IccExtend hH t)≤(ν:ℝ)*(0-x.IccExtend hH t)
      rw [show y.IccExtend hH t=y t from Set.IccExtend_val hH y t,
        show x.IccExtend hH t=x t from Set.IccExtend_val hH x t]
      exact mul_le_mul_of_nonneg_left (by linarith) ν.coe_nonneg)
  have h₂ := scalar_dissipative_comparison hH x y (curveDriver hH ν x) w _ _ he hy s hδ
    (by rw [hy0];linarith)
    (fun t _ ↦ by
      simpa only [curveDriver,ContinuousMap.coe_mk,curveControl_zero,sub_zero,abs_sub_comm]
        using hd t)
    (by
      intro t _ ht
      change (ν:ℝ)*(0-x.IccExtend hH t)≤(ν:ℝ)*(0-y.IccExtend hH t)
      rw [show x.IccExtend hH t=x t from Set.IccExtend_val hH x t,
        show y.IccExtend hH t=y t from Set.IccExtend_val hH y t]
      exact mul_le_mul_of_nonneg_left (by linarith) ν.coe_nonneg)
  exact abs_le.mpr ⟨by linarith,h₁⟩

/-- Finite-measure exhaustion needs no moment hypothesis. -/
theorem exists_exhaustion_mass {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (s : ℕ → Set Ω) (hs : Monotone s)
    (hu : μ (⋃ n,s n)=1) {p : ℝ} (hp : p<1) : ∃ n,p<μ.real (s n) := by
  have ht := tendsto_measure_iUnion_atTop (μ:=μ) hs
  rw [hu] at ht
  have hr : Tendsto (fun n ↦ μ.real (s n)) atTop (𝓝 (1:ℝ)) := by
    convert (ENNReal.tendsto_toReal (by simp : (1:ℝ≥0∞)≠∞)).comp ht using 1
    · rfl
    · simp
  exact (hr.eventually (eventually_gt_nhds hp)).exists

end
end MindFormal.A641Awareness
