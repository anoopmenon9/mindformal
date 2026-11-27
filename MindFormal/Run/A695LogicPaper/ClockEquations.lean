import MindFormal.Run.A695LogicPaper.ClockWindows
import MindFormal.Run.A695LogicPaper.ClockMode
import MindFormal.Run.A695LogicPaper.ClockDrift
import MindFormal.Tools.A695LogicPaper.ClockRows
import MindFormal.Tools.A695LogicPaper.ClockVector

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.ClockTransport
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal
open MathFin.ItoIntegralL2 (timeMeasure)

private theorem clock_min (γ s t : ℝ≥0) : γ*min s t=min (γ*s) (γ*t) := by
  rcases le_total s t with h | h
  · rw [min_eq_left h,min_eq_left (mul_le_mul_of_nonneg_left h γ.2)]
  · rw [min_eq_right h,min_eq_right (mul_le_mul_of_nonneg_left h γ.2)]

private theorem clock_min_div (γ : ℝ≥0) (hγ : 0 < γ) (s t : ℝ≥0) :
    γ*min s (t/γ)=min (γ*s) t := by rw [clock_min,mul_div_cancel₀ _ hγ.ne']

private theorem time_quasi (γ : ℝ≥0) (hγ : 0 < γ) (T : ℝ≥0) :
    Measure.QuasiMeasurePreserving (fun t : ℝ≥0 ↦ γ*t)
      (timeMeasure.restrict (Ioc 0 T)) (timeMeasure.restrict (Ioc 0 (γ*T))) :=
  ⟨by fun_prop,Measure.absolutelyContinuous_of_le_smul
    (le_of_eq (PhysicalClock.time_map γ hγ T))⟩

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- Every actual original-source stopped equation survives a deterministic
physical clock, with its stopping time and local L2 representatives. -/
def window (r : ObservedContinuation μ ℱ A N n V Λ J) (γ : ℝ≥0) (hγ : 0 < γ)
    {H : ℝ≥0} (w : r.EquationWindow hB (γ * H)) :
    (observed r γ hγ).EquationWindow (PhysicalClock.brownian hB γ hγ) H where
  time ω := w.time ω/γ
  stopping := PhysicalClock.finite_stopping γ hγ w.stopping
  time_le ω := (div_le_iff₀ hγ).mpr (by simpa only [mul_comm] using w.time_le ω)
  drift a z := (γ:ℝ) • w.drift a (PhysicalClock.calendar γ z)
  drift_predictable a := ((w.drift_predictable a).comp_measurable
    (PhysicalClock.calendar_predictable ℱ γ hγ)).const_smul (γ:ℝ)
  drift_square a := PhysicalClock.memLp_clock ℱ μ γ hγ H (w.drift_square a)
  rows a i := PhysicalClock.pullRow γ hγ H (w.rows a i)
  drift_native := by
    filter_upwards [w.drift_native] with ω hn
    filter_upwards [(time_quasi γ hγ H).ae hn] with t ht a
    change (γ:ℝ) • w.drift a (γ*t,ω)=_
    rw [ht a]
    have hc : γ*t ≤ w.time ω ↔ t ≤ w.time ω/γ := by
      rw [le_div_iff₀ hγ,mul_comm t γ]
    by_cases hs : t ≤ w.time ω/γ
    · simp only [hc,hs,ite_true]
      rw [mode]
      exact (drift (r.member a) γ hγ _ _ _).symm
    · simp only [hc,hs,ite_false,smul_zero]
  rows_native := by
    have hc := ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦
      PhysicalClock.pullRow_sections γ hγ H (w.rows a i)
    filter_upwards [w.rows_native,hc] with ω hn hc
    have hc' := ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦ hc a i
    filter_upwards [(time_quasi γ hγ H).ae hn,hc'] with t ht hc a i j
    rw [hc a i j,ht a i j]
    have he : γ*t ≤ w.time ω ↔ t ≤ w.time ω/γ := by
      rw [le_div_iff₀ hγ,mul_comm t γ]
    by_cases hs : t ≤ w.time ω/γ
    · simp only [he,hs,ite_true]
      rw [mode]
      rfl
    · simp only [he,hs,ite_false,mul_zero]
  equation := by
    have hc := ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦
      PhysicalClock.rowCont_clock hB γ hγ H (w.rows a i)
    filter_upwards [w.equation,hc] with ω he hc a t ht
    have hd : driftPath (fun z ↦ (γ:ℝ) • w.drift a (PhysicalClock.calendar γ z)) H t ω=
        driftPath (w.drift a) (γ*H) (γ*t) ω := by
      unfold driftPath
      rw [← clock_min]
      exact PhysicalClock.integral_clock γ hγ (min t H)
        (((w.drift_predictable a).mono ℱ.predictable_le_prod).comp_measurable
          (measurable_id.prodMk measurable_const))
    change r.path a (γ*min t (w.time ω/γ)) ω=
      r.path a (γ*0) ω+
        driftPath (fun z ↦ (γ:ℝ) • w.drift a (PhysicalClock.calendar γ z)) H t ω+
        r.push a (γ*min t (w.time ω/γ)) ω+_
    simp only [clock_min_div γ hγ,mul_zero]
    rw [he a (γ*t) (mul_le_mul_of_nonneg_left ht γ.2),hd]
    congr 1
    funext i
    exact (hc a i t).symm

/-- Horizon changes are only changes of stopped representatives. The
same countable family still exhausts every finite physical time. -/
def equations (r : ObservedContinuation μ ℱ A N n V Λ J) (γ : ℝ≥0) (hγ : 0 < γ)
    (E : r.NativeEquations hB) :
    (observed r γ hγ).NativeEquations (PhysicalClock.brownian hB γ hγ) where
  window k := window r γ hγ (rewindow r (γ*k) (E.window k))
  coverage := by
    filter_upwards [E.coverage] with ω h T
    obtain ⟨k,hk⟩ := h (max T (γ*T))
    have hTk : T ≤ (k:ℝ≥0) := (le_max_left T (γ*T)).trans (hk.trans ((E.window k).time_le ω))
    refine ⟨k,?_⟩
    change T ≤ (rewindow r (γ*k) (E.window k)).time ω/γ
    rw [rewindow_time]
    apply (le_div_iff₀ hγ).mpr
    rw [mul_comm T γ]
    exact le_min (mul_le_mul_of_nonneg_left hTk γ.2) ((le_max_right T (γ*T)).trans hk)

end
end MindFormal.A695LogicPaper.ClockTransport
