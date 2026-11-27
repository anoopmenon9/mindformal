/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.A1553NativeStopping.CutIntegral
import MindFormal.Run.A716RecallConsumers.TimeShiftWindow
import MindFormal.Run.A716RecallConsumers.TimeExtendWindow
import MindFormal.Run.A699Shared.CutNativeClocks
import MindFormal.Tools.A771GlobalWellPosed.Localization

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Translate the complete native windows to elapsed time at a bounded stopping cut, preserving
the actual path, full original stochastic rows and the clock data furnished by `cutObserved`. -/

namespace MindFormal.A1553NativeStopping
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration A699Shared
open MathFin.ItoIntegralL2 (timeMeasure)
open A716RecallConsumers (driftPath_shift elapsed_time_ae elapsed_stopped_increment)
open A716RecallConsumers.ObservedContinuation.EquationWindow (extendedWindow)
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {r : ObservedContinuation μ ℱ A N n V Λ J} {τ : Ω → ℝ≥0}
  (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) {T H : ℝ≥0}
  (w : r.EquationWindow hB T) (hbound : ∀ ω, τ ω + H ≤ T)

/-- The elapsed end of the available original equation window, truncated at its new horizon. -/
def windowEnd (τ : Ω → ℝ≥0) (ω : Ω) : ℝ≥0 := min H (w.time ω - τ ω)

omit [Fintype J] in
private theorem windowEnd_stopping : IsStoppingTime (cutFiltration hτ)
    (fun ω ↦ (windowEnd (H := H) w τ ω : WithTop ℝ≥0)) := by
  have hs : IsStoppingTime (cutFiltration hτ)
      (fun ω ↦ ((w.time ω - τ ω : ℝ≥0) : WithTop ℝ≥0)) := by
    intro t
    have hm := (w.stopping.min (cut_add_stopping hτ t)).measurableSpace_mono
      (cut_add_stopping hτ t) (fun ω ↦ min_le_right _ _)
    have hk' := w.stopping.measurableSet_stopping_time_le_min (cut_add_stopping hτ t)
    apply hm _
    convert hk' using 1
    ext ω
    simp only [mem_ofPred_eq, WithTop.coe_le_coe, tsub_le_iff_right, add_comm]
  have hc : IsStoppingTime (cutFiltration hτ) (fun _ ↦ (H : WithTop ℝ≥0)) :=
    isStoppingTime_const (cutFiltration hτ) H
  simpa only [windowEnd, WithTop.coe_min] using hc.min hs

omit [Fintype J] in
private theorem windowEnd_iff {t : ℝ≥0} (ht : t ∈ Ioc 0 H) (ω : Ω) :
    t ≤ windowEnd (H := H) w τ ω ↔ τ ω + t ≤ w.time ω := by
  unfold windowEnd
  rw [le_min_iff, and_iff_right ht.2]
  by_cases hs : τ ω ≤ w.time ω
  · simpa only [add_comm] using (le_tsub_iff_right hs : t ≤ w.time ω - τ ω ↔ _)
  · rw [tsub_eq_zero_of_le (le_of_not_ge hs)]
    exact iff_of_false (not_le_of_gt ht.1) (fun h ↦ hs (le_self_add.trans h))

include hbound in
omit [Fintype J] in
private theorem cut_drift_native :
    ∀ᵐ ω ∂μ, ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 H)), ∀ a,
      w.drift a (calendarPoint τ (t, ω)) = if t ≤ windowEnd (H := H) w τ ω then
        assembledDrift ((cutObserved r hτ).member a).drift ((cutObserved r hτ).input t ω a)
          ((cutObserved r hτ).rawMode t ω a) ((cutObserved r hτ).path a t ω) else 0 := by
  filter_upwards [w.drift_native] with ω hn
  filter_upwards [elapsed_time_ae (hbound ω) hn, ae_restrict_mem measurableSet_Ioc] with t he ht a
  change w.drift a (τ ω + t, ω) = _
  rw [he, cut_rawMode]
  simp only [windowEnd_iff (τ := τ) w ht ω]
  rfl

set_option linter.unusedFintypeInType false in
include hbound in
private theorem cut_rows_native :
    ∀ᵐ ω ∂μ, ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 H)), ∀ a i j,
      shiftedScalar hτ hbound (w.rows a i j) (t, ω) = if t ≤ windowEnd (H := H) w τ ω then
        ((cutObserved r hτ).member a).amplitude
          ((cutObserved r hτ).path a t ω, (cutObserved r hτ).input t ω a,
            (cutObserved r hτ).rawMode t ω a) i j else 0 := by
  have hc a i j := A771GlobalWellPosed.ae_section_eq_of_ae_eq
    (Lp.stronglyMeasurable (shiftedScalar hτ hbound (w.rows a i j)))
    ((Lp.stronglyMeasurable (w.rows a i j)).comp_measurable (calendarPoint_predictable hτ))
    (shiftedScalar_ae hτ hbound (w.rows a i j))
  filter_upwards [w.rows_native, ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦
    ae_all_iff.mpr fun j ↦ hc a i j] with ω hn hh
  filter_upwards [elapsed_time_ae (hbound ω) hn, ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦
    ae_all_iff.mpr fun j ↦ hh a i j, ae_restrict_mem measurableSet_Ioc] with t he hc ht a i j
  rw [hc a i j]
  change w.rows a i j (τ ω + t, ω) = _
  rw [he, cut_rawMode]
  simp only [windowEnd_iff (τ := τ) w ht ω]
  rfl

include hbound in
private theorem cut_equation :
    ∀ᵐ ω ∂μ, ∀ a (t : ℝ≥0), t ≤ H →
      (cutObserved r hτ).path a (min t (windowEnd (H := H) w τ ω)) ω =
        (cutObserved r hτ).path a 0 ω + driftPath (w.drift a ∘ calendarPoint τ) H t ω +
          (cutObserved r hτ).push a (min t (windowEnd (H := H) w τ ω)) ω +
          fun i ↦ rowCont (cut_brownian_ground hB hτ) H
            (shiftedRow hτ hbound (w.rows a i)) t ω := by
  have hr := ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦ rowCont_shifted hτ hB hbound (w.rows a i)
  have hi := ae_all_iff.mpr fun a ↦ ae_integrableOn_section
    ((w.drift_square a).integrable one_le_two)
  filter_upwards [w.equation, hi, hr] with ω he hi hr a t ht
  have hsT : τ ω ≤ T := le_self_add.trans (hbound ω)
  have htT : τ ω + t ≤ T := (add_le_add le_rfl ht).trans (hbound ω)
  have h1 := he a (τ ω + t) htT
  have h0 := he a (τ ω) hsT
  have hstate := elapsed_stopped_increment (fun v ↦ r.path a v ω) (τ ω) H (w.time ω) ht
  have hpush := elapsed_stopped_increment (fun v ↦ r.push a v ω) (τ ω) H (w.time ω) ht
  have hp (v : ℝ≥0) : (cutObserved r hτ).path a v ω = r.path a (τ ω + v) ω := rfl
  have hk (v : ℝ≥0) : (cutObserved r hτ).push a v ω =
      r.push a (τ ω + v) ω - r.push a (τ ω) ω := rfl
  simp only [hp, hk, add_zero]
  have hd : driftPath (w.drift a ∘ calendarPoint τ) H t ω =
      driftPath (w.drift a) T (τ ω + t) ω - driftPath (w.drift a) T (τ ω) ω :=
    driftPath_shift (hbound ω) (w.drift a) ω (hi a) ht
  rw [hd]
  ext i
  have h1i := congrFun h1 i
  have h0i := congrFun h0 i
  have hsi := congrFun hstate i
  have hpi := congrFun hpush i
  simp only [Pi.add_apply, Pi.sub_apply] at h1i h0i hsi hpi ⊢
  rw [hr a i t, min_eq_left ht]
  change r.path a (τ ω + min t (min H (w.time ω - τ ω))) ω i = _
  unfold windowEnd
  linarith

/-- The elapsed window on the same samples and the elapsed original Brownian filtration. -/
def cutWindow : (cutObserved r hτ).EquationWindow (cut_brownian_ground hB hτ) H where
  time := windowEnd w τ
  stopping := windowEnd_stopping hτ w
  time_le _ := min_le_left ..
  drift a := w.drift a ∘ calendarPoint τ
  drift_predictable a := (w.drift_predictable a).comp_measurable (calendarPoint_predictable hτ)
  drift_square a := by
    let P := predMeasure (cutFiltration hτ) μ H
    have hp : @MeasurePreserving _ _ (cutFiltration hτ).predictable ℱ.predictable
        (calendarPoint τ) P (shiftedMeasure hτ H) :=
      @MeasurePreserving.mk _ _ (cutFiltration hτ).predictable ℱ.predictable
        (calendarPoint τ) P (shiftedMeasure hτ H) (calendarPoint_predictable hτ) rfl
    exact ((w.drift_square a).mono_measure (shiftedMeasure_le hτ hbound)).comp_measurePreserving hp
  rows a i := shiftedRow hτ hbound (w.rows a i)
  drift_native := cut_drift_native hτ w hbound
  rows_native := by simpa only [shiftedRow_apply] using cut_rows_native hτ w hbound
  equation := cut_equation hτ w hbound

/-- A bounded cut of a complete native run has an exhaustive sequence of elapsed windows. -/
def cutEquations (E : r.NativeEquations hB) (K : ℝ≥0) (hK : ∀ ω, τ ω ≤ K) :
    (cutObserved r hτ).NativeEquations (cut_brownian_ground hB hτ) where
  window k := cutWindow hτ (extendedWindow (E.window k) (show (k : ℝ≥0) ≤ K + k from le_add_self))
    (fun ω ↦ add_le_add (hK ω) le_rfl)
  coverage := by
    filter_upwards [E.coverage] with ω h t
    obtain ⟨k, hk⟩ := h (τ ω + t)
    refine ⟨k, le_min ?_ ?_⟩
    · exact (le_add_self : t ≤ τ ω + t).trans (hk.trans ((E.window k).time_le ω))
    · exact (le_tsub_iff_right (le_self_add.trans hk)).2 (by simpa only [add_comm] using hk)

end
end MindFormal.A1553NativeStopping
