/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Run.A716RecallConsumers.TimeShiftObserved
import MindFormal.Tools.A716RecallConsumers.TimeShiftDrift
import MindFormal.Tools.A716RecallConsumers.TimeShiftCoefficients
import MindFormal.Tools.A716RecallConsumers.TimeShiftStopped

/-! Native stopped-window coefficients at deterministic probe entry. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {r : ObservedContinuation μ ℱ A N n V Λ J} {T : ℝ≥0}

namespace ObservedContinuation.EquationWindow

def elapsedStop (w : r.EquationWindow hB T) (s H : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  min H (w.time ω - s)

omit [Finite J] in
theorem elapsedStop_stopping (w : r.EquationWindow hB T) (s H : ℝ≥0) :
    IsStoppingTime (elapsedFiltration ℱ s) (fun ω ↦ (elapsedStop w s H ω : WithTop ℝ≥0)) := by
  have hs : IsStoppingTime (elapsedFiltration ℱ s)
      (fun ω ↦ ((w.time ω - s : ℝ≥0) : WithTop ℝ≥0)) := by
    intro t
    change MeasurableSet[ℱ (s + t)] {ω | ((w.time ω - s : ℝ≥0) : WithTop ℝ≥0) ≤ t}
    convert w.stopping (s + t) using 1
    ext ω
    simp only [mem_ofPred_eq, WithTop.coe_le_coe, tsub_le_iff_right, add_comm]
  simpa only [elapsedStop, WithTop.coe_min] using
    (isStoppingTime_const (elapsedFiltration ℱ s) H).min hs

omit [Finite J] in
theorem elapsedStop_iff (w : r.EquationWindow hB T) {s H t : ℝ≥0}
    (ht : t ∈ Ioc 0 H) (ω : Ω) :
    t ≤ elapsedStop w s H ω ↔ s + t ≤ w.time ω := by
  unfold elapsedStop
  rw [le_min_iff, and_iff_right ht.2]
  by_cases hs : s ≤ w.time ω
  · simpa only [add_comm] using (le_tsub_iff_right hs : t ≤ w.time ω - s ↔ t + s ≤ w.time ω)
  · rw [tsub_eq_zero_of_le (le_of_not_ge hs)]
    have h1 : ¬ t ≤ 0 := not_le_of_gt ht.1
    have h2 : ¬ s + t ≤ w.time ω := fun h ↦ hs (le_self_add.trans h)
    simp only [h1, h2]

omit [Finite J] in
theorem elapsed_drift_native (w : r.EquationWindow hB T)
    {s H : ℝ≥0} (hST : s + H ≤ T) :
    ∀ᵐ ω ∂μ, ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 H)), ∀ a,
      w.drift a (s + t, ω) = if t ≤ elapsedStop w s H ω then
        assembledDrift ((elapsedObserved r s).member a).drift
          ((elapsedObserved r s).input t ω a) ((elapsedObserved r s).rawMode t ω a)
          ((elapsedObserved r s).path a t ω) else 0 := by
  filter_upwards [w.drift_native] with ω hn
  filter_upwards [elapsed_time_ae hST hn, ae_restrict_mem measurableSet_Ioc] with t he ht a
  rw [he, elapsedObserved_member, elapsedObserved_input, elapsedObserved_mode,
    elapsedObserved_path]
  simp only [elapsedStop_iff w ht ω]

theorem elapsed_rows_native (w : r.EquationWindow hB T)
    {s H : ℝ≥0} (hST : s + H ≤ T) :
    ∀ᵐ ω ∂μ, ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 H)), ∀ a i j,
      shiftRow s H (horizonRow hST (w.rows a i)) j (t, ω) =
        if t ≤ elapsedStop w s H ω then
          ((elapsedObserved r s).member a).amplitude
            ((elapsedObserved r s).path a t ω, (elapsedObserved r s).input t ω a,
              (elapsedObserved r s).rawMode t ω a) i j else 0 := by
  have hc := ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
    horizon_shift_sections hST (w.rows a i j)
  filter_upwards [w.rows_native, hc] with ω hn hh
  filter_upwards [elapsed_time_ae hST hn,
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hh a i),
    ae_restrict_mem measurableSet_Ioc] with t he hc ht a i j
  change shiftScalar s H (horizonRestrict hST (w.rows a i j)) (t, ω) = _
  rw [hc a i j, he, elapsedObserved_member, elapsedObserved_path,
    elapsedObserved_input, elapsedObserved_mode]
  simp only [elapsedStop_iff w ht ω]

theorem elapsed_equation (w : r.EquationWindow hB T)
    {s H : ℝ≥0} (hST : s + H ≤ T) :
    ∀ᵐ ω ∂μ, ∀ a (t : ℝ≥0), t ≤ H →
      (elapsedObserved r s).path a (min t (elapsedStop w s H ω)) ω =
        (elapsedObserved r s).path a 0 ω +
          driftPath (w.drift a ∘ elapsedPoint s) H t ω +
          (elapsedObserved r s).push a (min t (elapsedStop w s H ω)) ω +
          fun i ↦ rowCont (elapsed_brownian hB s) H
            (shiftRow s H (horizonRow hST (w.rows a i))) t ω := by
  have hr := ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦
    rowCont_horizon_shift hB hST (w.rows a i)
  have hi := ae_all_iff.mpr fun a ↦ ae_integrableOn_section
    ((w.drift_square a).integrable one_le_two)
  filter_upwards [w.equation, hr, hi] with ω he hr hi a t ht
  have hsT : s ≤ T := (le_self_add : s ≤ s + H).trans hST
  have htT : s + t ≤ T := (add_le_add le_rfl ht).trans hST
  have h1 := he a (s + t) htT
  have h0 := he a s hsT
  have hstate := elapsed_stopped_increment (fun v ↦ r.path a v ω) s H (w.time ω) ht
  have hpush := elapsed_stopped_increment (fun v ↦ r.push a v ω) s H (w.time ω) ht
  simp only [elapsedObserved_path, elapsedObserved_push, add_zero]
  rw [driftPath_shift hST (w.drift a) ω (hi a) ht]
  ext i
  have h1i := congrFun h1 i
  have h0i := congrFun h0 i
  have hsi := congrFun hstate i
  have hpi := congrFun hpush i
  simp only [Pi.add_apply, Pi.sub_apply] at h1i h0i hsi hpi ⊢
  rw [hr a i t ht]
  change r.path a (s + min t (min H (w.time ω - s))) ω i = _
  unfold elapsedStop
  linarith

def elapsedWindow (w : r.EquationWindow hB T)
    {s H : ℝ≥0} (hST : s + H ≤ T) :
    (elapsedObserved r s).EquationWindow (elapsed_brownian hB s) H where
  time := elapsedStop w s H
  stopping := elapsedStop_stopping w s H
  time_le _ := min_le_left _ _
  drift a := w.drift a ∘ elapsedPoint s
  drift_predictable a := (w.drift_predictable a).comp_measurable (elapsedPoint_predictable ℱ s)
  drift_square a := elapsed_memLp hST (w.drift_square a)
  rows a i := shiftRow s H (horizonRow hST (w.rows a i))
  drift_native := elapsed_drift_native w hST
  rows_native := elapsed_rows_native w hST
  equation := elapsed_equation w hST

end ObservedContinuation.EquationWindow
end
end MindFormal.A716RecallConsumers
