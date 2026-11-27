/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Tools.A716RecallConsumers.TimeExtend
import MindFormal.Run.GroupsWorld.CompleteNative

/-! A finite native window may be padded with zero coefficients. Its
original stopping time and equation are unchanged. No nesting is assumed. -/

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
  {r : ObservedContinuation μ ℱ A N n V Λ J} {S T : ℝ≥0}

omit mΩ [Finite J] in
theorem driftPath_extend {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hST : S ≤ T) (f : ℝ≥0 × Ω → F) (t : ℝ≥0) (ω : Ω) :
    driftPath ((cutSet S).indicator f) T t ω = driftPath f S t ω := by
  have hf : (fun u ↦ (cutSet S).indicator f (u, ω)) =
      (Ioc 0 S).indicator (fun u ↦ f (u, ω)) := by
    funext u
    simp only [cutSet, indicator_apply, mem_prod, mem_univ, and_true]
  simp only [driftPath, hf]
  rw [setIntegral_indicator measurableSet_Ioc]
  have hset : Ioc (0 : ℝ≥0) (min t T) ∩ Ioc 0 S = Ioc 0 (min t S) := by
    ext u
    simp only [mem_inter_iff, mem_Ioc, le_min_iff]
    constructor
    · rintro ⟨⟨hu, hut, _⟩, _, hus⟩
      exact ⟨hu, hut, hus⟩
    · rintro ⟨hu, hut, hus⟩
      exact ⟨⟨hu, hut, hus.trans hST⟩, hu, hus⟩
  rw [hset]

namespace ObservedContinuation.EquationWindow

omit [Finite J] in
theorem extend_drift_native (w : r.EquationWindow hB S) :
    ∀ᵐ ω ∂μ, ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 T)), ∀ a,
      (cutSet S).indicator (w.drift a) (t, ω) = if t ≤ w.time ω then
        assembledDrift (r.member a).drift (r.input t ω a) (r.rawMode t ω a)
          (r.path a t ω) else 0 := by
  filter_upwards [w.drift_native] with ω hn
  have hh := (ae_restrict_iff' measurableSet_Ioc).1 hn
  filter_upwards [ae_restrict_of_ae hh, ae_restrict_mem measurableSet_Ioc] with t he ht a
  by_cases hs : t ≤ S
  · rw [indicator_of_mem (show (t, ω) ∈ cutSet S from ⟨⟨ht.1, hs⟩, mem_univ _⟩)]
    exact he ⟨ht.1, hs⟩ a
  · rw [indicator_of_notMem (fun h ↦ hs h.1.2), ite_eq_right (fun h ↦ hs (h.trans (w.time_le ω)))]

theorem extend_rows_native (w : r.EquationWindow hB S) (hST : S ≤ T) :
    ∀ᵐ ω ∂μ, ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 T)), ∀ a i j,
      extendRow hST (w.rows a i) j (t, ω) = if t ≤ w.time ω then
        (r.member a).amplitude (r.path a t ω, r.input t ω a, r.rawMode t ω a) i j else 0 := by
  have hc := ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
    ae_ae_of_ae_predMeasure (ℱ := ℱ)
      ((Lp.stronglyMeasurable (extendScalar hST (w.rows a i j))).measurableSet_eq_fun
        ((Lp.stronglyMeasurable (w.rows a i j)).indicator (measurableSet_cutSet ℱ S)))
      (extendScalar_ae hST (w.rows a i j))
  filter_upwards [w.rows_native, hc] with ω hn hc
  have hh := (ae_restrict_iff' measurableSet_Ioc).1 hn
  filter_upwards [ae_restrict_of_ae hh,
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hc a i),
    ae_restrict_mem measurableSet_Ioc] with t he hc ht a i j
  change extendScalar hST (w.rows a i j) (t, ω) = _
  rw [hc a i j]
  by_cases hs : t ≤ S
  · rw [indicator_of_mem (show (t, ω) ∈ cutSet S from ⟨⟨ht.1, hs⟩, mem_univ _⟩)]
    exact he ⟨ht.1, hs⟩ a i j
  · rw [indicator_of_notMem (fun h ↦ hs h.1.2), ite_eq_right (fun h ↦ hs (h.trans (w.time_le ω)))]

theorem extend_equation (w : r.EquationWindow hB S) (hST : S ≤ T) :
    ∀ᵐ ω ∂μ, ∀ a (t : ℝ≥0), t ≤ T →
      r.path a (min t (w.time ω)) ω = r.path a 0 ω +
        driftPath ((cutSet S).indicator (w.drift a)) T t ω +
        r.push a (min t (w.time ω)) ω + fun i ↦ rowCont hB T
          (extendRow hST (w.rows a i)) t ω := by
  filter_upwards [w.equation,
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦ rowCont_extend hB hST (w.rows a i)]
      with ω he hr a t _
  have hh := he a (min t S) (min_le_right _ _)
  rw [min_assoc, min_eq_right (w.time_le ω)] at hh
  rw [driftPath_extend hST]
  have hd : driftPath (w.drift a) S (min t S) ω = driftPath (w.drift a) S t ω := by
    simp only [driftPath, min_assoc, min_self]
  rw [hd] at hh
  convert hh using 1
  congr 2
  funext i
  rw [hr a i t, ← rowCont_min]

def extendedWindow (w : r.EquationWindow hB S) (hST : S ≤ T) : r.EquationWindow hB T where
  time := w.time
  stopping := w.stopping
  time_le ω := (w.time_le ω).trans hST
  drift a := (cutSet S).indicator (w.drift a)
  drift_predictable a := (w.drift_predictable a).indicator (measurableSet_cutSet ℱ S)
  drift_square a := memLp_extend hST (w.drift_square a)
  rows a i := extendRow hST (w.rows a i)
  drift_native := extend_drift_native w
  rows_native := extend_rows_native w hST
  equation := extend_equation w hST

end ObservedContinuation.EquationWindow
end
end MindFormal.A716RecallConsumers
