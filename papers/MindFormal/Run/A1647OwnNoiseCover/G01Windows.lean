/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1647OwnNoiseCover.G01Records

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A1647OwnNoiseCover.G01

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration A771GlobalWellPosed
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
  {G : EquationGround Ω J} {I : EquationInstance N n T Λ J}
  (S : EquationStart G N n T Λ) (A : InstanceAdmission I)
  (hG : CompletedEquationGround G) (U : ConstructedWorld I G)
  [G.filtration.IsRightContinuous]

local instance : IsProbabilityMeasure G.μ := G.probability

omit [G.filtration.IsRightContinuous] in
private theorem drift_window (k : ℕ) (t : ℝ≥0) (ω : Ω) (ht : t ≤ k) :
    driftPath (drift S A hG U k) k t ω =
      driftPath (localDrift S A hG U k) k (min t (cutoff S A hG U k ω)) ω := by
  rw [driftPath, driftPath, min_eq_left ht, min_eq_left ((min_le_left _ _).trans ht)]
  have he : (fun s ↦ drift S A hG U k (s, ω)) = (Iic (cutoff S A hG U k ω)).indicator
      (fun s ↦ localDrift S A hG U k (s, ω)) := by
    funext s
    change (stoppedSet S A hG U k).indicator (localDrift S A hG U k) (s, ω) = _
    have hm : (s, ω) ∈ stoppedSet S A hG U k ↔ s ≤ cutoff S A hG U k ω :=
      WithTop.coe_le_coe
    by_cases h : s ≤ cutoff S A hG U k ω
    · rw [indicator_of_mem (hm.mpr h), indicator_of_mem (show s ∈ Iic _ from h)]
    · rw [indicator_of_notMem (hm.not.mpr h), indicator_of_notMem (show s ∉ Iic _ from h)]
  rw [he, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic]

private theorem path_window (k : ℕ) :
    ∀ᵐ ω ∂G.μ, ∀ t : ℝ≥0, t ≤ k →
      path S A hG U (min t (cutoff S A hG U k ω)) ω =
        path S A hG U 0 ω + driftPath (drift S A hG U k) k t ω +
          push S A hG U (min t (cutoff S A hG U k ω)) ω +
            fun c ↦ rowCont (basis G) k (row S A hG U k c) t ω := by
  have hs := ae_all_iff.mpr fun c : CoordinateIndex (Fin N) n T Λ ↦
    rowCont_stopSet (basis G) k (wholeRow S A hG U k c) (cutoff_stopping S A hG U k)
  have hf := ae_all_iff.mpr fun c : CoordinateIndex (Fin N) n T Λ ↦
    rowCont_finite (basis G) k (wholeRow S A hG U k c)
  filter_upwards [path_initial S A hG U, push_local S A hG U, hs, hf]
    with ω h0 hp hs hf t ht
  let u := min t (cutoff S A hG U k ω)
  have hi : (fun c ↦ rowCont (basis G) k (row S A hG U k c) t ω) =
      fun c ↦ itoVecCont G.brownian k (wholeRow S A hG U k c) u ω := by
    funext c
    refine (hs c t).trans ?_
    have he : (min (t : WithTop ℝ≥0) (cutoff S A hG U k ω : WithTop ℝ≥0)).untopA =
        u := by rw [← WithTop.coe_min]; rfl
    change rowCont (basis G) k (wholeRow S A hG U k c)
      (min (t : WithTop ℝ≥0) (cutoff S A hG U k ω : WithTop ℝ≥0)).untopA ω = _
    rw [he]
    exact hf c u
  rw [h0, drift_window S A hG U k t ω ht, hp k u (min_le_right _ _), hi]
  change path S A hG U u ω = initial S ω + driftPath (localDrift S A hG U k) k u ω +
    (path S A hG U u ω - (initial S ω + driftPath (localDrift S A hG U k) k u ω +
      (fun c ↦ itoVecCont G.brownian k (wholeRow S A hG U k c) u ω))) +
    (fun c ↦ itoVecCont G.brownian k (wholeRow S A hG U k c) u ω)
  abel

/-- The stopped equation is the G01 path equation in all original
coordinates, on its actual diagonal level exit. -/
def window (k : ℕ) : (observed S A hG U).EquationWindow (basis G) k where
  time := cutoff S A hG U k
  stopping := cutoff_stopping S A hG U k
  time_le := cutoff_le S A hG U k
  drift _ := drift S A hG U k
  drift_predictable _ := drift_predictable S A hG U k
  drift_square _ := drift_square S A hG U k
  rows _ := row S A hG U k
  drift_native := by
    filter_upwards [stopped_coefficients_native S A hG U k] with ω he
    filter_upwards [he] with s h a
    rw [rawMode_eq]
    exact h.1
  rows_native := by
    filter_upwards [stopped_coefficients_native S A hG U k] with ω he
    filter_upwards [he] with s h a c j
    rw [rawMode_eq]
    exact h.2 c j
  equation := (path_window S A hG U k).mono fun _ h _ ↦ h

def equations : (observed S A hG U).NativeEquations (basis G) :=
  ⟨window S A hG U, coverage S A hG U⟩

end
end MindFormal.A1647OwnNoiseCover.G01
