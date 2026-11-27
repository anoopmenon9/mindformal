/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Run.A716RecallConsumers.Coefficients
import MindFormal.Tools.A699Shared.CalibratedRegularity

/-! Admissibility of calibration at the complete native rectified pool. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators
open A699Shared

variable {C V Λ : Type*} {n : ℕ} [Fintype C] [Fintype V] [Fintype Λ]

theorem rectified_pool_lipschitz {σ g : ℝ} (hσ : 0 < σ) (i : C) :
    LipschitzWith ⟨(1 / σ) * Fintype.card C, by positivity⟩
      (fun y : C → ℝ ↦ normalizedTarget σ g (fun j ↦ max (y j) 0) i) := by
  apply LipschitzWith.of_dist_le_mul
  intro y z
  rw [Real.dist_eq]
  apply (normalizedTarget_lipschitz hσ _ _ (fun _ ↦ le_max_right _ _)
    (fun _ ↦ le_max_right _ _) i).trans
  have hb : ∀ j : C, |max (y j) 0 - max (z j) 0| ≤ dist y z := by
    intro j
    exact (abs_max_sub_max_le_abs _ _ 0).trans
      (by simpa only [dist_eq_norm, Real.norm_eq_abs, Pi.sub_apply] using
        norm_le_pi_norm (y - z) j)
  calc
    (1 / σ) * ∑ j, |max (y j) 0 - max (z j) 0| ≤
        (1 / σ) * ∑ _j : C, dist y z := by gcongr; exact hb _
    _ = ((1 / σ) * Fintype.card C) * dist y z := by simp; ring

namespace RecallCoefficients
variable {d : MindDriftData C n V Λ} (P : RecallCoefficients d)

def fullRaw (e : C → ℝ) (s : MindState C n V Λ) (i : C) : ℝ :=
  e i + P.residueConstant + (∑ l, P.residueWeight l * mindTrace s i l) +
    ∑ j, mindRelation s i j * mindActivity s j

def fullTarget (e : C → ℝ) (s : MindState C n V Λ) (i : C) : ℝ :=
  normalizedTarget d.activity.σ d.activity.g (fun j ↦ max (P.fullRaw e s j) 0) i

theorem fullRaw_smooth (e : C → ℝ) : ContDiff ℝ 1 (fun s ↦ P.fullRaw e s) := by
  unfold fullRaw mindTrace mindRelation mindActivity
  fun_prop

theorem fullTarget_local (e : C → ℝ) (i : C) :
    LocallyLipschitz (fun s ↦ P.fullTarget e s i) :=
  (rectified_pool_lipschitz d.activity.σ_pos i).locallyLipschitz.comp
    (P.fullRaw_smooth e).locallyLipschitz

omit [Fintype V] in
theorem fullTarget_eq (e : C → ℝ) (s : MindState C n V Λ)
    (rectify : ∀ z, d.transform.ψ z = max z 0) (i : C) :
    normalizedTarget d.activity.σ d.activity.g (assembledInputs d e 0 s) i =
      P.fullTarget e s i := by
  congr 1
  funext j
  simp only [assembledInputs, rawInput, P.drive, P.residue, Pi.zero_apply,
    add_zero, rectify, fullRaw]
  congr 1
  ring

theorem full_loading_local (e : C → ℝ) (i : C) {χ α : ℝ}
    (hα : 0 ≤ α) (hχ : Real.sqrt (2 * d.activity.ν) * α < χ) :
    LocallyLipschitz (fun s : MindState C n V Λ ↦
      calibratedAmplitudeExtension d.activity.ν χ α
        (P.fullTarget e s i, mindActivity s i)) := by
  apply calibrated_loading_local (P.fullTarget_local e i)
    (show LocallyLipschitz (fun s : MindState C n V Λ ↦ mindActivity s i) from
      (by unfold mindActivity; exact (contDiff_apply ℝ ℝ _).locallyLipschitz))
    d.activity.ν_pos.le hα hχ

omit [Fintype V] in
theorem full_loading_bounds (e : C → ℝ) (s : MindState C n V Λ) (i : C)
    {χ α : ℝ} (hα : 0 ≤ α) (hχ : Real.sqrt (2 * d.activity.ν) * α < χ)
    (hx : 0 ≤ mindActivity s i) :
    0 < Real.sqrt (χ ^ 2 - 2 * d.activity.ν * α ^ 2) ∧
      Real.sqrt (χ ^ 2 - 2 * d.activity.ν * α ^ 2) ≤
        calibratedAmplitude d.activity.ν χ α (P.fullTarget e s i) (mindActivity s i) ∧
      calibratedAmplitude d.activity.ν χ α (P.fullTarget e s i) (mindActivity s i) ≤
        Real.sqrt (χ ^ 2 + 4 * d.activity.ν * (1 - d.activity.g) * α) := by
  have ht := normalizedTarget_bounds d.activity.σ d.activity.g
    (fun j ↦ max (P.fullRaw e s j) 0) i d.activity.σ_pos d.activity.g_pos
    d.activity.g_lt_one (fun _ ↦ le_max_right _ _)
  exact calibrated_amplitude_bounds d.activity.ν_pos.le hα hχ ht.1 ht.2.le hx

end RecallCoefficients
end
end MindFormal.A716RecallConsumers
