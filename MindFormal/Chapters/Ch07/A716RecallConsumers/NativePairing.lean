/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Chapters.Ch07.A716RecallConsumers.SettledCorner
import MindFormal.Chapters.Ch07.A699Shared.PairingCalibrated

/-! The scalar coefficients and pool are instantiated from the admitted native comparison. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
open A699Shared

variable {N n : ℕ} {V Λ J : Type*} [Fintype V] [Fintype Λ] [Fintype J]
  {I : EquationInstance N n V Λ J}

def instancePair (A : InstanceAdmission I) {M : ℝ} (gain : ∀ z, I.gain z = M)
    (P : PairingSchedule) (l : Λ) : PairCoefficients where
  lam := I.rate l
  pred := 2 * M * (1 - I.β) * P.x
  bind := M * I.β * P.x
  incoming := M * ((1 - I.β) * P.e + I.β * P.x)
  x := P.x
  L := P.L
  lam_pos := A.rate_positive l
  pred_pos := by
    have hM : 0 < M := by rw [← gain 0]; exact A.gain_positive 0 le_rfl
    have hb : 0 < 1 - I.β := sub_pos.mpr A.binding_lt_one
    have hx := P.x_pos
    positivity
  bind_pos := by
    have hM : 0 < M := by rw [← gain 0]; exact A.gain_positive 0 le_rfl
    exact mul_pos (mul_pos hM A.binding_positive) P.x_pos
  incoming_pos := by
    have hM : 0 < M := by rw [← gain 0]; exact A.gain_positive 0 le_rfl
    exact mul_pos hM (add_pos (mul_pos (sub_pos.mpr A.binding_lt_one) P.e_pos)
      (mul_pos A.binding_positive P.x_pos))
  x_pos := P.x_pos
  L_pos := P.L_pos

def instanceProbe (A : InstanceAdmission I) {c i : Fin N} {P : PairingSchedule}
    (C : PairingComparison I c i P) {M γR xh : ℝ} (gain : ∀ z, I.gain z = M)
    (l : Λ) (hγ : 0 ≤ γR) (hzlo : 1 / 2 ≤ xh + I.activity.g)
    (hzhi : xh + I.activity.g < 1 - I.activity.g) : PairProbe where
  pair := instancePair A gain P l
  σ := I.activity.σ
  g := I.activity.g
  held := xh
  residue := γR
  brought := ∑ j ∈ (Finset.univ.erase c).erase i, mindRelation (C.path 0) j c
  σ_pos := I.activity.σ_pos
  g_pos := I.activity.g_pos
  g_lt_half := by linarith [hzlo, hzhi]
  cue_lower := hzlo
  cue_upper := hzhi
  residue_nonneg := hγ
  brought_nonneg := by
    apply Finset.sum_nonneg
    intro j hj
    have hj' := Finset.mem_erase.mp hj
    have hjc := (Finset.mem_erase.mp hj'.2).1
    exact C.brought_nonneg j hjc hj'.1

theorem native_pairing_probability (A : InstanceAdmission I) {c i : Fin N} (hci : c ≠ i)
    {P : PairingSchedule} (C : PairingComparison I c i P) {M γR xh : ℝ} {l : Λ}
    (gain : ∀ z, I.gain z = M) (drive : ∀ u q v, I.drive u q v = u + q)
    (presence : ∀ r, I.presence r = r l) (residue : ∀ r, I.residue r = γR * r l)
    (hγ : 0 ≤ γR) (rectify : ∀ z, I.transform.ψ z = max z 0)
    (hzlo : 1 / 2 ≤ xh + I.activity.g) (hzhi : xh + I.activity.g < 1 - I.activity.g)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ) {χ α : ℝ}
    (hα : 0 ≤ α) (hχ : Real.sqrt (2 * I.activity.ν) * α < χ) (H : ℝ≥0) :
    let q := instanceProbe A C gain l hγ hzlo hzhi
    let S := q.signal P.gap P.delay P.count
    let Lc := q.competition P.gap P.count
    let z := xh + I.activity.g
    let e := z / (1 - z) * (I.activity.σ + S + Lc) - S
    let u : Fin N → ℝ := fun j ↦ if j = c then e else 0
    let Tactual := normalizedTarget I.activity.σ I.activity.g
      (assembledInputs I.drift u 0 (C.probeEntry xh)) i
    Tactual = q.target P.gap P.delay P.count ∧
    μ.real {ω | ∃ t ≤ H, α ≤ calibratedReference hB I.activity.ν χ α Tactual 0 H t ω} =
      calibratedRecall I.activity.ν χ α (q.target P.gap P.delay P.count) H := by
  dsimp only
  unfold instanceProbe instancePair PairProbe.target matchedTarget PairProbe.signal
    PairProbe.competition PairCoefficients.W PairCoefficients.G PairCoefficients.J
    PairCoefficients.entering PairCoefficients.ending PairCoefficients.traceIntegral
    PairCoefficients.pairDecay PairCoefficients.gapDecay
  constructor
  · simpa only [neg_mul] using
      (C.probe_target A hci gain drive presence residue hγ rectify hzlo hzhi).2.2.2
  · simpa only [neg_mul] using
      pairing_calibrated_probability A hci C gain drive presence residue hγ rectify
        hzlo hzhi hB hα hχ H

end
end MindFormal.A716RecallConsumers
