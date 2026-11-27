/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Chapters.Ch07.A716RecallConsumers.NativePairing
import MindTag

/-! L717 / 12.27.5: the complete zero-start calibrated learning curve. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology BigOperators
open A699Shared

theorem learning_curve (q : PairProbe) {gap : ℝ} (hg : 0 ≤ gap) (delay : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ) {ν χ α : ℝ}
    (hν : 0 < ν) (hα : 0 ≤ α) (hχ : Real.sqrt (2 * ν) * α < χ) (H : ℝ≥0) :
    Monotone (fun k ↦ calibratedRecall ν χ α (q.target gap delay k) H) ∧
    Tendsto (fun k ↦ calibratedRecall ν χ α (q.target gap delay k) H) atTop
      (𝓝 (calibratedRecall ν χ α (q.targetLimit gap delay) H)) ∧
    (∀ k m, 0 < α → 0 < H →
      (calibratedRecall ν χ α (q.target gap delay k) H =
        calibratedRecall ν χ α (q.target gap delay m) H ↔
        q.target gap delay k = q.target gap delay m)) ∧
    (∀ k, calibratedRecall ν χ 0 (q.target gap delay k) H = 1) ∧
    (0 < α → ∀ k, calibratedRecall ν χ α (q.target gap delay k) 0 = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k m hkm
    have hm := (calibrated_recall_target_order hB hν hα hχ H).1
    exact hm (q.target_nonneg gap delay k)
      (q.target_nonneg gap delay m)
      (q.target_count_order hg delay hkm)
  · exact calibrated_recall_target_limit H hν hα hχ (le_max_right _ _) (q.target_limit hg delay)
  · intro k m ha hH
    exact calibrated_recall_flat_iff hB hν ha hχ hH (le_max_right _ _) (le_max_right _ _)
  · intro k; exact calibratedRecall_zero_threshold _ _ _ _
  · intro ha k; exact calibratedRecall_zero_deadline ha

variable {N n : ℕ} {V Λ J : Type*} [Fintype V] [Fintype Λ] [Fintype J]
  {I : EquationInstance N n V Λ J}

/-- P: the full zero-start pairing history supplies the carried traces,
mixed trained rows and brought competitors in the literal entering pool.
H: admitted RC7 coefficients, the stated matched-cue comparison, nonnegative
threshold, fixed physical calibration and its positive margin. The comparison
does not assert that a noisy preparation follows its prescribed activities.
C: the same closed-awareness probability is nondecreasing in count, with
the evaluated link/trace/competitor limits and probability ceiling, clipping
and insensitive cases. The settled-trace exponential is separately initialized. -/
@[clause "12.27" 5]
theorem result_12_27_5_L717 (A : InstanceAdmission I) {c i : Fin N} (hci : c ≠ i)
    {P : PairingSchedule} (C : PairingComparison I c i P) {M γR xh : ℝ} {l : Λ}
    (gain : ∀ z, I.gain z = M) (drive : ∀ u q v, I.drive u q v = u + q)
    (presence : ∀ r, I.presence r = r l) (residue : ∀ r, I.residue r = γR * r l)
    (hγ : 0 ≤ γR) (rectify : ∀ z, I.transform.ψ z = max z 0)
    (hzlo : 1 / 2 ≤ xh + I.activity.g) (hzhi : xh + I.activity.g < 1 - I.activity.g)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ) {χ α : ℝ}
    (hα : 0 ≤ α) (hχ : Real.sqrt (2 * I.activity.ν) * α < χ) (H : ℝ≥0) :
    let q := instanceProbe A C gain l hγ hzlo hzhi
    let p := q.pair
    let S := q.signal P.gap P.delay P.count
    let Lc := q.competition P.gap P.count
    let z := xh + I.activity.g
    let e := z / (1 - z) * (I.activity.σ + S + Lc) - S
    let u : Fin N → ℝ := fun j ↦ if j = c then e else 0
    let Tactual := normalizedTarget I.activity.σ I.activity.g
      (assembledInputs I.drift u 0 (C.probeEntry xh)) i
    Tactual = q.target P.gap P.delay P.count ∧
    μ.real {ω | ∃ t ≤ H, α ≤ calibratedReference hB I.activity.ν χ α Tactual 0 H t ω} =
      calibratedRecall I.activity.ν χ α (q.target P.gap P.delay P.count) H ∧
    (∀ k, p.W P.gap k ∈ Icc 0 p.equilibrium) ∧
    (∀ r w t, r ∈ Icc 0 p.x → w ∈ Icc 0 p.equilibrium → 0 ≤ t →
      p.flow r w t ∈ Icc 0 p.equilibrium) ∧
    (∀ r u v t, u ≤ v → p.flow r u t ≤ p.flow r v t) ∧
    (∀ r w, r ∈ Icc 0 p.x → w ∈ Icc 0 p.equilibrium →
      p.incoming - p.pred * w ≥ p.incoming * p.bind / p.total) ∧
    (∀ r s w, r ∈ Icc 0 p.x → s ∈ Icc 0 p.x → r ≤ s → w ∈ Icc 0 p.equilibrium →
      p.flow r w p.L ≤ p.flow s w p.L) ∧
    Monotone (p.entering P.gap) ∧ Monotone (p.W P.gap) ∧
    Monotone (p.ending P.gap) ∧ Monotone (p.traceIntegral P.gap) ∧
    Antitone (q.competition P.gap) ∧
    (∀ k, 0 < p.G P.gap k ∧ p.G P.gap k ≤ Real.exp (-p.bind * p.L) ∧
      Real.exp (-p.bind * p.L) < 1) ∧
    Tendsto (p.entering P.gap) atTop (𝓝 (p.enteringLimit P.gap)) ∧
    Tendsto (p.W P.gap) atTop (𝓝 (p.WLimit P.gap)) ∧
    Tendsto (p.ending P.gap) atTop (𝓝 (p.endingLimit P.gap)) ∧
    Tendsto (q.competition P.gap) atTop (𝓝 (q.held * q.brought / 2)) ∧
    Monotone (fun k ↦ calibratedRecall I.activity.ν χ α (q.target P.gap P.delay k) H) ∧
    Tendsto (fun k ↦ calibratedRecall I.activity.ν χ α (q.target P.gap P.delay k) H) atTop
      (𝓝 (calibratedRecall I.activity.ν χ α (q.targetLimit P.gap P.delay) H)) ∧
    (∀ k m, 0 < α → 0 < H →
      (calibratedRecall I.activity.ν χ α (q.target P.gap P.delay k) H =
        calibratedRecall I.activity.ν χ α (q.target P.gap P.delay m) H ↔
        q.target P.gap P.delay k = q.target P.gap P.delay m)) ∧
    (∀ k, calibratedRecall I.activity.ν χ 0 (q.target P.gap P.delay k) H = 1) ∧
    (0 < α → ∀ k, calibratedRecall I.activity.ν χ α (q.target P.gap P.delay k) 0 = 0) ∧
    (∀ k, p.settledWeight k = p.equilibrium * (1 - Real.exp (-p.total * (k : ℝ) * p.L))) := by
  dsimp only
  let q := instanceProbe A C gain l hγ hzlo hzhi
  let p := q.pair
  obtain ⟨hnative, hprob⟩ := native_pairing_probability A hci C gain drive presence residue hγ
    rectify hzlo hzhi hB hα hχ H
  obtain ⟨hmono, hlim, hflat, hzero, hdeadline⟩ := learning_curve q P.gap_nonneg P.delay hB
    I.activity.ν_pos hα hχ H
  refine ⟨hnative, hprob, p.W_bounds P.gap_nonneg, ?_, ?_, ?_, ?_,
    p.entering_count_order P.gap_nonneg, p.W_count_order P.gap_nonneg,
    p.ending_count_order P.gap_nonneg, p.traceIntegral_count_order P.gap_nonneg,
    q.competition_count_order P.gap P.gap_nonneg, ?_, p.entering_limit P.gap_nonneg,
    p.W_limit P.gap_nonneg, p.ending_limit P.gap_nonneg, q.competition_limit P.gap_nonneg,
    hmono, hlim, hflat, hzero, hdeadline, p.settled_exponential⟩
  · intro r w t hr hw ht
    exact p.flow_bounds hr hw ht
  · intro r u v t huv
    exact p.flow_initial_order r huv t
  · intro r w _ hw
    have he := p.equilibrium_slope
    nlinarith [p.pred_pos, hw.2]
  · intro r s w hr hs hrs hw
    exact p.flow_trace_order hr hs hrs hw p.L_pos.le
  · intro k
    exact p.pairG_bound (p.entering_bounds P.gap_nonneg k)

end
end MindFormal.A716RecallConsumers
