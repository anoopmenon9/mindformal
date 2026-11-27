/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1043LongRunAttention.Block
import MindFormal.Run.A1043LongRunAttention.Moment
import MindFormal.Run.A1043LongRunAttention.ActTube
import MindFormal.Run.A1043LongRunAttention.CoverBlock
set_option linter.style.header false

/-! Paper 2, long-run attention, §3's shared construction: blocks of length `L` from an origin `s`
for any Lipschitz zero-start plan `w` of the activity innovations. Block `m` succeeds when the
activity moment at its start is at most `2𝒳*` and the original sources stay in the plan's tube
through the block. Then the killed bounds (14) hold for the unfinished draws on every event
known at `s`, some block succeeds almost surely, and on a success every activity starts the block
at most `ℜ = √(2𝒳*)` and every activity innovation stays within `1` of its plan. -/

namespace MindFormal.A1043LongRunAttention
noncomputable section
open Set MeasureTheory ProbabilityTheory A1029AttentionTiming
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]
  [Fintype J]

/-- (6)'s start bound `ℜ = √(2𝒳*)`. -/
def coverR (E : AdmittedExperiment Ω N n T Λ J) : ℝ := Real.sqrt (2 * momentStar E)

/-- Block `m`'s success event for the plan `w`. -/
def planS (E : AdmittedExperiment Ω N n T Λ J) (w : Fin N → ℝ → ℝ) (L s : ℝ≥0) (m : ℕ) :
    Set Ω :=
  srcTube E.ground.brownian (srcCtrl E w) L (tubeRadius E 1) (s + m * L) ∩
    {ω | actMoment E (s + m * L) ω ≤ 2 * momentStar E}

/-- The block price `𝔭` of the plan with Lipschitz constants `K`. -/
def planPrice (E : AdmittedExperiment Ω N n T Λ J) (K : Fin N → ℝ≥0) (L : ℝ≥0) : ℝ :=
  tubePrice J L (tubeRadius E 1) (srcLip E K)

theorem momentStar_pos (E : AdmittedExperiment Ω N n T Λ J) (hN : 0 < N) :
    0 < momentStar E := by
  have hg : 0 < 1 - E.mind.drift.activity.g := by linarith [E.mind.drift.activity.g_lt_one]
  unfold momentStar
  have h0 : (0 : ℝ) < (1 - E.mind.drift.activity.g) ^ 2 +
      loadNormSq (actRow E ⟨0, hN⟩) / E.mind.drift.activity.ν :=
    add_pos_of_pos_of_nonneg (by positivity)
      (div_nonneg (loadNormSq_nonneg _) E.mind.drift.activity.ν_pos.le)
  exact lt_of_lt_of_le h0 (Finset.single_le_sum (f := fun i ↦ (1 - E.mind.drift.activity.g) ^ 2 +
    loadNormSq (actRow E i) / E.mind.drift.activity.ν)
    (fun i _ ↦ add_nonneg (sq_nonneg _) (div_nonneg (loadNormSq_nonneg _)
      E.mind.drift.activity.ν_pos.le)) (Finset.mem_univ _))

/-- A moment at most `2𝒳*` bounds every activity by `ℜ`. -/
theorem act_le_coverR (E : AdmittedExperiment Ω N n T Λ J) {t : ℝ≥0} {ω : Ω}
    (h : actMoment E t ω ≤ 2 * momentStar E) (i : Fin N) : act E i t ω ≤ coverR E := by
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ h
  exact Finset.single_le_sum (f := fun i ↦ act E i t ω ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ i)

/-- **The shared block construction.** -/
theorem plan_blocks (E : AdmittedExperiment Ω N n T Λ J)
    (hpos : ∀ i, 0 < loadNormSq (actRow E i))
    (hind : iIndepFun (fun i ω t ↦ loadedSum (actRow E i) E.ground.brownian t ω) E.ground.μ)
    (hN : 0 < N) (w : Fin N → ℝ → ℝ) (K : Fin N → ℝ≥0) (hw : ∀ i, LipschitzWith (K i) (w i))
    (hw0 : ∀ i, w i 0 = 0) {L : ℝ≥0} (hL : 0 < L) (s : ℝ≥0) :
    (∀ A, MeasurableSet[E.ground.filtration s] A →
      ∑' m, E.ground.μ (unfinished A (planS E w L s) m) ≤
          (∫⁻ ω in A, ENNReal.ofReal (actMoment E s ω) ∂E.ground.μ) /
              ENNReal.ofReal ((1 - Real.exp (-E.mind.drift.activity.ν * L)) * momentStar E) +
            ENNReal.ofReal (2 / planPrice E K L) * E.ground.μ A ∧
        ∀ m, E.ground.μ (unfinished A (planS E w L s) m) ≤
          ENNReal.ofReal ((1 - tailGamma (Real.exp (-E.mind.drift.activity.ν * L))
            (planPrice E K L)) ^ m) *
          (E.ground.μ A + ENNReal.ofReal (tailChi (Real.exp (-E.mind.drift.activity.ν * L))
            (momentStar E) (planPrice E K L)) *
              ∫⁻ ω in A, ENNReal.ofReal (actMoment E s ω) ∂E.ground.μ)) ∧
      E.ground.μ (⋂ m, unfinished univ (planS E w L s) m) = 0 ∧
      (∀ m, MeasurableSet (planS E w L s m)) ∧
      (∀ B, MeasurableSet[E.ground.filtration s] B →
        (∀ ω ∈ B, actMoment E s ω ≤ 2 * momentStar E) →
          ENNReal.ofReal (planPrice E K L) * E.ground.μ B ≤ E.ground.μ (B ∩ planS E w L s 0)) ∧
      ∀ ω, E.data.toPhysicalNoiseData.Good ω → ∀ m, ω ∈ planS E w L s m →
        (∀ i, act E i (s + m * L) ω ≤ coverR E) ∧
        ∀ i, ∀ r ∈ Icc ((s + m * L : ℝ≥0) : ℝ) ((s + m * L : ℝ≥0) + L),
          |(E.data.toPhysicalNoiseData.globalData ω).driver r.toNNReal (.inr (.inl i)) -
            (E.data.toPhysicalNoiseData.globalData ω).driver
              ((s + m * L : ℝ≥0) : ℝ).toNNReal (.inr (.inl i)) -
                w i (r - (s + m * L : ℝ≥0))| ≤ 1 := by
  set μ := E.ground.μ
  set ν := E.mind.drift.activity.ν
  have hν : 0 < ν := E.mind.drift.activity.ν_pos
  have hLr : (0 : ℝ) < L := hL
  set Xs := momentStar E
  have hXs : 0 < Xs := momentStar_pos E hN
  set p := planPrice E K L
  have hp : 0 < p := tubePrice_pos hL (tubeRadius_pos E one_pos) _
  set ϑ := Real.exp (-ν * L)
  have hϑ0 : 0 ≤ ϑ := (Real.exp_pos _).le
  have hϑ1 : ϑ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  set sm : ℕ → ℝ≥0 := fun m ↦ s + m * L
  have hsm : ∀ m, sm m + L = sm (m + 1) := fun m ↦ by simp only [sm]; push_cast; ring
  have hsm0 : sm 0 = s := by simp [sm]
  have hmono : ∀ m, E.ground.filtration (sm m) ≤ E.ground.filtration (sm (m + 1)) := fun m ↦
    E.ground.filtration.mono (by simp only [sm]; gcongr; simp)
  set tube : ℕ → Set Ω := fun m ↦
    srcTube E.ground.brownian (srcCtrl E w) L (tubeRadius E 1) (sm m)
  set S := planS E w L s
  have htube := fun m ↦ act_tube E hind hpos w K hw hw0 hL one_pos (sm m)
  have hSm : ∀ m, MeasurableSet[E.ground.filtration (sm (m + 1))] (S m) := fun m ↦ by
    refine MeasurableSet.inter ?_ ?_
    · have := (htube m).1; rwa [hsm] at this
    · exact hmono m _ (actMoment_adapted E (sm m) measurableSet_Iic)
  have hlyap : ∀ m B, MeasurableSet[E.ground.filtration (sm m)] B →
      ∫⁻ ω in B, ENNReal.ofReal (actMoment E (sm (m + 1)) ω) ∂μ ≤
        ENNReal.ofReal ϑ * ∫⁻ ω in B, ENNReal.ofReal (actMoment E (sm m) ω) ∂μ +
          ENNReal.ofReal ((1 - ϑ) * Xs) * μ B := fun m B hB ↦ by
    have h := sum_moment E (sm m) L hB
    rw [hsm] at h
    exact h
  have hmin : ∀ m B, MeasurableSet[E.ground.filtration (sm m)] B →
      (∀ ω ∈ B, actMoment E (sm m) ω ≤ 2 * Xs) → ENNReal.ofReal p * μ B ≤ μ (B ∩ S m) := by
    intro m B hB hBX
    have h := (htube m).2.1 B hB
    have hBS : B ∩ S m = B ∩ tube m := by
      ext ω; constructor
      · rintro ⟨hb, ht, -⟩; exact ⟨hb, ht⟩
      · rintro ⟨hb, ht⟩; exact ⟨hb, ht, hBX ω hb⟩
    rw [hBS]
    have h' := ENNReal.ofReal_le_ofReal h
    change ENNReal.ofReal (p * μ.real B) ≤ ENNReal.ofReal (μ.real (B ∩ tube m)) at h'
    rwa [ENNReal.ofReal_mul hp.le, measureReal_def, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_toReal (measure_ne_top _ _)] at h'
  refine ⟨fun A hA ↦ ?_, ?_, fun m ↦ E.ground.filtration.le _ _ (hSm m), fun B hB hBX ↦ ?_,
    fun ω hg m hS ↦ ⟨fun i ↦ act_le_coverR E hS.2 i, (htube m).2.2 ω hS.1 hg⟩⟩
  · have hb := block_bounds (μ := μ) (fun m ↦ E.ground.filtration (sm m))
      (fun m ↦ E.ground.filtration.le _) hmono (fun m ↦ actMoment E (sm m))
      (fun m ↦ actMoment_adapted E (sm m)) S hSm hϑ0 hϑ1 hXs hp hlyap hmin (A := A)
      (by rw [hsm0]; exact hA)
    rw [hsm0] at hb
    exact hb
  · exact block_ae (μ := μ) (fun m ↦ E.ground.filtration (sm m))
      (fun m ↦ E.ground.filtration.le _) hmono (fun m ↦ actMoment E (sm m))
      (fun m ↦ actMoment_adapted E (sm m)) S hSm hϑ0 hϑ1 hXs hp hlyap hmin
  · rw [← hsm0] at hB hBX
    exact hmin 0 B hB hBX

omit [MeasurableSpace Ω] in
/-- The unfinished draws decrease. -/
theorem unfinished_anti {A : Set Ω} {S : ℕ → Set Ω} {m m' : ℕ} (h : m ≤ m') :
    unfinished A S m' ⊆ unfinished A S m := by
  induction m', h using Nat.le_induction with
  | base => exact subset_rfl
  | succ m' _ ih => exact (sdiff_subset).trans ih

omit [MeasurableSpace Ω] in
theorem unfinished_sub {A : Set Ω} {S : ℕ → Set Ω} (m : ℕ) : unfinished A S m ⊆ A :=
  unfinished_anti (Nat.zero_le m)

omit [MeasurableSpace Ω] in
/-- A draw of `A` that leaves the unfinished set has a successful earlier block. -/
theorem exists_success {A : Set Ω} {S : ℕ → Set Ω} {ω : Ω} (hA : ω ∈ A) {M : ℕ}
    (hM : ω ∉ unfinished A S M) : ∃ m < M, ω ∈ S m := by
  induction M with
  | zero => exact absurd hA hM
  | succ M ih =>
    by_cases hU : ω ∈ unfinished A S M
    · exact ⟨M, Nat.lt_succ_self M, by by_contra h; exact hM ⟨hU, h⟩⟩
    · obtain ⟨m, hm, hS⟩ := ih hU
      exact ⟨m, hm.trans (Nat.lt_succ_self M), hS⟩

end
end MindFormal.A1043LongRunAttention
