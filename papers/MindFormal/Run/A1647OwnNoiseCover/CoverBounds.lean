/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1647OwnNoiseCover.BlockChance
import MindFormal.Run.A1647OwnNoiseCover.StoppedMoment
import MindFormal.Run.A1043LongRunAttention.PlanBlocks

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A1647OwnNoiseCover

noncomputable section

open Set MeasureTheory ProbabilityTheory
open A1043LongRunAttention A699Shared Filter
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω]
  {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : Run hB N n T Λ) (floor : FloorOnly E) {G : Fin N → ℝ}
  {W : Fin N → ℝ≥0 → Ω → ℝ} (D : ActivityNoise E G W)


variable (clocks : CarriedClocks E)

include floor D clocks in
/-- The first native cover after any finite origin has the exact conditional
mean and tail bounds. The killed process can finish even when selections
span several blocks. -/
theorem native_cover_bounds
    (hN : 0 < N)
    (F : (Fin n → T → ℝ) → ℝ) {Jb h b : ℝ}
    (hY : ∀ z, (mind E).reads.attention z = z.val.1 + F z.val.2)
    (hF : ∀ v, |F v| ≤ Jb) (hh : 0 < h)
    (hbX : Real.sqrt (2 * momentStar E G) < b)
    (hbT : 2 * (1 - (mind E).activity.g) < b)
    (hbB : 4 / 3 * (4 * h + max (mind E).reads.awarenessBar
      (max ((mind E).reads.attentionBar + Jb) (4 * h + 2 * Jb))) < b)
    {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    let L := blockLen E
    let a := blockDecay E
    let Xs := momentStar E G
    let p := blockPrice E G h b
    let x := ∫⁻ ω in A, ENNReal.ofReal (actMoment E (τ ω) ω) ∂μ
    (∫⁻ ω in A, coverTimeAt E τ ω ∂μ) ≤
        (L : ℝ≥0∞) * (x / ENNReal.ofReal ((1 - a) * Xs) +
          ENNReal.ofReal (2 / p) * μ A) ∧
      ∀ m : ℕ, μ (A ∩ {ω | ENNReal.ofReal (m * (L : ℝ)) < coverTimeAt E τ ω}) ≤
        ENNReal.ofReal ((1 - tailGamma a p) ^ m) *
          (μ A + ENNReal.ofReal (tailChi a Xs p) * x) := by
  intro L a Xs p x
  let u (m : ℕ) : ℝ≥0 := m * L
  let ℋ := cutFiltration hτ
  let X (m : ℕ) (ω : Ω) : ℝ := actMoment E (τ ω + u m) ω
  let S (m : ℕ) := coveredWithin E τ (u (m + 1))
  have hplus (m : ℕ) : u m + L = u (m + 1) := by simp [u, Nat.cast_succ, add_mul]
  have hmono (m : ℕ) : u m ≤ u (m + 1) := by
    rw [← hplus]
    exact le_self_add
  have hzero : u 0 = 0 := by simp [u]
  have hX0 : X 0 = fun ω ↦ actMoment E (τ ω) ω := by simp [X, hzero]
  have hAm : MeasurableSet A := hτ.measurableSpace_le _ hA
  have hA0 : MeasurableSet[ℋ (u 0)] A := by
    change MeasurableSet[cutFiltration hτ (u 0)] A
    rwa [hzero, cutFiltration_zero]
  have hSm (m : ℕ) : MeasurableSet[ℋ (u (m + 1))] (S m) :=
    coveredWithin_measurable E hτ (u (m + 1))
  have hlyap (m : ℕ) (B : Set Ω) (hB : MeasurableSet[ℋ (u m)] B) :
      ∫⁻ ω in B, ENNReal.ofReal (X (m + 1) ω) ∂μ ≤
        ENNReal.ofReal a * (∫⁻ ω in B, ENNReal.ofReal (X m ω) ∂μ) +
          ENNReal.ofReal ((1 - a) * Xs) * μ B := by
    have hm := stopped_moment E floor D (cut_add_stopping hτ (u m)) L hB
    simpa only [X, a, Xs, L, blockDecay, add_assoc, hplus] using hm
  have hmin (m : ℕ) (B : Set Ω) (hB : MeasurableSet[ℋ (u m)] B)
      (hBX : ∀ ω ∈ B, X m ω ≤ 2 * Xs) :
      ENNReal.ofReal p * μ B ≤ μ (B ∩ S m) := by
    refine (native_block_chance E floor D clocks hN F hY hF hh hbX hbT hbB
      (cut_add_stopping hτ (u m)) hB hBX).trans (measure_mono ?_)
    rintro ω ⟨hω, hw⟩
    refine ⟨hω, coveredWithin_of_subwindow E le_self_add ?_ hw⟩
    rw [add_assoc, hplus]
  have hblock := block_bounds (μ := μ) (fun m ↦ ℋ (u m))
    (fun m ↦ ℋ.le (u m)) (fun m ↦ ℋ.mono (hmono m)) X
    (fun m ↦ actMoment_cut_measurable E hτ (u m)) S hSm
    (blockDecay_pos E).le (blockDecay_lt_one E hN)
    (momentStar_pos E hN G) (blockPrice_pos E G h b) hlyap hmin hA0
  rw [hX0] at hblock
  have hmeasU (m : ℕ) : MeasurableSet (unfinished A S m) := by
    induction m with
    | zero => exact hAm
    | succ m ih => exact ih.diff (ℋ.le _ _ (hSm m))
  have hbefore (ω : Ω) (M : ℕ) (hA' : ω ∈ A) (hM : ω ∉ unfinished A S M) :
      coverTimeAt E τ ω ≤ (u M : ℝ≥0∞) := by
    obtain ⟨m, hm, hs⟩ := exists_success hA' hM
    exact coverTimeAt_le E (coveredWithin_of_subwindow E le_rfl
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.succ_le_of_lt hm) L.coe_nonneg)) hs)
  refine ⟨?_, fun m ↦ ?_⟩
  · have hpt : ∀ᵐ ω ∂μ.restrict A, coverTimeAt E τ ω ≤
        (L : ℝ≥0∞) * ∑' m, (unfinished A S m).indicator 1 ω := by
      rw [ae_restrict_iff' hAm]
      refine Filter.Eventually.of_forall fun ω hA' ↦ ?_
      by_cases hall : ∀ m, ω ∈ unfinished A S m
      · have hs : ∑' m, (unfinished A S m).indicator (1 : Ω → ℝ≥0∞) ω = ⊤ := by
          simp only [Set.indicator_of_mem (hall _), Pi.one_apply]
          exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
        rw [hs, ENNReal.mul_top (by exact_mod_cast (blockLen_pos E hN).ne')]
        exact le_top
      · push Not at hall
        classical
        set M := Nat.find hall
        have hM := Nat.find_spec hall
        have hlt : ∀ m < M, ω ∈ unfinished A S m := fun m hm ↦
          not_not.mp (Nat.find_min hall hm)
        have hsum : ∑' m, (unfinished A S m).indicator (1 : Ω → ℝ≥0∞) ω = M := by
          rw [tsum_eq_sum (s := Finset.range M) fun m hm ↦ by
            rw [Finset.mem_range, not_lt] at hm
            exact Set.indicator_of_notMem (fun h ↦ hM (unfinished_anti hm h)) _]
          rw [Finset.sum_congr rfl fun m hm ↦ Set.indicator_of_mem
            (hlt m (Finset.mem_range.mp hm)) _]
          simp
        rw [hsum]
        exact (hbefore ω M hA' hM).trans_eq (by simp [u, mul_comm])
    calc ∫⁻ ω in A, coverTimeAt E τ ω ∂μ
        ≤ ∫⁻ ω in A, (L : ℝ≥0∞) * ∑' m, (unfinished A S m).indicator 1 ω ∂μ :=
          lintegral_mono_ae hpt
      _ = (L : ℝ≥0∞) * ∑' m, μ (unfinished A S m) := by
          rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_tsum fun m ↦
            (measurable_one.indicator (hmeasU m)).aemeasurable]
          congr 1
          refine tsum_congr fun m ↦ ?_
          rw [lintegral_indicator_one (hmeasU m), Measure.restrict_apply (hmeasU m),
            inter_eq_left.mpr (unfinished_sub m)]
      _ ≤ _ := by gcongr; exact hblock.1
  · refine (measure_mono ?_).trans (hblock.2 m)
    rintro ω ⟨hω, ht⟩
    by_contra hU
    have ht' : ENNReal.ofReal (m * (L : ℝ)) < coverTimeAt E τ ω := ht
    apply (not_le_of_gt ht')
    have hc := hbefore ω m hω hU
    simpa only [u, ENNReal.coe_mul, ENNReal.coe_natCast,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_coe_nnreal] using hc

include floor D clocks in
/-- Bounded tests of the entering moment show almost sure finiteness without
requiring a moment of the entering state on the entire probability space. -/
theorem native_cover_finite
    (hN : 0 < N) (F : (Fin n → T → ℝ) → ℝ) {Jb h b : ℝ}
    (hY : ∀ z, (mind E).reads.attention z = z.val.1 + F z.val.2)
    (hF : ∀ v, |F v| ≤ Jb) (hh : 0 < h)
    (hbX : Real.sqrt (2 * momentStar E G) < b)
    (hbT : 2 * (1 - (mind E).activity.g) < b)
    (hbB : 4 / 3 * (4 * h + max (mind E).reads.awarenessBar
      (max ((mind E).reads.attentionBar + Jb) (4 * h + 2 * Jb))) < b)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    ∀ᵐ ω ∂μ, coverTimeAt E τ ω < ⊤ := by
  let A (k : ℕ) : Set Ω := {ω | actMoment E (τ ω) ω ≤ k}
  have hX : Measurable[hτ.measurableSpace] (fun ω ↦ actMoment E (τ ω) ω) := by
    rw [← cutFiltration_zero hτ]
    simpa only [add_zero] using actMoment_cut_measurable E hτ 0
  have hm (k : ℕ) : MeasurableSet[hτ.measurableSpace] (A k) :=
    measurableSet_le hX measurable_const
  have hfin (k : ℕ) : ∀ᵐ ω ∂μ, ω ∈ A k → coverTimeAt E τ ω < ⊤ := by
    have hx : ∫⁻ ω in A k, ENNReal.ofReal (actMoment E (τ ω) ω) ∂μ < ⊤ := by
      calc
        _ ≤ ∫⁻ _ in A k, ENNReal.ofReal (k : ℝ) ∂μ :=
          setLIntegral_mono' (hτ.measurableSpace_le _ (hm k))
            (fun _ hw ↦ ENNReal.ofReal_le_ofReal hw)
        _ < ⊤ := by
          rw [setLIntegral_const]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    have hd : 0 < (1 - blockDecay E) * momentStar E G :=
      mul_pos (sub_pos.mpr (blockDecay_lt_one E hN)) (momentStar_pos E hN G)
    have hb := (native_cover_bounds E floor D clocks hN F hY hF hh hbX hbT hbB hτ (hm k)).1
    have hf := hb.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.div_lt_top hx.ne (ENNReal.ofReal_pos.mpr hd).ne',
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩))
    rw [← ae_restrict_iff' (hτ.measurableSpace_le _ (hm k))]
    exact ae_lt_top (coverTimeAt_measurable E hτ) hf.ne
  filter_upwards [ae_all_iff.mpr hfin] with ω hw
  obtain ⟨k, hk⟩ := exists_nat_ge (actMoment E (τ ω) ω)
  exact hw k hk

end
end MindFormal.A1647OwnNoiseCover
