/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1029AttentionTiming.Departure
set_option linter.style.header false

/-! Paper 2, long-run attention, (13)–(15): the killed block argument. Blocks follow one another
on a discrete filtration. A nonnegative moment `X_m` known at block `m`'s start contracts in
mean, `E[1_B X_{m+1}] ≤ ϑ E[1_B X_m] + (1 − ϑ)X* Pr(B)` for every `B` known there, and on every
`B ⊆ {X_m ≤ 2X*}` known there block `m` succeeds with conditional chance at least `p`. Then on
every `A` known at the first block start the unfinished draws have summed mass at most
`E[1_A X_0]/((1 − ϑ)X*) + 2Pr(A)/p` and mass at most `(1 − γ)^m E[1_A(1 + χX_0)]`, with
`χ = p/(2(1 − ϑ)X*)` and `γ = p(1 − ϑ)/(2(1 − ϑ + p))`. No independence between blocks is used;
no property of the success events except their chance enters. -/

namespace MindFormal.A1043LongRunAttention
noncomputable section
open Set MeasureTheory
open scoped ENNReal

/-- The draws of `A` on which none of the first `m` blocks has succeeded. -/
def unfinished {Ω : Type*} (A : Set Ω) (S : ℕ → Set Ω) : ℕ → Set Ω
  | 0 => A
  | m + 1 => unfinished A S m \ S m

/-- (13)'s `χ = p/(2(1 − ϑ)X*)`. -/
def tailChi (ϑ Xs p : ℝ) : ℝ := p / (2 * ((1 - ϑ) * Xs))

/-- (13)'s `γ = p(1 − ϑ)/(2(1 − ϑ + p))`. -/
def tailGamma (ϑ p : ℝ) : ℝ := p * (1 - ϑ) / (2 * (1 - ϑ + p))

theorem tailGamma_pos {ϑ p : ℝ} (hϑ : ϑ < 1) (hp : 0 < p) : 0 < tailGamma ϑ p := by
  unfold tailGamma
  have : 0 < 1 - ϑ := by linarith
  positivity

theorem tailGamma_lt_one {ϑ p : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ : ϑ < 1) (hp : 0 < p) :
    tailGamma ϑ p < 1 := by
  unfold tailGamma
  have h1 : 0 < 1 - ϑ := by linarith
  rw [div_lt_one (by positivity)]
  nlinarith [mul_nonneg hϑ0 hp.le]

/-- One step of the tail weight `P + χα` along the real sequences. -/
theorem tail_step {P Q α : ℝ} {P' α' ϑ Xs p : ℝ} (hϑ : ϑ < 1) (hXs : 0 < Xs)
    (hp : 0 < p) (h3 : α' ≤ ϑ * α + (1 - ϑ) * Xs * P) (h4 : 2 * Xs * (P - Q) ≤ α)
    (h2 : p * Q ≤ P - P') (hQ : 0 ≤ Q) :
    P' + tailChi ϑ Xs p * α' ≤ (1 - tailGamma ϑ p) * (P + tailChi ϑ Xs p * α) := by
  set χ := tailChi ϑ Xs p
  set γ := tailGamma ϑ p
  have h1ϑ : 0 < 1 - ϑ := by linarith
  have hχ : 0 < χ := by simp only [χ, tailChi]; positivity
  have hd : χ * ((1 - ϑ) * Xs) = p / 2 := by
    simp only [χ, tailChi]; field_simp
  have hkey : 2 * Xs * χ * (1 - γ - ϑ) = γ + p / 2 := by
    simp only [χ, γ, tailChi, tailGamma]
    field_simp
    ring
  have hγp : γ ≤ p / 2 := by
    simp only [γ, tailGamma]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hγϑ : 0 ≤ 1 - γ - ϑ := by
    have := hkey
    have hγ0 : 0 < γ := tailGamma_pos hϑ hp
    by_contra h
    have : 2 * Xs * χ * (1 - γ - ϑ) < 0 := mul_neg_of_pos_of_neg (by positivity) (lt_of_not_ge h)
    linarith
  have hA : χ * (1 - γ - ϑ) * (2 * Xs * (P - Q)) ≤ χ * (1 - γ - ϑ) * α :=
    mul_le_mul_of_nonneg_left h4 (mul_nonneg hχ.le hγϑ)
  have hB : χ * α' ≤ χ * (ϑ * α + (1 - ϑ) * Xs * P) := mul_le_mul_of_nonneg_left h3 hχ.le
  have hC : χ * (1 - γ - ϑ) * (2 * Xs * (P - Q)) = (γ + p / 2) * (P - Q) := by
    rw [← hkey]; ring
  have hD : χ * ((1 - ϑ) * Xs * P) = p / 2 * P := by
    rw [← hd]; ring
  nlinarith

/-- **The killed block bounds (14).** -/
theorem block_bounds {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (𝒢 : ℕ → MeasurableSpace Ω) (h𝒢 : ∀ m, 𝒢 m ≤ mΩ)
    (hmono : ∀ m, 𝒢 m ≤ 𝒢 (m + 1)) (X : ℕ → Ω → ℝ)
    (hXm : ∀ m, Measurable[𝒢 m] (X m)) (S : ℕ → Set Ω) (hS : ∀ m, MeasurableSet[𝒢 (m + 1)] (S m))
    {ϑ Xs p : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) (hXs : 0 < Xs) (hp : 0 < p)
    (hlyap : ∀ m B, MeasurableSet[𝒢 m] B →
      ∫⁻ ω in B, ENNReal.ofReal (X (m + 1) ω) ∂μ ≤
        ENNReal.ofReal ϑ * ∫⁻ ω in B, ENNReal.ofReal (X m ω) ∂μ +
          ENNReal.ofReal ((1 - ϑ) * Xs) * μ B)
    (hmin : ∀ m B, MeasurableSet[𝒢 m] B → (∀ ω ∈ B, X m ω ≤ 2 * Xs) →
      ENNReal.ofReal p * μ B ≤ μ (B ∩ S m))
    {A : Set Ω} (hA : MeasurableSet[𝒢 0] A) :
    ∑' m, μ (unfinished A S m) ≤
        (∫⁻ ω in A, ENNReal.ofReal (X 0 ω) ∂μ) / ENNReal.ofReal ((1 - ϑ) * Xs) +
          ENNReal.ofReal (2 / p) * μ A ∧
      ∀ m, μ (unfinished A S m) ≤ ENNReal.ofReal ((1 - tailGamma ϑ p) ^ m) *
        (μ A + ENNReal.ofReal (tailChi ϑ Xs p) * ∫⁻ ω in A, ENNReal.ofReal (X 0 ω) ∂μ) := by
  set d := (1 - ϑ) * Xs
  have h1ϑ : 0 < 1 - ϑ := by linarith
  have hd : 0 < d := mul_pos h1ϑ hXs
  have hUm : ∀ m, MeasurableSet[𝒢 m] (unfinished A S m) := by
    intro m
    induction m with
    | zero => exact hA
    | succ m ih => exact (hmono m _ ih).diff (hS m)
  have hU : ∀ m, MeasurableSet (unfinished A S m) := fun m ↦ h𝒢 m _ (hUm m)
  set κ := fun m ↦ ∫⁻ ω in unfinished A S m, ENNReal.ofReal (X m ω) ∂μ
  have hκ0 : κ 0 = ∫⁻ ω in A, ENNReal.ofReal (X 0 ω) ∂μ := rfl
  have hstep : ∀ m, κ (m + 1) ≤ ENNReal.ofReal ϑ * κ m +
      ENNReal.ofReal d * μ (unfinished A S m) := fun m ↦
    (lintegral_mono_set sdiff_subset).trans (hlyap m _ (hUm m))
  have hγ1 := tailGamma_lt_one hϑ0 hϑ1 hp
  have hχ : 0 < tailChi ϑ Xs p := by unfold tailChi; positivity
  by_cases hfin : κ 0 = ⊤
  · rw [hκ0] at hfin
    rw [hfin, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, top_add,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hχ).ne', add_top]
    refine ⟨le_top, fun m ↦ ?_⟩
    rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (pow_pos (by linarith) _)).ne']
    exact le_top
  have hkfin : ∀ m, κ m ≠ ⊤ := by
    intro m
    induction m with
    | zero => exact hfin
    | succ m ih =>
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top
        ENNReal.ofReal_ne_top ih, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (measure_ne_top _ _)⟩) (hstep m)
  set α := fun m ↦ (κ m).toReal
  set P := fun m ↦ μ.real (unfinished A S m)
  set Q := fun m ↦ μ.real (unfinished A S m ∩ {ω | X m ω ≤ 2 * Xs})
  have hsmall : ∀ m, MeasurableSet[𝒢 m] (unfinished A S m ∩ {ω | X m ω ≤ 2 * Xs}) :=
    fun m ↦ (hUm m).inter (hXm m measurableSet_Iic)
  have h3 : ∀ m, α (m + 1) ≤ ϑ * α m + d * P m := by
    intro m
    have h1 : ENNReal.ofReal ϑ * κ m ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hkfin m)
    have h2 : ENNReal.ofReal d * μ (unfinished A S m) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) (hstep m)
    rwa [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hϑ0, ENNReal.toReal_ofReal hd.le] at this
  have h4 : ∀ m, 2 * Xs * (P m - Q m) ≤ α m := by
    intro m
    have hlarge : MeasurableSet (unfinished A S m ∩ {ω | 2 * Xs < X m ω}) :=
      (hU m).inter (h𝒢 m _ (hXm m measurableSet_Ioi))
    have hmk : ENNReal.ofReal (2 * Xs) * μ (unfinished A S m ∩ {ω | 2 * Xs < X m ω}) ≤ κ m := by
      calc ENNReal.ofReal (2 * Xs) * μ (unfinished A S m ∩ {ω | 2 * Xs < X m ω})
          = ∫⁻ _ in unfinished A S m ∩ {ω | 2 * Xs < X m ω}, ENNReal.ofReal (2 * Xs) ∂μ :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ ω in unfinished A S m ∩ {ω | 2 * Xs < X m ω}, ENNReal.ofReal (X m ω) ∂μ :=
            setLIntegral_mono' hlarge fun ω hω ↦ ENNReal.ofReal_le_ofReal hω.2.le
        _ ≤ κ m := lintegral_mono_set inter_subset_left
    have hl := ENNReal.toReal_mono (hkfin m) hmk
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at hl
    have hsplit : P m ≤ Q m + μ.real (unfinished A S m ∩ {ω | 2 * Xs < X m ω}) := by
      have hsub : unfinished A S m ⊆ (unfinished A S m ∩ {ω | X m ω ≤ 2 * Xs}) ∪
          (unfinished A S m ∩ {ω | 2 * Xs < X m ω}) := by
        intro ω hω
        by_cases h : X m ω ≤ 2 * Xs
        · exact Or.inl ⟨hω, h⟩
        · exact Or.inr ⟨hω, lt_of_not_ge h⟩
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    have hm := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hsplit) (by linarith : 0 ≤ 2 * Xs)
    exact hm.trans hl
  have h2 : ∀ m, p * Q m ≤ P m - P (m + 1) := by
    intro m
    have h := hmin m _ (hsmall m) fun ω hω ↦ hω.2
    have hsub : unfinished A S m ∩ {ω | X m ω ≤ 2 * Xs} ∩ S m ⊆
        unfinished A S m \ unfinished A S (m + 1) := by
      rintro ω ⟨⟨hu, -⟩, hs⟩
      exact ⟨hu, fun h' ↦ h'.2 hs⟩
    have h' := ENNReal.toReal_mono (measure_ne_top _ _) (h.trans (measure_mono hsub))
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le] at h'
    have hdiff : μ.real (unfinished A S m \ unfinished A S (m + 1)) = P m - P (m + 1) :=
      measureReal_sdiff sdiff_subset (hU (m + 1))
    exact h'.trans_eq hdiff
  have hQ0 : ∀ m, 0 ≤ Q m := fun m ↦ measureReal_nonneg
  have hA' : P 0 = μ.real A := rfl
  have hα0 : α 0 = (∫⁻ ω in A, ENNReal.ofReal (X 0 ω) ∂μ).toReal := rfl
  refine ⟨?_, fun m ↦ ?_⟩
  · have hR : (1 - ϑ) * (2 * Xs) = 2 * d := by simp only [d]; ring
    have htel := A1029AttentionTiming.telescope hd hp hR hϑ1.le (fun _ ↦ ENNReal.toReal_nonneg)
      (fun _ ↦ measureReal_nonneg) h3 h4 h2
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun M ↦ ?_
    have hpart : ∑ m ∈ Finset.range M, μ (unfinished A S m) =
        ENNReal.ofReal (∑ m ∈ Finset.range M, P m) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ measureReal_nonneg)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hpart]
    calc ENNReal.ofReal (∑ m ∈ Finset.range M, P m)
        ≤ ENNReal.ofReal (α 0 / d + 2 * P 0 / p) := ENNReal.ofReal_le_ofReal (htel M)
      _ ≤ ENNReal.ofReal (α 0 / d) + ENNReal.ofReal (2 * P 0 / p) := ENNReal.ofReal_add_le
      _ = _ := by
          rw [ENNReal.ofReal_div_of_pos hd, ENNReal.ofReal_toReal hfin,
            show 2 * P 0 / p = 2 / p * P 0 by ring,
            ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 / p by positivity), hA',
            measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
          rfl
  · set χ := tailChi ϑ Xs p
    set γ := tailGamma ϑ p
    have hW : ∀ m, P m + χ * α m ≤ (1 - γ) ^ m * (P 0 + χ * α 0) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hs := tail_step hϑ1 hXs hp (h3 m) (h4 m) (h2 m) (hQ0 m)
        calc P (m + 1) + χ * α (m + 1) ≤ (1 - γ) * (P m + χ * α m) := hs
          _ ≤ (1 - γ) * ((1 - γ) ^ m * (P 0 + χ * α 0)) :=
              mul_le_mul_of_nonneg_left ih (by linarith)
          _ = _ := by ring
    have hPm : P m ≤ (1 - γ) ^ m * (P 0 + χ * α 0) := by
      have := hW m
      have : 0 ≤ χ * α m := mul_nonneg hχ.le ENNReal.toReal_nonneg
      linarith
    have hPe : ∀ k, ENNReal.ofReal (P k) = μ (unfinished A S k) := fun k ↦ by
      change ENNReal.ofReal (μ.real _) = _
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hαe : ENNReal.ofReal (α 0) = ∫⁻ ω in A, ENNReal.ofReal (X 0 ω) ∂μ := by
      change ENNReal.ofReal (κ 0).toReal = _
      rw [ENNReal.ofReal_toReal (hkfin 0)]
      rfl
    calc μ (unfinished A S m) = ENNReal.ofReal (P m) := (hPe m).symm
      _ ≤ ENNReal.ofReal ((1 - γ) ^ m * (P 0 + χ * α 0)) := ENNReal.ofReal_le_ofReal hPm
      _ = _ := by
          rw [ENNReal.ofReal_mul (pow_nonneg (by linarith) _),
            ENNReal.ofReal_add measureReal_nonneg (mul_nonneg hχ.le ENNReal.toReal_nonneg),
            ENNReal.ofReal_mul hχ.le, hPe 0, hαe]
          rfl

end
end MindFormal.A1043LongRunAttention

namespace MindFormal.A1043LongRunAttention
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal

theorem unfinished_inter {Ω : Type*} (A : Set Ω) (S : ℕ → Set Ω) (m : ℕ) :
    unfinished A S m = A ∩ unfinished univ S m := by
  induction m with
  | zero => simp [unfinished]
  | succ m ih => simp only [unfinished, ih, inter_sdiff_assoc]

/-- **Some block succeeds, almost surely.** Under the hypotheses of `block_bounds`, the draws on
which no block ever succeeds are null. -/
theorem block_ae {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (𝒢 : ℕ → MeasurableSpace Ω) (h𝒢 : ∀ m, 𝒢 m ≤ mΩ)
    (hmono : ∀ m, 𝒢 m ≤ 𝒢 (m + 1)) (X : ℕ → Ω → ℝ)
    (hXm : ∀ m, Measurable[𝒢 m] (X m)) (S : ℕ → Set Ω) (hS : ∀ m, MeasurableSet[𝒢 (m + 1)] (S m))
    {ϑ Xs p : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) (hXs : 0 < Xs) (hp : 0 < p)
    (hlyap : ∀ m B, MeasurableSet[𝒢 m] B →
      ∫⁻ ω in B, ENNReal.ofReal (X (m + 1) ω) ∂μ ≤
        ENNReal.ofReal ϑ * ∫⁻ ω in B, ENNReal.ofReal (X m ω) ∂μ +
          ENNReal.ofReal ((1 - ϑ) * Xs) * μ B)
    (hmin : ∀ m B, MeasurableSet[𝒢 m] B → (∀ ω ∈ B, X m ω ≤ 2 * Xs) →
      ENNReal.ofReal p * μ B ≤ μ (B ∩ S m)) :
    μ (⋂ m, unfinished univ S m) = 0 := by
  have hγ0 := tailGamma_pos hϑ1 hp
  have hγ1 := tailGamma_lt_one hϑ0 hϑ1 hp
  have hK : ∀ K : ℕ, μ ({ω | X 0 ω ≤ K} ∩ ⋂ m, unfinished univ S m) = 0 := by
    intro K
    set A := {ω | X 0 ω ≤ K}
    have hA : MeasurableSet[𝒢 0] A := hXm 0 measurableSet_Iic
    obtain ⟨-, htail⟩ := block_bounds 𝒢 h𝒢 hmono X hXm S hS hϑ0 hϑ1 hXs hp hlyap hmin hA
    have hint : ∫⁻ ω in A, ENNReal.ofReal (X 0 ω) ∂μ ≤ K := by
      calc ∫⁻ ω in A, ENNReal.ofReal (X 0 ω) ∂μ ≤ ∫⁻ _ in A, (K : ℝ≥0∞) ∂μ :=
            setLIntegral_mono measurable_const fun ω hω ↦ by
              rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hω
        _ = K * μ A := setLIntegral_const _ _
        _ ≤ K := by
            calc (K : ℝ≥0∞) * μ A ≤ K * 1 := by gcongr; exact prob_le_one
              _ = K := mul_one _
    set C := μ A + ENNReal.ofReal (tailChi ϑ Xs p) * ∫⁻ ω in A, ENNReal.ofReal (X 0 ω) ∂μ
    have hC : C ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top (ne_top_of_le_ne_top (ENNReal.natCast_ne_top K) hint)⟩
    apply le_antisymm _ bot_le
    have hlim : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((1 - tailGamma ϑ p) ^ m) * C) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ (1 - tailGamma ϑ p) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
      have h2 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (Or.inr hC)
      simpa using h2
    refine ge_of_tendsto hlim (Eventually.of_forall fun m ↦ ?_)
    refine (measure_mono ?_).trans (htail m)
    rintro ω ⟨hω, hU⟩
    rw [unfinished_inter]
    exact ⟨hω, mem_iInter.mp hU m⟩
  have hcover : (⋂ m, unfinished univ S m) ⊆ ⋃ K : ℕ, {ω | X 0 ω ≤ K} ∩ ⋂ m, unfinished univ S m :=
    fun ω hω ↦ mem_iUnion.mpr (let ⟨K, hK⟩ := exists_nat_ge (X 0 ω); ⟨K, hK, hω⟩)
  exact measure_mono_null hcover (measure_iUnion_null hK)

end
end MindFormal.A1043LongRunAttention
