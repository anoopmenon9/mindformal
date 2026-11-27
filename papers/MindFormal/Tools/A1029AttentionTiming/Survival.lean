/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Analysis.SpecificLimits.Basic
set_option linter.style.header false

/-! Paper 2, attention timing, (3): the survival law and mean of a release count `N ≥ 1`, possibly
infinite, under any probability law, with no independence or memoryless assumption. -/

namespace MindFormal.A1029AttentionTiming
noncomputable section
open MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Survival `Pr(N > m)`. -/
def survival (P : Measure Ω) (D : Ω → ℕ∞) (m : ℕ) : ℝ≥0∞ := P {ω | (m : ℕ∞) < D ω}

/-- The release hazard `π_m = Pr(N = m | N ≥ m)`. -/
def hazard (P : Measure Ω) (D : Ω → ℕ∞) (m : ℕ) : ℝ≥0∞ :=
  P {ω | D ω = m} / P {ω | (m : ℕ∞) ≤ D ω}

variable (P : Measure Ω) [IsProbabilityMeasure P] {D : Ω → ℕ∞}

omit [MeasurableSpace Ω] in
theorem lt_set_eq (D : Ω → ℕ∞) (m : ℕ) :
    {ω | (m : ℕ∞) < D ω} = {ω | ((m + 1 : ℕ) : ℕ∞) ≤ D ω} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_one]
  exact (ENat.add_one_le_iff (ENat.natCast_ne_top m)).symm

theorem survival_succ (hD : Measurable D) (m : ℕ) :
    survival P D (m + 1) = survival P D m - P {ω | D ω = (m + 1 : ℕ)} := by
  have hsplit : {ω | (m : ℕ∞) < D ω} =
      {ω | D ω = (m + 1 : ℕ)} ∪ {ω | ((m + 1 : ℕ) : ℕ∞) < D ω} := by
    rw [lt_set_eq]
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro h
      rcases eq_or_lt_of_le h with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
    · rintro (h | h)
      · exact h.ge
      · exact h.le
  have hdisj : Disjoint {ω | D ω = (m + 1 : ℕ)} {ω | ((m + 1 : ℕ) : ℕ∞) < D ω} := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    rw [h1] at h2
    exact lt_irrefl _ h2
  have hm : MeasurableSet {ω | ((m + 1 : ℕ) : ℕ∞) < D ω} :=
    hD (MeasurableSet.of_discrete)
  have hu := measure_union (μ := P) hdisj hm
  rw [← hsplit] at hu
  unfold survival
  rw [hu, ENNReal.add_sub_cancel_left (measure_ne_top _ _)]

theorem survival_zero (hD1 : ∀ᵐ ω ∂P, 1 ≤ D ω) : survival P D 0 = 1 := by
  unfold survival
  rw [← measure_univ (μ := P)]
  apply measure_congr
  filter_upwards [hD1] with ω hω
  simp only [eq_iff_iff, Set.mem_univ, iff_true, Nat.cast_zero]
  exact lt_of_lt_of_le zero_lt_one hω

theorem survival_antitone (hD : Measurable D) : Antitone (survival P D) := by
  apply antitone_nat_of_succ_le
  intro m
  rw [survival_succ P hD]
  exact tsub_le_self

/-- **(3), survival.** While every conditioning event has positive probability, survival is the
product of the release no-switch probabilities: `Pr(N > m) = ∏_{ℓ=1}^m (1 − π_ℓ)`. -/
theorem survival_prod (hD : Measurable D) (hD1 : ∀ᵐ ω ∂P, 1 ≤ D ω) (m : ℕ)
    (hpos : ∀ ℓ ∈ Finset.Icc 1 m, P {ω | (ℓ : ℕ∞) ≤ D ω} ≠ 0) :
    survival P D m = ∏ ℓ ∈ Finset.Icc 1 m, (1 - hazard P D ℓ) := by
  induction m with
  | zero => simp [survival_zero P hD1]
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ← ih (fun ℓ hℓ ↦ hpos ℓ (by
      simp only [Finset.mem_Icc] at hℓ ⊢; omega)), survival_succ P hD]
    have ha : survival P D m = P {ω | ((m + 1 : ℕ) : ℕ∞) ≤ D ω} := by
      unfold survival; rw [lt_set_eq]
    have hne : survival P D m ≠ 0 := by
      rw [ha]; exact hpos (m + 1) (by simp)
    have htop : survival P D m ≠ ⊤ := measure_ne_top _ _
    unfold hazard
    rw [← ha, ENNReal.mul_sub (fun _ _ ↦ htop), mul_one,
      ENNReal.mul_div_cancel hne htop]

/-- Once survival has probability zero, all later survival terms are zero. -/
theorem survival_zero_after (hD : Measurable D) {m : ℕ} (hm : survival P D m = 0) :
    ∀ m', m ≤ m' → survival P D m' = 0 :=
  fun _ hm' ↦ le_antisymm (hm ▸ survival_antitone P hD hm') bot_le

theorem enat_tsum (d : ℕ∞) :
    (d : ℝ≥0∞) = ∑' m : ℕ, if (m : ℕ∞) < d then (1 : ℝ≥0∞) else 0 := by
  induction d using ENat.recTopCoe with
  | top =>
    simp only [ENat.natCast_lt_top, ite_true, ENat.toENNReal_top]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
  | coe k =>
    rw [tsum_eq_sum (s := Finset.range k)]
    · simp only [Nat.cast_lt, ENat.toENNReal_coe]
      rw [Finset.sum_ite_of_true (fun m hm ↦ Finset.mem_range.mp hm)]
      simp
    · intro m hm
      simp only [Finset.mem_range, not_lt] at hm
      simp only [Nat.cast_lt, ite_eq_right_iff]
      intro h
      omega

omit [IsProbabilityMeasure P] in
/-- **(3), mean.** `E[ρN] = ρ Σ_{m ≥ 0} Pr(N > m)`, possibly infinite. -/
theorem mean_eq (hD : Measurable D) (ρ : ℝ≥0∞) :
    ∫⁻ ω, ρ * (D ω : ℝ≥0∞) ∂P = ρ * ∑' m, survival P D m := by
  have hmeas : ∀ m : ℕ, MeasurableSet {ω | (m : ℕ∞) < D ω} := fun _ ↦ hD (MeasurableSet.of_discrete)
  have hpt : ∀ ω, (D ω : ℝ≥0∞) = ∑' m : ℕ, {ω | (m : ℕ∞) < D ω}.indicator 1 ω := by
    intro ω
    rw [enat_tsum (D ω)]
    congr 1
    funext m
    simp [Set.indicator]
  have hind : ∀ m : ℕ, Measurable ({ω | (m : ℕ∞) < D ω}.indicator (1 : Ω → ℝ≥0∞)) :=
    fun m ↦ measurable_one.indicator (hmeas m)
  calc ∫⁻ ω, ρ * (D ω : ℝ≥0∞) ∂P
      = ∫⁻ ω, ∑' m : ℕ, ρ * {ω | (m : ℕ∞) < D ω}.indicator 1 ω ∂P :=
        lintegral_congr fun ω ↦ by rw [hpt ω, ENNReal.tsum_mul_left]
    _ = ∑' m : ℕ, ∫⁻ ω, ρ * {ω | (m : ℕ∞) < D ω}.indicator 1 ω ∂P :=
        lintegral_tsum fun m ↦ ((hind m).const_mul ρ).aemeasurable
    _ = ∑' m : ℕ, ρ * survival P D m := by
        congr 1
        funext m
        rw [lintegral_const_mul ρ (hind m), lintegral_indicator_one (hmeas m)]
        rfl
    _ = ρ * ∑' m, survival P D m := ENNReal.tsum_mul_left

/-- The dwell is at least one release: `E[ρN] ≥ ρ`. -/
theorem mean_ge (hD : Measurable D) (hD1 : ∀ᵐ ω ∂P, 1 ≤ D ω) (ρ : ℝ≥0∞) :
    ρ ≤ ∫⁻ ω, ρ * (D ω : ℝ≥0∞) ∂P := by
  rw [mean_eq P hD]
  calc ρ = ρ * survival P D 0 := by rw [survival_zero P hD1, mul_one]
    _ ≤ ρ * ∑' m, survival P D m := by gcongr; exact ENNReal.le_tsum 0

omit [IsProbabilityMeasure P] in
theorem hazard_le_one (m : ℕ) : hazard P D m ≤ 1 := by
  unfold hazard
  apply ENNReal.div_le_of_le_mul
  rw [one_mul]
  apply measure_mono
  intro ω h
  simp only [Set.mem_ofPred_eq] at h ⊢
  exact h.ge

theorem survival_succ_eq_mul (hD : Measurable D) (m : ℕ)
    (hne : survival P D m ≠ 0) :
    survival P D (m + 1) = survival P D m * (1 - hazard P D (m + 1)) := by
  have ha : survival P D m = P {ω | ((m + 1 : ℕ) : ℕ∞) ≤ D ω} := by
    unfold survival; rw [lt_set_eq]
  have htop : survival P D m ≠ ⊤ := measure_ne_top _ _
  rw [survival_succ P hD]
  unfold hazard
  rw [← ha, ENNReal.mul_sub (fun _ _ ↦ htop), mul_one, ENNReal.mul_div_cancel hne htop]

/-- **(3), lower hazard.** If every surviving-release hazard is at least `π_* > 0`, survival is at
most `(1 − π_*)^m` and the mean dwell at most `ρ/π_*`; the bound is informative for `π_* > 0`. -/
theorem lower_hazard (hD : Measurable D) (hD1 : ∀ᵐ ω ∂P, 1 ≤ D ω) {π : ℝ≥0∞}
    (hh : ∀ ℓ : ℕ, 1 ≤ ℓ → P {ω | (ℓ : ℕ∞) ≤ D ω} ≠ 0 → π ≤ hazard P D ℓ) (ρ : ℝ≥0∞) :
    (∀ m, survival P D m ≤ (1 - π) ^ m) ∧ ∫⁻ ω, ρ * (D ω : ℝ≥0∞) ∂P ≤ ρ * π⁻¹ := by
  have hsurv : ∀ m, survival P D m ≤ (1 - π) ^ m := by
    intro m
    induction m with
    | zero => rw [survival_zero P hD1, pow_zero]
    | succ m ih =>
      by_cases hne : survival P D m = 0
      · rw [survival_zero_after P hD hne (m + 1) (Nat.le_succ m)]; exact bot_le
      · have ha : survival P D m = P {ω | ((m + 1 : ℕ) : ℕ∞) ≤ D ω} := by
          unfold survival; rw [lt_set_eq]
        rw [survival_succ_eq_mul P hD m hne, pow_succ]
        exact mul_le_mul' ih (tsub_le_tsub_left (hh (m + 1) (by omega) (ha ▸ hne)) 1)
  have hπ1 : π ≤ 1 := by
    have h1 : P {ω | ((1 : ℕ) : ℕ∞) ≤ D ω} ≠ 0 := by
      have := survival_zero P hD1
      unfold survival at this
      rw [← lt_set_eq D 0, this]
      exact one_ne_zero
    exact (hh 1 le_rfl h1).trans (hazard_le_one P 1)
  refine ⟨hsurv, ?_⟩
  rw [mean_eq P hD]
  gcongr
  calc ∑' m, survival P D m ≤ ∑' m, (1 - π) ^ m := ENNReal.tsum_le_tsum hsurv
    _ = (1 - (1 - π))⁻¹ := ENNReal.tsum_geometric _
    _ = π⁻¹ := by rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top hπ1]

/-- **(3), upper hazard.** If every surviving-release hazard is at most `π^* > 0`, survival is at
least `(1 − π^*)^m` and the mean dwell at least `ρ/π^*` (infinite when `π^* = 0`). -/
theorem upper_hazard (hD : Measurable D) (hD1 : ∀ᵐ ω ∂P, 1 ≤ D ω) {π : ℝ≥0∞}
    (hh : ∀ ℓ : ℕ, 1 ≤ ℓ → P {ω | (ℓ : ℕ∞) ≤ D ω} ≠ 0 → hazard P D ℓ ≤ π) (ρ : ℝ≥0∞) :
    (∀ m, (1 - π) ^ m ≤ survival P D m) ∧ ρ * π⁻¹ ≤ ∫⁻ ω, ρ * (D ω : ℝ≥0∞) ∂P := by
  have hsurv : ∀ m, (1 - π) ^ m ≤ survival P D m := by
    intro m
    induction m with
    | zero => rw [survival_zero P hD1, pow_zero]
    | succ m ih =>
      by_cases hne : survival P D m = 0
      · rw [hne, nonpos_iff_eq_zero] at ih
        rw [pow_succ, ih, zero_mul]
        exact bot_le
      · have ha : survival P D m = P {ω | ((m + 1 : ℕ) : ℕ∞) ≤ D ω} := by
          unfold survival; rw [lt_set_eq]
        rw [survival_succ_eq_mul P hD m hne, pow_succ]
        exact mul_le_mul' ih (tsub_le_tsub_left (hh (m + 1) (by omega) (ha ▸ hne)) 1)
  refine ⟨hsurv, ?_⟩
  rw [mean_eq P hD]
  gcongr
  calc π⁻¹ ≤ (1 - (1 - π))⁻¹ := ENNReal.inv_le_inv.mpr tsub_tsub_le
    _ = ∑' m, (1 - π) ^ m := (ENNReal.tsum_geometric _).symm
    _ ≤ ∑' m, survival P D m := ENNReal.tsum_le_tsum hsurv

end
end MindFormal.A1029AttentionTiming
