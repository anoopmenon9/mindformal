/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.DeterministicBrownianShift.FiniteEnergyControl
import MindFormal.Tools.BrownianRestart
set_option linter.style.header false

/-! Paper 2, long-run attention, (10): after any fixed time `s`, the original sources' increments
stay within `r` of Lipschitz zero-start controls `c` through `L` with probability at least the
explicit Cameron–Martin price `q(L, r)^{2|J|} e^{−L Σ K_j²}`, independently of everything known
at `s`. The tube is read on the rational times of `[0, L]`, so it is an event known at `s + L`. -/

namespace MindFormal.A1043LongRunAttention
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : J → ℝ≥0 → Ω → ℝ}

/-- The set of source paths whose values at the rational times of `[0, L]` lie within `r` of the
controls `c`. -/
def pathTube (c : J → ℝ → ℝ) (L : ℝ≥0) (r : ℝ) : Set (J → ℝ≥0 → ℝ) :=
  {f | ∀ j, ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ L → |f j (q : ℝ).toNNReal - c j q| ≤ r}

omit [Fintype J] in
theorem pathTube_measurable [Countable J] (c : J → ℝ → ℝ) (L : ℝ≥0) (r : ℝ) :
    MeasurableSet (pathTube c L r) := by
  simp only [pathTube, ofPred_forall]
  refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun q ↦
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact measurableSet_le (by fun_prop) measurable_const

/-- The source tube after `s`: every source increment within `r` of its control at every rational
time of `[0, L]`. -/
def srcTube (B : J → ℝ≥0 → Ω → ℝ) (c : J → ℝ → ℝ) (L : ℝ≥0) (r : ℝ) (s : ℝ≥0) : Set Ω :=
  BrownianFiltration.future B s ⁻¹' pathTube c L r

omit [MeasurableSpace Ω] [Fintype J] in
theorem mem_srcTube {c : J → ℝ → ℝ} {L : ℝ≥0} {r : ℝ} {s : ℝ≥0} {ω : Ω} :
    ω ∈ srcTube B c L r s ↔ ∀ j, ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ L →
      |B j (s + (q : ℝ).toNNReal) ω - B j s ω - c j q| ≤ r := Iff.rfl

omit [Fintype J] [IsProbabilityMeasure μ] in
/-- The tube is known at `s + L`. -/
theorem srcTube_measurable [Countable J] (hB : BrownianFiltration μ ℱ B)
    (c : J → ℝ → ℝ) (L : ℝ≥0) (r : ℝ)
    (s : ℝ≥0) : MeasurableSet[ℱ (s + L)] (srcTube B c L r s) := by
  have he : srcTube B c L r s = ⋂ j, ⋂ q : ℚ, ⋂ (_ : 0 ≤ (q : ℝ)), ⋂ (_ : (q : ℝ) ≤ L),
      {ω | |B j (s + (q : ℝ).toNNReal) ω - B j s ω - c j q| ≤ r} := by
    ext ω; simp [mem_srcTube]
  rw [he]
  refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun q ↦
    MeasurableSet.iInter fun hq0 ↦ MeasurableSet.iInter fun hqL ↦ ?_
  have h1 : s + (q : ℝ).toNNReal ≤ s + L := by
    gcongr; exact Real.toNNReal_le_iff_le_coe.mpr hqL
  have h2 : s ≤ s + L := le_add_of_nonneg_right L.coe_nonneg
  have hg : Measurable[ℱ (s + L)]
      (fun ω ↦ |B j (s + (q : ℝ).toNNReal) ω - B j s ω - c j q|) :=
    (continuous_abs.measurable.comp ((continuous_sub_right (c j q)).measurable.comp
      (continuous_sub.measurable.comp ((hB.measurable_le j h1).prodMk
        (hB.measurable_le j h2)))))
  exact hg measurableSet_Iic

/-- The explicit price `q(L, r)^{2|J|} e^{−L Σ K_j²}`. -/
def tubePrice (J : Type*) [Fintype J] (L : ℝ≥0) (r : ℝ) (K : J → ℝ≥0) : ℝ :=
  BrownianAbsorption.lowerFactor (BrownianAbsorption.ell L r) ^ (2 * Fintype.card J) *
    Real.exp (-((L : ℝ) * ∑ j, (K j : ℝ) ^ 2))

theorem tubePrice_pos {L : ℝ≥0} (hL : 0 < L) {r : ℝ} (hr : 0 < r) (K : J → ℝ≥0) :
    0 < tubePrice J L r K :=
  mul_pos (pow_pos (BrownianAbsorption.lowerFactor_pos
    (BrownianAbsorption.ell_pos (by exact_mod_cast hL) hr)) _) (Real.exp_pos _)

/-- **The price at time zero.** For Lipschitz zero-start controls the source paths lie in the
rational tube with at least the explicit price. -/
theorem path_tube (hB : BrownianFiltration μ ℱ B) {L : ℝ≥0} (hL : 0 < L) (c : J → ℝ → ℝ)
    (K : J → ℝ≥0) (hlip : ∀ j, LipschitzWith (K j) (c j)) (h0 : ∀ j, c j 0 = 0) {r : ℝ}
    (hr : 0 < r) :
    tubePrice J L r K ≤ μ.real ((fun ω j t ↦ B j t ω) ⁻¹' pathTube c L r) := by
  have hac : ∀ j, AbsolutelyContinuousOnInterval (c j) 0 (L : ℝ) := fun j ↦
    ((hlip j).lipschitzOnWith).absolutelyContinuousOnInterval
  have hbd : ∀ j x, ‖deriv (c j) x‖ ≤ K j := fun j x ↦ norm_deriv_le_of_lipschitz (hlip j)
  have hmem : ∀ j, MemLp (deriv (c j)) 2 (volume.restrict (Ioc (0 : ℝ) (L : ℝ))) := fun j ↦
    MemLp.of_bound (measurable_deriv (c j)).aestronglyMeasurable (K j)
      (Filter.Eventually.of_forall (hbd j))
  obtain ⟨-, hbound⟩ := DeterministicBrownianShift.Joint.absolutelyContinuous_tube_lower_bound
    hB hL c hac h0 hmem hr
  have henergy : (∫ s in Ioc (0 : ℝ) (L : ℝ), ∑ j, (deriv (c j) s) ^ 2) ≤
      (L : ℝ) * ∑ j, (K j : ℝ) ^ 2 := by
    have hn := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0 : ℝ) (L : ℝ))
      (f := fun s ↦ ∑ j, (deriv (c j) s) ^ 2) (C := ∑ j, (K j : ℝ) ^ 2) measure_Ioc_lt_top
      (fun x _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h := hbd j x
        rw [Real.norm_eq_abs] at h
        nlinarith [abs_nonneg (deriv (c j) x), sq_abs (deriv (c j) x)])
    rw [Real.volume_real_Ioc_of_le L.coe_nonneg, sub_zero] at hn
    linarith [le_abs_self (∫ s in Ioc (0 : ℝ) (L : ℝ), ∑ j, (deriv (c j) s) ^ 2),
      (Real.norm_eq_abs _).symm.le.trans hn]
  have hsub : {ω | ∀ j, ∀ t ≤ L, |B j t ω - c j (t : ℝ)| < r} ⊆
      (fun ω j t ↦ B j t ω) ⁻¹' pathTube c L r := by
    intro ω hω j q hq0 hqL
    have ht : (q : ℝ).toNNReal ≤ L := Real.toNNReal_le_iff_le_coe.mpr hqL
    have h := (hω j _ ht).le
    rwa [Real.coe_toNNReal _ hq0] at h
  have hexp : Real.exp (-((L : ℝ) * ∑ j, (K j : ℝ) ^ 2)) ≤
      Real.exp (-(∫ s in Ioc (0 : ℝ) (L : ℝ), ∑ j, (deriv (c j) s) ^ 2)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hq : 0 ≤ BrownianAbsorption.lowerFactor (BrownianAbsorption.ell L r) ^
      (2 * Fintype.card J) := (pow_pos (BrownianAbsorption.lowerFactor_pos
        (BrownianAbsorption.ell_pos (by exact_mod_cast hL) hr)) _).le
  calc tubePrice J L r K
      ≤ BrownianAbsorption.lowerFactor (BrownianAbsorption.ell L r) ^ (2 * Fintype.card J) *
          Real.exp (-(∫ s in Ioc (0 : ℝ) (L : ℝ), ∑ j, (deriv (c j) s) ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp hq
    _ ≤ _ := hbound
    _ ≤ _ := measureReal_mono hsub

/-- **(10) after a fixed time.** On every event known at `s`, the source tube after `s` has at
least the explicit price, conditionally: `price · Pr(A) ≤ Pr(A ∩ tube)`. -/
theorem srcTube_price (hB : BrownianFiltration μ ℱ B) {L : ℝ≥0} (hL : 0 < L) (c : J → ℝ → ℝ)
    (K : J → ℝ≥0) (hlip : ∀ j, LipschitzWith (K j) (c j)) (h0 : ∀ j, c j 0 = 0) {r : ℝ}
    (hr : 0 < r) (s : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    tubePrice J L r K * μ.real A ≤ μ.real (A ∩ srcTube B c L r s) := by
  have hS := pathTube_measurable c L r
  have hm : MeasurableSet[MeasurableSpace.comap (BrownianFiltration.future B s) inferInstance]
      (srcTube B c L r s) := ⟨pathTube c L r, hS, rfl⟩
  have hi : μ (A ∩ srcTube B c L r s) = μ A * μ (srcTube B c L r s) :=
    ((hB.future_indep s).symm.indepSet_of_measurableSet hA hm).measure_inter_eq_mul
  have hlaw : μ (srcTube B c L r s) = μ ((fun ω j t ↦ B j t ω) ⁻¹' pathTube c L r) := by
    unfold srcTube
    rw [← Measure.map_apply (hB.measurable_future s) hS,
      ← Measure.map_apply (Measurable.of_eval fun j ↦ Measurable.of_eval fun t ↦
        hB.measurable j t) hS, hB.map_future s, hB.map_paths]
  have h0p := path_tube hB hL c K hlip h0 hr
  have he : μ.real (A ∩ srcTube B c L r s) =
      μ.real A * μ.real ((fun ω j t ↦ B j t ω) ⁻¹' pathTube c L r) := by
    simp only [measureReal_def]
    rw [hi, ENNReal.toReal_mul, hlaw]
  calc tubePrice J L r K * μ.real A
      ≤ μ.real ((fun ω j t ↦ B j t ω) ⁻¹' pathTube c L r) * μ.real A :=
        mul_le_mul_of_nonneg_right h0p measureReal_nonneg
    _ = _ := by rw [he, mul_comm]

end
end MindFormal.A1043LongRunAttention
