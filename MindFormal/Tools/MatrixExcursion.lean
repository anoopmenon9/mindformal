import MindFormal.Tools.ExcursionEvent
import MindFormal.Tools.BrownianData
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

/-- 02.20 RP6--RP7: the source-coordinate union allowance for a finite
supplied Brownian family. Zero horizon has exactly zero allowance. -/
def sourceExcursionFailure {J : Type*} [Fintype J] (H : ℝ≥0) (a : J → ℝ) : ℝ :=
  if H = 0 then 0 else ∑ j, 2*Real.exp (-(a j)^2/(2*H))

/-- 02.20 RP7, constant matrix loading: bounding each source path by a_j
bounds row i by sum_j |matrix_ij|*a_j. Finite sources suffice, with no
independence or Brownian assumption for this deterministic implication.
This is a valid conservative matrix estimate even for correlated sources;
it does not identify a row variance with a Euclidean matrix-row norm. -/
theorem constantLoading_excursion {Ω I J : Type*} [Fintype J]
    (matrix : I → J → ℝ) (B : J → ℝ≥0 → Ω → ℝ) (a : J → ℝ)
    (H : ℝ≥0) (z : Ω) (hb : ∀ j t, t ≤ H → |B j t z| ≤ a j)
    (t : ℝ≥0) (ht : t ≤ H) (i : I) :
    |constantLoading matrix B t z i| ≤ ∑ j, |matrix i j| * a j := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun j _ ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb j t ht) (abs_nonneg _)

/-- 02.20 RP6--RP7, source union with zero horizon: on a probability space,
finite supplied Brownian sources and positive source allowances give failure
probability <=sourceExcursionFailure. H is any nonnegative horizon; no
independence, event measurability or filtration condition is assumed. -/
theorem source_excursion_failure {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (B : J → ℝ≥0 → Ω → ℝ)
    (hB : ∀ j, IsBrownianReal (B j) μ) (H : ℝ≥0) (a : J → ℝ)
    (ha : ∀ j, 0 < a j) :
    μ.real {z | ¬ ∀ j t, t ≤ H → |B j t z| ≤ a j} ≤ sourceExcursionFailure H a := by
  by_cases hH : H = 0
  · subst H
    have hz := brownian_excursion_zero_horizon B hB (fun _ ↦ 1) a (fun j ↦ (ha j).le)
    simp only [one_mul] at hz
    simp only [sourceExcursionFailure, ite_true, measureReal_def, hz, ENNReal.toReal_zero,
      le_refl]
  · have hb := brownian_excursion_union B hB H (lt_of_le_of_ne zero_le (Ne.symm hH))
      (fun _ ↦ 1) a (fun _ ↦ by norm_num) (fun j ↦ (ha j).le) (fun j _ ↦ ha j)
    simpa [sourceExcursionFailure, hH, excursionFailure] using hb

/-- 02.12, D12: constant noise, a fixed matrix loading of a finite Brownian family strongly
adapted to the filtration. -/
structure ConstantNoise {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration ℝ≥0 mΩ) (I J : Type*) where
  matrix : I → J → ℝ
  brownian : J → ℝ≥0 → Ω → ℝ
  isBrownian : ∀ j, IsBrownianReal (brownian j) μ
  adapted : ∀ j, StronglyAdapted ℱ (brownian j)

/-- 02.12 D12, 02.20 RP6--RP7: constant noise meets the interface. Its loaded paths are
continuous, start at zero and are adapted; each row strays at most the sum of its absolute
coefficients times the source levels, outside the source union's failure. The bell-curve law
of the Brownian family enters the project only here. -/
def ConstantNoise.driver {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J] {μ : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (L : ConstantNoise μ ℱ I J) : NoiseDriver μ ℱ I J where
  path := constantLoading L.matrix L.brownian
  continuous := constantLoading_continuous L.matrix L.brownian L.isBrownian
  zero := constantLoading_zero L.matrix L.brownian L.isBrownian
  adapted := constantLoading_adapted ℱ L.matrix L.brownian L.adapted
  allow a i := ∑ j, |L.matrix i j| * a j
  failure := sourceExcursionFailure
  stray H a ha := by
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
      (source_excursion_failure L.brownian L.isBrownian H a ha)
    intro z hz hs
    exact hz fun t ht i ↦ constantLoading_excursion L.matrix L.brownian a H z hs t ht i

/-- 02.12: the constant case, the one built case of noise. -/
abbrev constantCase (Ω I J : Type*) [MeasurableSpace Ω] [Fintype J] : NoiseCase Ω I J where
  Data μ ℱ := ConstantNoise μ ℱ I J
  driver L := L.driver

/-- 02.20 RP7/RP10: construct ONE measurable event combining the stray bound of any noise
meeting the interface, a measurable world-input event of mass >=1-epsilon_u and a measurable
full-measure construction event A. On it every coordinate of the driver stays within its
allowance at the given levels. Its mass is >=1-min(1,epsilon_u+the driver's failure). No
measurable supremum premise is needed; a measurable failure envelope is constructed. -/
theorem noise_excursion_event {Ω I J : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    (ξ : NoiseDriver μ ℱ I J) (H : ℝ≥0) (a : J → ℝ) (ha : ∀ j, 0 < a j)
    (world A : Set Ω) (hworld : MeasurableSet world) (hA : MeasurableSet A)
    (hAe : ∀ᵐ z ∂μ, z ∈ A) {εu : ℝ} (hwm : 1 - εu ≤ μ.real world) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ world ∩ A ∧
      1-min 1 (εu+ξ.failure H a) ≤ μ.real good ∧
      ∀ z ∈ good, ∀ t ≤ H, ∀ i, |ξ.path t z i| ≤ ξ.allow a i := by
  let fail : Set Ω := {z | ¬ ∀ t, t ≤ H → ∀ i, |ξ.path t z i| ≤ ξ.allow a i}
  let bad := toMeasurable μ fail
  have hbad : MeasurableSet bad := measurableSet_toMeasurable _ _
  have hbm : μ.real bad ≤ ξ.failure H a := by
    simpa only [bad, measureReal_def, measure_toMeasurable] using ξ.stray H a ha
  have ham : μ.real Aᶜ = 0 := by
    rw [measureReal_def, show μ Aᶜ = 0 from ae_iff.mp hAe, ENNReal.toReal_zero]
  have hwmc : μ.real worldᶜ ≤ εu := by
    have hh := probReal_add_probReal_compl (μ := μ) hworld
    linarith
  let good := (bad ∪ worldᶜ ∪ Aᶜ)ᶜ
  have hgm : MeasurableSet good := ((hbad.union hworld.compl).union hA.compl).compl
  have hfail : μ.real goodᶜ ≤ εu+ξ.failure H a := by
    rw [show goodᶜ = bad ∪ worldᶜ ∪ Aᶜ from compl_compl _]
    have hu := measureReal_union_le (μ := μ) (bad ∪ worldᶜ) Aᶜ
    have hv := measureReal_union_le (μ := μ) bad worldᶜ
    linarith
  refine ⟨good, hgm, ?_, ?_, ?_⟩
  · intro z hz
    simp only [good, mem_compl_iff, mem_union, not_or, not_not] at hz
    exact ⟨hz.1.2, hz.2⟩
  · by_cases he : 1 ≤ εu+ξ.failure H a
    · rw [min_eq_left he, sub_self]
      exact measureReal_nonneg
    · rw [min_eq_right (le_of_not_ge he)]
      have hh := probReal_add_probReal_compl (μ := μ) hgm
      linarith
  · intro z hz t ht i
    have hnot : z ∉ bad := fun h ↦ hz (Or.inl (Or.inl h))
    have hf : z ∉ fail := fun h ↦ hnot (subset_toMeasurable μ fail h)
    simp only [fail, mem_ofPred_eq, not_not] at hf
    exact hf t ht i

end
end MindFormal
