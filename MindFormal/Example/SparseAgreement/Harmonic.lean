import MindFormal.Tools.SparseAgreement.Population
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.PSeries
set_option linter.style.header false

/-! The harmonic counting corner is a constructed probability law.
Its first transfer is finite on every outcome, but has infinite mean. -/

namespace MindFormal.SparseAgreement
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Topology ENNReal NNReal

def harmonicHazard (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2)

theorem harmonic_product (m : ℕ) :
    survivalProduct harmonicHazard m = 1 / ((m : ℝ) + 1) := by
  induction m with
  | zero => norm_num [survivalProduct]
  | succ m ih =>
    rw [survivalProduct, Finset.prod_range_succ]
    change survivalProduct harmonicHazard m * (1 - harmonicHazard m) = _
    rw [ih, harmonicHazard, Nat.cast_add, Nat.cast_one]
    have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp [h1, h2]
    ring

def harmonicMass (k : ℕ) : ℝ := 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))

theorem harmonicMass_nonneg (k : ℕ) : 0 ≤ harmonicMass k := by
  unfold harmonicMass
  positivity

theorem harmonicMass_partial (m : ℕ) :
    (∑ k ∈ Finset.range m, harmonicMass k) = 1 - 1 / ((m : ℝ) + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, harmonicMass, Nat.cast_add, Nat.cast_one]
    have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp [h1, h2]
    ring

def harmonicLaw : PMF ℕ :=
  ⟨fun k ↦ ENNReal.ofReal (harmonicMass k), by
    apply (ENNReal.hasSum_iff_tendsto_nat 1).mpr
    have ht : Tendsto (fun m : ℕ ↦ 1 - 1 / ((m : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have he := ENNReal.tendsto_ofReal ht
    simp only [ENNReal.ofReal_one] at he
    convert he using 1
    ext m
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ harmonicMass_nonneg k),
      harmonicMass_partial]⟩

def harmonicSurvivors (m : ℕ) : Set ℕ := {k | m ≤ k}

theorem harmonic_survival_mass (m : ℕ) :
    harmonicLaw.toMeasure.real (harmonicSurvivors m) = 1 / ((m : ℝ) + 1) := by
  have hset : harmonicSurvivors m = (↑(Finset.range m) : Set ℕ)ᶜ := by
    ext k
    simp [harmonicSurvivors]
  rw [hset, measureReal_compl (Finset.measurableSet _), probReal_univ,
    Measure.real, PMF.toMeasure_apply_finset]
  change 1 - (∑ k ∈ Finset.range m, ENNReal.ofReal (harmonicMass k)).toReal = _
  rw [ENNReal.toReal_sum (fun k _ ↦ ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (harmonicMass_nonneg _)]
  rw [harmonicMass_partial]
  ring

theorem harmonic_actual_hazard (k : ℕ) :
    populationHazard harmonicLaw.toMeasure harmonicSurvivors k = harmonicHazard k := by
  have hm : Antitone harmonicSurvivors := fun _ _ hab _ hω ↦ hab.trans hω
  rw [populationHazard, measureReal_sdiff (hm (Nat.le_succ k)) (by measurability),
    harmonic_survival_mass, harmonic_survival_mass, harmonicHazard, Nat.cast_succ]
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

theorem harmonic_almost_sure_infinite_mean :
    harmonicLaw.toMeasure (⋂ m, harmonicSurvivors m) = 0 ∧
    (∫⁻ k, extendedWait harmonicSurvivors k ∂harmonicLaw.toMeasure) = ⊤ ∧
    (∀ k, extendedWait harmonicSurvivors k = (k + 1 : ℕ)) := by
  have he : (⋂ m, harmonicSurvivors m) = ∅ := by
    ext k
    simp only [mem_iInter, harmonicSurvivors, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact fun h ↦ (Nat.not_succ_le_self k) (h (k + 1))
  refine ⟨by rw [he, measure_empty], ?_, ?_⟩
  · rw [lintegral_extendedWait (fun _ ↦ by measurability)]
    have hmeasure (m : ℕ) : harmonicLaw.toMeasure (harmonicSurvivors m) =
        ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
      exact (ofReal_measureReal).symm.trans (congrArg ENNReal.ofReal (harmonic_survival_mass m))
    simp_rw [hmeasure]
    change (∑' m : ℕ, ((Real.toNNReal (1 / ((m : ℝ) + 1))) : ENNReal)) = ⊤
    rw [ENNReal.tsum_coe_eq_top_iff_not_summable_coe]
    simp only [Real.coe_toNNReal _ (by positivity : 0 ≤ 1 / ((_ : ℕ) + 1 : ℝ))]
    exact (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ ↦ by positivity)).mpr
      Real.tendsto_sum_range_one_div_nat_succ_atTop
  · intro k
    apply extendedWait_eq_first_hit
    intro m
    simp only [harmonicSurvivors, mem_ofPred_eq]
    omega

end
end MindFormal.SparseAgreement
