import MindFormal.Tools.CompanionExchange.GaussianMixture
import Mathlib.MeasureTheory.Measure.Support

set_option linter.style.header false

namespace MindFormal.CompanionExchange
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq

variable {X Ω J : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [Finite J]
  {ν : Measure X} [IsProbabilityMeasure ν] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [Finite J] in
theorem gaussian_vector_covariance (F : X → Ω → J → ℝ) (Q : X → ℝ≥0)
    (hF : ∀ j, Measurable (fun z : X × Ω ↦ F z.1 z.2 j)) (hQ : Measurable Q)
    (hlaw : ∀ x j, HasLaw (fun ω ↦ F x ω j) (gaussianReal 0 (Q x)) μ)
    (hi : ∀ x, iIndepFun (fun j ω ↦ F x ω j) μ)
    (M : ℝ) (hb : ∀ x, (Q x : ℝ) ≤ M) (i j : J) :
    cov[fun z ↦ F z.1 z.2 i, fun z ↦ F z.1 z.2 j; ν.prod μ] =
      if i = j then ∫ x, (Q x : ℝ) ∂ν else 0 := by
  classical
  have hm (k : J) := gaussian_mixture_moments (ν := ν)
    (fun x ω ↦ F x ω k) Q (hF k) hQ (fun x ↦ hlaw x k) M hb
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, covariance_self (hF i).aemeasurable]
    exact (hm i).2.2
  · have hmem (k : J) : MemLp (fun z : X × Ω ↦ F z.1 z.2 k) 2 (ν.prod μ) := (hm k).1
    rw [ite_eq_right hij, covariance_eq_sub (hmem i) (hmem j), (hm i).2.1, (hm j).2.1,
      mul_zero, sub_zero, integral_prod _ ((hmem i).integrable_mul (hmem j))]
    have hf (x : X) : (∫ ω, F x ω i * F x ω j ∂μ) = 0 := by
      have hh := ((hi x).indepFun hij).integral_mul_eq_mul_integral
        (hlaw x i).aemeasurable.aestronglyMeasurable
        (hlaw x j).aemeasurable.aestronglyMeasurable
      dsimp only [Pi.mul_apply] at hh
      have h0 : (∫ ω, F x ω i ∂μ) = 0 := by simpa using (hlaw x i).integral_eq
      rw [h0, zero_mul] at hh
      exact hh
    change (∫ x, (∫ ω, F x ω i * F x ω j ∂μ) ∂ν) = 0
    simp only [hf, integral_zero]

/-- An independent centered Gaussian fiber with strictly positive clock
has full support in every finite source dimension. Product integration
preserves positivity even for a singular mixing distribution. -/
theorem gaussian_vector_open (F : X → Ω → J → ℝ) (Q : X → ℝ≥0)
    (hF : Measurable (fun z : X × Ω ↦ F z.1 z.2))
    (hlaw : ∀ x j, HasLaw (fun ω ↦ F x ω j) (gaussianReal 0 (Q x)) μ)
    (hi : ∀ x, iIndepFun (fun j ω ↦ F x ω j) μ)
    (hQ : ∀ x, Q x ≠ 0) (U : Set (J → ℝ)) (hU : IsOpen U) (hn : U.Nonempty) :
    0 < (ν.prod μ) {z | F z.1 z.2 ∈ U} := by
  let _ := Fintype.ofFinite J
  let A : Set (X × Ω) := {z | F z.1 z.2 ∈ U}
  have hA : MeasurableSet A := hF hU.measurableSet
  have hp (x : X) : μ {ω | F x ω ∈ U} ≠ 0 := by
    let : Measure.IsOpenPosMeasure (gaussianReal 0 (Q x)) :=
      (gaussianReal_absolutelyContinuous' 0 (hQ x)).isOpenPosMeasure
    have hpos : 0 < (Measure.pi (fun _ : J ↦ gaussianReal 0 (Q x))) U :=
      hU.measure_pos _ hn
    have hj := (hi x).hasLaw_pi (hlaw x)
    rw [← hj.map_eq, Measure.map_apply_of_aemeasurable hj.aemeasurable
      hU.measurableSet] at hpos
    exact hpos.ne'
  apply pos_iff_ne_zero.mpr
  intro hz
  change (ν.prod μ) A = 0 at hz
  rw [Measure.prod_apply hA] at hz
  have he := (lintegral_eq_zero_iff (measurable_measure_prodMk_left hA)).mp hz
  obtain ⟨x, hx⟩ := he.exists
  exact hp x hx

end
end MindFormal.CompanionExchange
