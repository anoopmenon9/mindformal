import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- A finite product of integrable densities is the density of the
finite product measure. This also permits the two grid indices to remain
separate, while the resulting integral is over every increment coordinate. -/
theorem finite_product_density {I : Type*} [Fintype I] {E : I → Type*}
    [∀ i, MeasurableSpace (E i)] (μ ν : ∀ i, Measure (E i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (f : ∀ i, E i → ℝ) (hi : ∀ i, Integrable (f i) (ν i))
    (hn : ∀ i x, 0 ≤ f i x)
    (he : ∀ i, μ i = (ν i).withDensity (fun x ↦ ENNReal.ofReal (f i x))) :
    Measure.pi μ = (Measure.pi ν).withDensity (fun x ↦ ENNReal.ofReal (∏ i, f i (x i))) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod_dep (fun i ↦ (hi i).restrict))
      (ae_of_all _ (fun x ↦ Finset.prod_nonneg (fun i _ ↦ hn i (x i)))),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg]
  · apply Finset.prod_congr rfl
    intro i _
    rw [he i, withDensity_apply _ (hs i)]
    exact ofReal_integral_eq_lintegral_ofReal (hi i).restrict (ae_of_all _ (hn i))
  · intro i _
    exact integral_nonneg (hn i)

theorem product_gaussian_density {I : Type*} [Fintype I]
    (v : I → ℝ≥0) (hv : ∀ i, v i ≠ 0) :
    (Measure.pi fun i ↦ gaussianReal 0 (v i)) =
      volume.withDensity (fun z : I → ℝ ↦ ENNReal.ofReal (∏ i, gaussianPDFReal 0 (v i) (z i))) :=
  finite_product_density _ _ _ (fun i ↦ integrable_gaussianPDFReal 0 (v i))
    (fun i ↦ gaussianPDFReal_nonneg 0 (v i))
    (fun i ↦ gaussianReal_of_var_ne_zero 0 (hv i))

theorem double_product_gaussian_density {I J : Type*} [Fintype I] [Fintype J]
    (v : I → J → ℝ≥0) (hv : ∀ i j, v i j ≠ 0) :
    (Measure.pi fun i ↦ Measure.pi fun j ↦ gaussianReal 0 (v i j)) =
      volume.withDensity (fun z : I → J → ℝ ↦
        ENNReal.ofReal (∏ i, ∏ j, gaussianPDFReal 0 (v i j) (z i j))) := by
  exact finite_product_density (fun i ↦ Measure.pi fun j ↦ gaussianReal 0 (v i j))
    (fun _ ↦ (volume : Measure (J → ℝ))) (fun i z ↦ ∏ j, gaussianPDFReal 0 (v i j) (z j))
    (fun i ↦ Integrable.fintype_prod (fun j ↦ integrable_gaussianPDFReal 0 (v i j)))
    (fun i z ↦ Finset.prod_nonneg (fun j _ ↦ gaussianPDFReal_nonneg 0 (v i j) (z j)))
    (fun i ↦ product_gaussian_density (v i) (hv i))

theorem double_gaussian_probability_integral {I J : Type*} [Fintype I] [Fintype J]
    (v : I → J → ℝ≥0) (hv : ∀ i j, v i j ≠ 0)
    (A : Set (I → J → ℝ)) (hA : MeasurableSet A) :
    (Measure.pi fun i ↦ Measure.pi fun j ↦ gaussianReal 0 (v i j)).real A =
      ∫ z in A, ∏ i, ∏ j, gaussianPDFReal 0 (v i j) (z i j) := by
  have hi : Integrable (fun z : I → J → ℝ ↦ ∏ i, ∏ j, gaussianPDFReal 0 (v i j) (z i j)) volume :=
    Integrable.fintype_prod
    (fun i ↦ Integrable.fintype_prod (fun j ↦ integrable_gaussianPDFReal 0 (v i j)))
  have hn (z : I → J → ℝ) : 0 ≤ ∏ i, ∏ j, gaussianPDFReal 0 (v i j) (z i j) :=
    Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦ gaussianPDFReal_nonneg _ _ _
  rw [double_product_gaussian_density v hv, Measure.real, withDensity_apply _ hA,
    ← ofReal_integral_eq_lintegral_ofReal hi.restrict (ae_of_all _ hn),
    ENNReal.toReal_ofReal (integral_nonneg hn)]

end
end MindFormal.A699Shared
