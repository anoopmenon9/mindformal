import MindFormal.Chapters.Ch17.KindRecovery
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.PartnerInformation
noncomputable section
open Set MeasureTheory Function
open scoped BigOperators

/-- Conditioning on the finite private kind derives the feature mixture.
Here mu is any actual conditional record law, not a constructed experiment.
Calibration states the feature mean on each kind, never the mixture identity. -/
theorem kind_mixture {Ω K F : Type*} [MeasurableSpace Ω]
    [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure Ω) (kind : Ω → K) (measurable_kind : Measurable kind)
    (feature : Ω → F) (integrable_feature : Integrable feature μ)
    (column : K → F)
    (calibrated : ∀ k, (∫ z in {z | kind z = k}, feature z ∂μ) = μ.real {z | kind z = k} • column k) :
    (∫ z, feature z ∂μ) = ∑ k, μ.real {z | kind z = k} • column k := by
  classical
  have hm (k : K) : MeasurableSet {z | kind z = k} := measurable_kind (measurableSet_singleton k)
  have hd : Pairwise (Disjoint on (fun k : K ↦ {z | kind z = k})) := by
    intro i j hij
    change Disjoint {z | kind z = i} {z | kind z = j}
    rw [Set.disjoint_left]
    intro z hi hj
    exact hij (hi.symm.trans hj)
  have cover : (⋃ k : K, {z | kind z = k}) = univ := by
    ext z
    simp
  have he := integral_iUnion_fintype hm hd (fun k ↦ integrable_feature.integrableOn)
  rw [cover, setIntegral_univ] at he
  exact he.trans (Finset.sum_congr rfl (fun k _ ↦ calibrated k))

/-- In the calibrated finite-kind corner, the posterior vector, its feature
mixture, the pseudoinverse and the projected probability estimate are all
derived. The only prediction-error premise concerns the declared feature read. -/
theorem calibrated_kind_recovery {Ω K E F : Type*} [MeasurableSpace Ω]
    [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (B : OrthonormalBasis K ℝ E) (Q : E →ₗ[ℝ] F) {s : ℝ} (hs : 0 < s)
    (singular : ∀ x, s*‖x‖ ≤ ‖Q x‖)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (kind : Ω → K)
    (measurable_kind : Measurable kind) (feature : Ω → F)
    (integrable_feature : Integrable feature μ)
    (calibrated : ∀ k, (∫ z in {z | kind z = k}, feature z ∂μ) =
      μ.real {z | kind z = k} • Q (B k))
    (yhat : F) (ε : ℝ) (prediction : ‖yhat-(∫ z, feature z ∂μ)‖ ≤ ε) :
    let p := ∑ k, μ.real {z | kind z = k} • B k
    let Δ := convexHull ℝ (Set.range (fun k ↦ B k))
    (∫ z, feature z ∂μ) = Q p ∧ p ∈ Δ ∧
    ∃ inverse : F →ₗ[ℝ] E,
      (∀ x, inverse (Q x) = x) ∧ (∀ y, ‖inverse y‖ ≤ ‖y‖/s) ∧
      ∃ phat ∈ Δ, ‖inverse yhat-phat‖ = ⨅ w : Δ, ‖inverse yhat-w‖ ∧
        ‖phat-p‖ ≤ ε/s := by
  classical
  dsimp only
  let Δ := convexHull ℝ (Set.range (fun k ↦ B k))
  have hmean := kind_mixture μ kind measurable_kind feature integrable_feature
    (fun k ↦ Q (B k)) calibrated
  have hmean' : (∫ z, feature z ∂μ) = Q (∑ k, μ.real {z | kind z = k} • B k) := by
    rw [map_sum]
    simp only [map_smul]
    exact hmean
  have hsum : ∑ k, μ.real {z | kind z = k} = 1 := by
    have h := sum_measureReal_preimage_singleton (μ := μ) Finset.univ
      (fun k _ ↦ measurable_kind (measurableSet_singleton k))
    have he (k : K) : kind ⁻¹' {k} = {z | kind z = k} := by ext z; simp
    simpa [he] using h
  have hmem : (∑ k, μ.real {z | kind z = k} • B k) ∈ Δ :=
    (convex_convexHull ℝ (Set.range (fun k ↦ B k))).sum_mem
      (fun _ _ ↦ measureReal_nonneg) hsum
      (fun k _ ↦ subset_convexHull ℝ (Set.range (fun k ↦ B k)) ⟨k,rfl⟩)
  obtain ⟨inverse,hleft,hnorm,hproject⟩ := full_rank_recovery Q hs singular
  have hne : Δ.Nonempty := ⟨_,hmem⟩
  have hc : IsClosed Δ := (Set.finite_range (fun k ↦ B k)).isClosed_convexHull ℝ
  obtain ⟨phat,hphat,hmin,herr⟩ := hproject Δ hne hc (convex_convexHull _ _) _ hmem yhat ε
    (hmean' ▸ prediction)
  exact ⟨hmean',hmem,inverse,hleft,hnorm,phat,hphat,hmin,herr⟩

/-- The rank obstruction supplies its actual two probability vectors; the
same tested features still fix every payoff in their row span. -/
theorem payoff_quotient {K R : Type*} [Fintype K] [Fintype R]
    (Q : Matrix R K ℝ) (constantRow : R) (constant : ∀ k, Q constantRow k = 1)
    (rank_deficient : ¬ Function.Injective Q.mulVec)
    (p : K → ℝ) (positive : ∀ k, 0 < p k) (normalized : ∑ k, p k = 1) :
    (∃ pplus pminus : K → ℝ,
      pplus ≠ pminus ∧ (∀ k, 0 < pplus k ∧ 0 < pminus k) ∧
      (∑ k, pplus k) = 1 ∧ (∑ k, pminus k) = 1 ∧ Q.mulVec pplus = Q.mulVec pminus) ∧
    ∀ (weights : R → ℝ) (u v : K → ℝ), Q.mulVec u = Q.mulVec v →
      ∑ k, (∑ r, weights r*Q r k)*u k = ∑ k, (∑ r, weights r*Q r k)*v k := by
  exact ⟨indistinguishable_kinds Q constantRow constant rank_deficient p positive normalized,
    fun weights u v h ↦ payoff_from_features Q weights u v h⟩

end
end MindFormal.PartnerInformation
