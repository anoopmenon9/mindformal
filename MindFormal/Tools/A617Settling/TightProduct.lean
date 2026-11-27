import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.MeasureTheory.Constructions.Pi
set_option linter.style.header false

/-! Tightness under finite coordinate assembly and closed embeddings. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal

theorem tight_of_closed_embedding {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] [MeasurableSpace E] [MeasurableSpace F]
    {f : E → F} (hf : Topology.IsClosedEmbedding f) (hm : Measurable f)
    {S : Set (Measure E)} (ht : IsTightMeasureSet (Measure.map f '' S)) :
    IsTightMeasureSet S := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨K, hK, hb⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht ε hε
  refine ⟨f ⁻¹' K, hf.isCompact_preimage hK, fun μ hμ ↦ ?_⟩
  exact (Measure.le_map_apply hm.aemeasurable Kᶜ).trans (hb _ ⟨μ, hμ, rfl⟩)

/-- A finite collection of tight marginals controls the joint family;
no independence of the coordinates is required. -/
theorem tight_of_finite_coordinates {ι : Type*} [Finite ι]
    {E : ι → Type*} [∀ i, TopologicalSpace (E i)] [∀ i, MeasurableSpace (E i)]
    (S : Set (Measure (∀ i, E i)))
    (h : ∀ i, IsTightMeasureSet (Measure.map (fun z ↦ z i) '' S)) :
    IsTightMeasureSet S := by
  classical
  let := Fintype.ofFinite ι
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hd : (0 : ℝ≥0) < δ := by exact_mod_cast hδ
  let η : ℝ≥0 := δ / (Fintype.card ι + 1)
  have hη : 0 < η := div_pos hd (by positivity)
  have hex : ∀ i, ∃ K : Set (E i), IsCompact K ∧
      ∀ μ ∈ S, μ ((fun z ↦ z i) ⁻¹' Kᶜ) ≤ (η : ℝ≥0∞) := by
    intro i
    obtain ⟨K, hK, hb⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (h i)
        (η : ℝ≥0∞) (by exact_mod_cast hη)
    refine ⟨K, hK, fun μ hμ ↦ ?_⟩
    exact (Measure.le_map_apply (measurable_pi_apply i).aemeasurable Kᶜ).trans
      (hb _ ⟨μ, hμ, rfl⟩)
  choose K hK hb using hex
  refine ⟨Set.pi Set.univ K, isCompact_univ_pi hK, fun μ hμ ↦ ?_⟩
  have hsub : (Set.pi Set.univ K)ᶜ ⊆ ⋃ i, (fun z ↦ z i) ⁻¹' (K i)ᶜ := by
    intro z hz
    simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_const] at hz
    obtain ⟨i, hi⟩ := not_forall.mp hz
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  calc
    μ (Set.pi Set.univ K)ᶜ ≤ μ (⋃ i, (fun z ↦ z i) ⁻¹' (K i)ᶜ) := measure_mono hsub
    _ ≤ ∑ i, μ ((fun z ↦ z i) ⁻¹' (K i)ᶜ) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : ι, (η : ℝ≥0∞) := Finset.sum_le_sum (fun i _ ↦ hb i μ hμ)
    _ = (((Fintype.card ι : ℝ≥0) * η : ℝ≥0) : ℝ≥0∞) := by simp
    _ ≤ (δ : ℝ≥0∞) := by
      apply ENNReal.coe_le_coe.mpr
      dsimp only [η]
      rw [← mul_div_assoc]
      exact (div_le_iff₀ (by positivity : (0 : ℝ≥0) < Fintype.card ι + 1)).mpr
        (by
          calc
            (Fintype.card ι : ℝ≥0) * δ = δ * Fintype.card ι := mul_comm _ _
            _ ≤ δ * Fintype.card ι + δ := le_add_of_nonneg_right (bot_le : 0 ≤ δ)
            _ = δ * (Fintype.card ι + 1) := by ring)
    _ ≤ ε := hδε.le

end
end MindFormal.A617Settling
