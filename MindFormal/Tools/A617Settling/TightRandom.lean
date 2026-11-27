import MindFormal.Tools.A617Settling.TightMoment
import MindFormal.Tools.A617Settling.TightProduct
set_option linter.style.header false

/-! Random-variable forms of the moment and coordinate tightness criteria. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {Ω I E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]

theorem map_image_range (μ : Measure Ω) (f : I → Ω → E) (hf : ∀ i, Measurable (f i))
    (g : E → F) (hg : Measurable g) :
    Measure.map g '' Set.range (fun i ↦ μ.map (f i)) =
      Set.range (fun i ↦ μ.map (fun ω ↦ g (f i ω))) := by
  ext ν
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (Measure.map_map hg (hf i)).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, Measure.map_map hg (hf i)⟩

theorem tight_random_prod [TopologicalSpace E] [TopologicalSpace F]
    (μ : Measure Ω) (f : I → Ω → E) (g : I → Ω → F)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (htf : IsTightMeasureSet (Set.range (fun i ↦ μ.map (f i))))
    (htg : IsTightMeasureSet (Set.range (fun i ↦ μ.map (g i)))) :
    IsTightMeasureSet (Set.range (fun i ↦ μ.map (fun ω ↦ (f i ω, g i ω)))) := by
  apply IsTightMeasureSet.prodMk
  · change IsTightMeasureSet (Measure.map Prod.fst '' _)
    rw [map_image_range μ _ (fun i ↦ (hf i).prodMk (hg i)) _ measurable_fst]
    exact htf
  · change IsTightMeasureSet (Measure.map Prod.snd '' _)
    rw [map_image_range μ _ (fun i ↦ (hf i).prodMk (hg i)) _ measurable_snd]
    exact htg

theorem tight_random_pi {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    (μ : Measure Ω) (f : I → Ω → ∀ i, X i) (hf : ∀ t, Measurable (f t))
    (ht : ∀ i, IsTightMeasureSet (Set.range (fun t ↦ μ.map (fun ω ↦ f t ω i)))) :
    IsTightMeasureSet (Set.range (fun t ↦ μ.map (f t))) := by
  apply tight_of_finite_coordinates
  intro i
  rw [map_image_range μ f hf _ (measurable_pi_apply i)]
  exact ht i

theorem tight_random_second_moments (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : I → Ω → ℝ) (hf : ∀ i, Measurable (f i)) {C : ℝ} (hC : 0 ≤ C)
    (hi : ∀ i, Integrable (fun ω ↦ f i ω ^ 2) μ)
    (hb : ∀ i, (∫ ω, f i ω ^ 2 ∂μ) ≤ C) :
    IsTightMeasureSet (Set.range (fun i ↦ μ.map (f i))) := by
  apply tight_of_second_moments _ 0 hC
  · rintro _ ⟨i, rfl⟩
    infer_instance
  · rintro _ ⟨i, rfl⟩
    have hm : AEStronglyMeasurable (fun z : ℝ ↦ dist z 0 ^ 2) (μ.map (f i)) :=
      (by fun_prop : Continuous (fun z : ℝ ↦ dist z 0 ^ 2)).aestronglyMeasurable
    apply (integrable_map_measure hm (hf i).aemeasurable).mpr
    simpa only [Real.dist_eq, sub_zero, sq_abs, Function.comp_def] using hi i
  · rintro _ ⟨i, rfl⟩
    rw [integral_map (hf i).aemeasurable (by fun_prop)]
    simpa only [Real.dist_eq, sub_zero, sq_abs] using hb i

theorem tight_random_bounded [TopologicalSpace E] [BorelSpace E] [T2Space E] (μ : Measure Ω)
    (f : I → Ω → E) (hf : ∀ i, Measurable (f i))
    (K : Set E) (hK : IsCompact K) (hb : ∀ i ω, f i ω ∈ K) :
    IsTightMeasureSet (Set.range (fun i ↦ μ.map (f i))) := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε _
  refine ⟨K, hK, ?_⟩
  rintro _ ⟨i, rfl⟩
  have hz : (f i) ⁻¹' Kᶜ = ∅ := by ext ω; simp [hb i ω]
  rw [Measure.map_apply_of_aemeasurable (hf i).aemeasurable hK.measurableSet.compl, hz,
    measure_empty]
  exact bot_le

end
end MindFormal.A617Settling
