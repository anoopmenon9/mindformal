import MindFormal.Tools.BrownianAbsorption.Realization
set_option linter.style.header false

/-! Finite independent Brownian sources with a separate strict radius for each
coordinate. The finite product retains the source amplitudes individually. -/

namespace MindFormal.BrownianAbsorption
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} {B : J → ℝ≥0 → Ω → ℝ}

/-- CT1 C6: the whole-path rectangular event factors with its individual
radii, on the original independent Brownian ground. All continuous versions
are constructed and identified on one common probability-one event. -/
theorem measure_anisotropic
    (hB : ∀ j, IsBrownianReal (B j) μ)
    (hind : iIndepFun (fun j ω t ↦ B j t ω) μ) (H : ℝ≥0) (r : J → ℝ) :
    μ {ω | ∀ j, ω ∈ tube (B j) H (r j)} = ∏ j, μ (tube (B j) H (r j)) := by
  let D := fun j ↦ (hB j).toIsPreBrownianReal.mk (B j)
  have hm (j) := (hB j).toIsPreBrownianReal.measurable_mk
  have hc (j) := (hB j).toIsPreBrownianReal.continuous_mk
  have hi : iIndepFun (fun j ω t ↦ D j t ω) μ := by
    apply hind.congr
    intro j
    filter_upwards [(hB j).mk_ae_forall_eq] with ω hω
    exact funext fun t ↦ (hω t).symm
  have hA (j) : MeasurableSet[MeasurableSpace.comap
      (fun ω t ↦ D j t ω) inferInstance] (tube (D j) H (r j)) := by
    let : MeasurableSpace Ω := MeasurableSpace.comap (fun ω t ↦ D j t ω) inferInstance
    apply measurableSet_tube _ (hc j) H (r j)
    intro t
    exact (measurable_pi_apply t).comp (show Measurable (fun ω t ↦ D j t ω) from
      Measurable.of_comap_le le_rfl)
  have he : {ω | ∀ j, ω ∈ tube (D j) H (r j)} =ᵐ[μ]
      {ω | ∀ j, ω ∈ tube (B j) H (r j)} := by
    filter_upwards [ae_all_iff.mpr (fun j ↦ tube_version (hB j) H (r j))] with ω hω
    exact propext (forall_congr' fun j ↦ Iff.of_eq (hω j))
  calc
    _ = μ (⋂ j, tube (D j) H (r j)) := by
      rw [← measure_congr he]
      congr 1
      ext ω
      simp only [mem_ofPred_eq, mem_iInter]
    _ = ∏ j, μ (tube (D j) H (r j)) := hi.meas_iInter hA
    _ = _ := Finset.prod_congr rfl fun j _ ↦
      measure_congr (tube_version (hB j) H (r j))

variable [IsProbabilityMeasure μ]

/-- CT1 C6: exact product of the killed-interval survival series for
independent original scalar sources at separate positive radii. Neither a
smallest radius nor a largest loading replaces the finite product. -/
theorem measure_anisotropic_eq_series
    (hB : ∀ j, IsBrownianReal (B j) μ)
    (hind : iIndepFun (fun j ω t ↦ B j t ω) μ)
    {H : ℝ≥0} (hH : 0 < H) (r : J → ℝ) (hr : ∀ j, 0 < r j) :
    μ.real {ω | ∀ j, ω ∈ tube (B j) H (r j)} =
      ∏ j, survivalSeries (ell (H : ℝ) (r j)) := by
  calc
    _ = ∏ j, μ.real (tube (B j) H (r j)) := by
      simp only [Measure.real, measure_anisotropic hB hind H r, ENNReal.toReal_prod]
    _ = _ := Finset.prod_congr rfl fun j _ ↦
      brownian_measure_tube_eq_series (hB j) hH (hr j)

/-- CT1 C6: the product of the printed two-term factors is positive
and bounds the complete anisotropic centered path event, including an empty
coordinate family. Each individual factor has its own spectral parameter. -/
theorem anisotropic_lower_bound
    (hB : ∀ j, IsBrownianReal (B j) μ)
    (hind : iIndepFun (fun j ω t ↦ B j t ω) μ)
    {H : ℝ≥0} (hH : 0 < H) (r : J → ℝ) (hr : ∀ j, 0 < r j) :
    0 < ∏ j, lowerFactor (ell (H : ℝ) (r j)) ∧
      (∏ j, lowerFactor (ell (H : ℝ) (r j))) ≤
        μ.real {ω | ∀ j, ω ∈ tube (B j) H (r j)} := by
  have ha (j) := ell_pos (show (0 : ℝ) < H by exact_mod_cast hH) (hr j)
  refine ⟨Finset.prod_pos (fun j _ ↦ lowerFactor_pos (ha j)), ?_⟩
  rw [measure_anisotropic_eq_series hB hind hH r hr]
  exact Finset.prod_le_prod₀ (fun j _ ↦ (lowerFactor_pos (ha j)).le)
    (fun j _ ↦ lowerFactor_le_series (ha j))

end
end MindFormal.BrownianAbsorption
