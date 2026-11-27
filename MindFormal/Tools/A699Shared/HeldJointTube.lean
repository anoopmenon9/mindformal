import MindFormal.Tools.A699Shared.HeldRaceGeometry
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Finite I]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : I → ℝ≥0 → Ω → ℝ}

/-- Positive joint support for the literal loaded original Brownian
drivers, around any finite collection of continuous zero-start controls.
All coordinates share the original ground; independence is the Brownian
source independence, not an assumption about the native state. -/
theorem original_loaded_tube (hB : BrownianFiltration μ ℱ B) {G : ℝ} (hG : 0 < G)
    (H : ℝ≥0) (v : I → C(HorizonTime (H : ℝ), ℝ))
    (hv : ∀ i, v i ⟨0, le_rfl, H.coe_nonneg⟩ = 0) {δ : ℝ} (hδ : 0 < δ) :
    0 < μ {ω | ∀ i t, |loadedCompactPath G H (sourcePaths hB H ω i) t - v i t| ≤ δ} := by
  let y : I → ℝ≥0 → ℝ := fun i t ↦ (v i).IccExtend H.coe_nonneg t / G
  have hy (i : I) : Continuous (y i) :=
    (((v i).IccExtend H.coe_nonneg).continuous.comp NNReal.continuous_coe).div_const G
  have hy0 (i : I) : y i 0 = 0 := by
    change (v i).IccExtend H.coe_nonneg (0 : ℝ) / G = 0
    rw [show (v i).IccExtend H.coe_nonneg (0 : ℝ) = v i ⟨0, le_rfl, H.coe_nonneg⟩ from
      Set.IccExtend_val H.coe_nonneg (v i) ⟨0, le_rfl, H.coe_nonneg⟩, hv, zero_div]
  have hp := BrownianTube.joint_brownian_translatedTube hB.brownian hB.joint_independent
    y hy hy0 H (fun _ ↦ δ / G) (fun _ ↦ div_pos hδ hG)
  apply hp.trans_le
  apply measure_mono_ae
  filter_upwards [common_source_version hB,
    ae_all_iff.mpr fun i ↦ (hB.brownian i).eval_zero_ae_eq_zero] with ω hω hz htube i t
  have ht := htube i ⟨t, t.property.1⟩ t.property.2
  have hyv : y i ⟨t, t.property.1⟩ = v i t / G := by
    change (v i).IccExtend H.coe_nonneg (t : ℝ) / G = _
    rw [ContinuousMap.coe_IccExtend, Set.IccExtend_val]
  rw [hyv] at ht
  change |G * (continuousSource hB i ⟨t, t.property.1⟩ ω - continuousSource hB i 0 ω) - v i t| ≤ δ
  rw [hω i _, hω i _, hz i, sub_zero]
  have he : G * B i ⟨t, t.property.1⟩ ω - v i t =
      G * (B i ⟨t, t.property.1⟩ ω - v i t / G) := by field_simp
  rw [he, abs_mul, abs_of_pos hG]
  have hh := mul_le_mul_of_nonneg_left ht.le hG.le
  simpa only [mul_div_cancel₀ _ hG.ne'] using hh

/-- A constant nonnegative reference activity has an explicit compensating
driver, for every held target. It will keep all unwanted race candidates
strictly below their common positive bar. -/
theorem held_constant_control (ν : ℝ≥0) (H : ℝ≥0) {start : ℝ} (hs : 0 ≤ start) (T : ℝ) :
    ∃ v : C(HorizonTime (H : ℝ), ℝ), v ⟨0, le_rfl, H.coe_nonneg⟩ = 0 ∧
      ∀ t, scalarOU H.coe_nonneg ν T start v t = start := by
  let f : ℝ → ℝ := fun _ ↦ start
  have hf : Continuous f := continuous_const
  let v := trajectoryPath (H := (H : ℝ)) (trajectoryDriver ν T f)
    (trajectoryDriver_continuous ν T hf)
  have he := held_scalar_eq H.coe_nonneg ν T hs (trajectoryPath f hf) v
    (trajectory_dynamics H.coe_nonneg ν T hf (fun _ _ ↦ hs)) rfl
  exact ⟨v, trajectoryDriver_zero ν T f, fun t ↦ congrArg (fun x ↦ x t) he.symm⟩

end
end MindFormal.A699Shared
