import MindFormal.Tools.DeterministicBrownianShift.ConditionalTube
import MindFormal.Tools.BrownianLinearTube

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
open DeterministicBrownianShift.Joint

variable {Ω J : Type*} [MeasurableSpace Ω] [Finite J]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : J → ℝ≥0 → Ω → ℝ}

/-- The translated tube is measured on a countable grid. Its continuous
version is recovered almost surely without an uncountable null-set union. -/
def linearGrid (H : ℝ≥0) (c : J → ℝ) (b : ℝ) : Set (J → ℝ≥0 → ℝ) :=
  (fun f j t ↦ f j t-c j*t) ⁻¹' rationalTube H 1 b

theorem measurableSet_linearGrid (H : ℝ≥0) (c : J → ℝ) (b : ℝ) :
    MeasurableSet (linearGrid H c b) :=
  (measurableSet_rationalTube H 1 b).preimage (by fun_prop)

theorem linearGrid_pos (hB : BrownianFiltration μ ℱ B)
    (H : ℝ≥0) (c : J → ℝ) {b : ℝ} (hb : 0 < b) (hH : 0 < H) :
    0 < μ.real ((fun ω j t ↦ B j t ω) ⁻¹' linearGrid H c b) := by
  apply ENNReal.toReal_pos (ne_of_gt ?_) (measure_ne_top _ _)
  apply (BrownianTube.joint_brownian_linearTube hB.brownian hB.joint_independent
    hH c (fun _ ↦ b) (fun _ ↦ hb)).trans_le
  apply measure_mono
  intro ω hω j q hq0 hqH
  simpa only [one_mul] using (hω j (Real.toNNReal (q:ℝ))
    ((Real.toNNReal_le_iff_le_coe).mpr hqH)).le

theorem linearGrid_future_mass (hB : BrownianFiltration μ ℱ B)
    (H s : ℝ≥0) (c : J → ℝ) (b : ℝ) :
    μ.real ((BrownianFiltration.future B s) ⁻¹' linearGrid H c b)=
      μ.real ((fun ω j t ↦ B j t ω) ⁻¹' linearGrid H c b) := by
  let := Fintype.ofFinite J
  have hm := measurableSet_linearGrid H c b
  simp only [measureReal_def]
  rw [← Measure.map_apply (hB.measurable_future s) hm,
    ← Measure.map_apply (Measurable.of_eval fun j ↦
      Measurable.of_eval fun t ↦ hB.measurable j t) hm,
    hB.map_future s,hB.map_paths]

omit [IsProbabilityMeasure μ] in
theorem linearGrid_future_inter (hB : BrownianFiltration μ ℱ B)
    (H s : ℝ≥0) (c : J → ℝ) (b : ℝ) {D : Set Ω} (hD : MeasurableSet[ℱ s] D) :
    μ.real (D ∩ ((BrownianFiltration.future B s) ⁻¹' linearGrid H c b))=
      μ.real D*μ.real ((BrownianFiltration.future B s) ⁻¹' linearGrid H c b) := by
  have hm : MeasurableSet[MeasurableSpace.comap (BrownianFiltration.future B s)
      inferInstance] ((BrownianFiltration.future B s) ⁻¹' linearGrid H c b) :=
    ⟨linearGrid H c b,measurableSet_linearGrid H c b,rfl⟩
  simpa only [measureReal_def,ENNReal.toReal_mul] using congrArg ENNReal.toReal
    (((hB.future_indep s).symm.indepSet_of_measurableSet hD hm).measure_inter_eq_mul)

omit [IsProbabilityMeasure μ] in
theorem linearGrid_future_allTime (hB : BrownianFiltration μ ℱ B)
    (H s : ℝ≥0) (c : J → ℝ) (b : ℝ) :
    ∀ᵐ ω ∂μ,BrownianFiltration.future B s ω ∈ linearGrid H c b →
      ∀ j t,t ≤ H → |B j (s+t) ω-B j s ω-c j*t| ≤ b := by
  filter_upwards [common_source_version hB] with ω hv hg
  let f : J → ℝ≥0 → ℝ := fun j t ↦
    continuousSource hB j (s+t) ω-continuousSource hB j s ω-c j*t
  have hc : ∀ j,Continuous (f j) := by
    intro j
    exact (((continuousSource_continuous hB j ω).comp
      (continuous_const.add continuous_id)).sub continuous_const).sub
        (continuous_const.mul NNReal.continuous_coe)
  have he : (fun j t ↦ BrownianFiltration.future B s ω j t-c j*t)=f := by
    funext j t
    simp only [BrownianFiltration.future,f,hv]
  change (fun j t ↦ BrownianFiltration.future B s ω j t-c j*t) ∈ rationalTube H 1 b at hg
  rw [he] at hg
  intro j t ht
  have hh := rationalTube_allTime hc hg j t ht
  simpa only [one_mul,f,hv] using hh

end
end MindFormal.A641Awareness
