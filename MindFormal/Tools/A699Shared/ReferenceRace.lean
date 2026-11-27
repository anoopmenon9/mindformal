import MindFormal.Tools.A699Shared.ScalarChange
import MindFormal.Tools.A699Shared.HitAtoms
import MindFormal.Tools.A699Shared.SymmetricRace
import MindFormal.Tools.A699Shared.BrownianPathLaw
import MindFormal.Tools.A617Settling.PathDensity
import Mathlib.MeasureTheory.Integral.Indicator
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Finite I]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : I → ℝ≥0 → Ω → ℝ}

omit [Finite I] [IsProbabilityMeasure μ] in
theorem continuousSource_brownian (hB : BrownianFiltration μ ℱ B) (i : I) :
    IsBrownianReal (continuousSource hB i) μ :=
  (hB.brownian i).toIsPreBrownianReal.isBrownianReal_mk

omit [Finite I] [IsProbabilityMeasure μ] in
theorem loadedCompactPath_source (hB : BrownianFiltration μ ℱ B)
    (G : ℝ) (H : ℝ≥0) (i : I) (ω : Ω) :
    loadedCompactPath G H (sourcePaths hB H ω i) =
      ReflectedOU.loadedPath G (continuousSource_continuous hB i) H ω := by
  ext t
  rfl

def referenceTimes (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0) (G : ℝ)
    (H : ℝ≥0) (α : ℝ) (i : I) (ω : Ω) : ℝ≥0∞ :=
  compactFirstHit H.coe_nonneg α (referencePath ν G H (sourcePaths hB H ω i))

omit [Finite I] [IsProbabilityMeasure μ] in
theorem referenceTimes_measurable (hB : BrownianFiltration μ ℱ B)
    (ν : ℝ≥0) (G : ℝ) (H : ℝ≥0) (α : ℝ) (i : I) :
    Measurable (referenceTimes hB ν G H α i) :=
  ((compactFirstHit_measurable H.coe_nonneg α).comp
    (referencePath_measurable ν G H)).comp
      ((measurable_pi_apply i).comp (sourcePaths_measurable hB H))

omit [IsProbabilityMeasure μ] in
theorem referenceTimes_independent (hB : BrownianFiltration μ ℱ B)
    (ν : ℝ≥0) (G : ℝ) (H : ℝ≥0) (α : ℝ) :
    iIndepFun (referenceTimes hB ν G H α) μ :=
  (A617Settling.sourcePaths_independent hB H).comp
    (fun _ w ↦ compactFirstHit H.coe_nonneg α (referencePath ν G H w))
    (fun _ ↦ (compactFirstHit_measurable H.coe_nonneg α).comp
      (referencePath_measurable ν G H))

omit [Finite I] in
theorem referenceTimes_identical (hB : BrownianFiltration μ ℱ B)
    (ν : ℝ≥0) (G : ℝ) (H : ℝ≥0) (α : ℝ) (i j : I) :
    μ.map (referenceTimes hB ν G H α i) = μ.map (referenceTimes hB ν G H α j) := by
  have he := (loaded_brownian_path_law (continuousSource_brownian hB i)
    (continuousSource_brownian hB j) (continuousSource_measurable hB i)
    (continuousSource_measurable hB j) (continuousSource_continuous hB i)
    (continuousSource_continuous hB j) G H).comp
      (ouFirstHit_measurable H.coe_nonneg ν 0 0 α)
  change μ.map (fun ω ↦ ouFirstHit H.coe_nonneg ν 0 0 α
      (loadedCompactPath G H (sourcePaths hB H ω i))) =
    μ.map (fun ω ↦ ouFirstHit H.coe_nonneg ν 0 0 α
      (loadedCompactPath G H (sourcePaths hB H ω j)))
  simp_rw [loadedCompactPath_source]
  exact he.map_eq

omit [Finite I] in
/-- All finite atoms vanish for the actual constructed reference passage;
the possible no-hit atom at infinity is not discarded. -/
theorem referenceTimes_atom_null (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) {G α : ℝ} (hG : 0 < G) (hα : 0 < α)
    (H : ℝ≥0) (i : I) (t : ℝ≥0∞) (ht : t ≤ H) :
    (μ.map (referenceTimes hB ν G H α i)) {t} = 0 := by
  lift t to ℝ≥0 using ne_of_lt (lt_of_le_of_lt ht ENNReal.coe_lt_top)
  have htH : t ≤ H := ENNReal.coe_le_coe.mp ht
  let s : HorizonTime (H : ℝ) := ⟨t, t.coe_nonneg, htH⟩
  have hF := BrownianFiltration.singleton_natural (continuousSource_brownian hB i)
    (continuousSource_measurable hB i)
  have hz := zeroTarget_firstHit_atom hF hν hG hα
    (continuousSource_continuous hB i) (continuousSource_measurable hB i)
    (Eventually.of_forall fun _ _ ↦ rfl) H s
  rw [Measure.map_apply (referenceTimes_measurable hB ν G H α i)
    (measurableSet_singleton _)]
  change μ {ω | ouFirstHit H.coe_nonneg ν 0 0 α
    (loadedCompactPath G H (sourcePaths hB H ω i)) = t} = 0
  simp_rw [loadedCompactPath_source]
  simpa only [horizonClock, s, Real.toNNReal_coe] using hz

omit [Finite I] in
theorem positive_small_bar {X : Ω → ℝ} (hm : Measurable X)
    (hp : ∀ᵐ ω ∂μ, 0 < X ω) :
    Tendsto (fun α : ℝ ↦ μ.real {ω | α ≤ X ω}) (𝓝 0) (𝓝 1) := by
  have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
    (μ := μ) (𝓝 (0 : ℝ)) MeasurableSet.univ
    (fun α ↦ measurableSet_le measurable_const hm) (by
      filter_upwards [hp] with ω hω
      filter_upwards [eventually_lt_nhds hω] with α hα
      exact iff_of_true hα.le (mem_univ ω))
  have hc := (ENNReal.continuousAt_toReal (by simp : μ univ ≠ ∞)).tendsto.comp h
  simpa only [measure_univ, ENNReal.toReal_one, Measure.real, Function.comp_def] using hc

omit [Finite I] in
theorem reference_endpoint_positive (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) {G : ℝ} (hG : 0 < G)
    {H : ℝ≥0} (hH : 0 < H) (i : I) :
    ∀ᵐ ω ∂μ, 0 < referencePath ν G H (sourcePaths hB H ω i)
      ⟨H, H.coe_nonneg, le_rfl⟩ := by
  have hF := BrownianFiltration.singleton_natural (continuousSource_brownian hB i)
    (continuousSource_measurable hB i)
  have hl := ReflectedOU.endpoint_hasLaw hF hν hG (continuousSource_continuous hB i)
    (continuousSource_measurable hB i) (Eventually.of_forall fun _ _ ↦ rfl) hH
  have hz := (hl.measure_eq (p := fun x ↦ x = 0) (measurableSet_singleton 0)).trans
    (halfNormal_singleton (ReflectedOU.chi_pos hν hG hH) 0)
  have hn : ∀ᵐ ω ∂μ, ReflectedOU.endpoint ν G
      (continuousSource_continuous hB i) H ω ≠ 0 :=
    ae_iff.mpr (by simpa only [not_not] using hz)
  filter_upwards [hn] with ω hω
  have hp := (scalarOU_dynamics H.coe_nonneg ν 0 (le_refl 0)
    (loadedCompactPath G H (sourcePaths hB H ω i))).nonnegative
      ⟨H, H.coe_nonneg, le_rfl⟩
  exact lt_of_le_of_ne hp (by
    simpa only [referencePath, loadedCompactPath_source, ReflectedOU.endpoint]
      using Ne.symm hω)

omit [Finite I] in
/-- Positive-time reference arrival tends to certainty as the bar goes to
zero. This uses positivity of the proved reflected Gaussian endpoint, and
retains the entire passage event rather than an endpoint approximation. -/
theorem reference_arrival_small_bar [Nonempty I] (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) {G : ℝ} (hG : 0 < G)
    {H : ℝ≥0} (hH : 0 < H) :
    Tendsto (fun α : ℝ ↦ μ.real {ω | ∃ i, referenceTimes hB ν G H α i ω ≤ H})
      (𝓝 0) (𝓝 1) := by
  let i : I := Classical.choice ‹Nonempty I›
  have hp := positive_small_bar
    ((ContinuousMap.measurable_eval (⟨H, H.coe_nonneg, le_rfl⟩ : HorizonTime (H : ℝ))).comp
      ((referencePath_measurable ν G H).comp
        ((measurable_pi_apply i).comp (sourcePaths_measurable hB H))))
    (reference_endpoint_positive hB hν hG hH i)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hp tendsto_const_nhds
  · intro α
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    intro ω hω
    exact ⟨i, (compactFirstHit_horizon_iff H α _).mpr
      ⟨⟨H, H.coe_nonneg, le_rfl⟩, hω⟩⟩
  · intro α
    exact measureReal_le_one

end
end MindFormal.A699Shared
