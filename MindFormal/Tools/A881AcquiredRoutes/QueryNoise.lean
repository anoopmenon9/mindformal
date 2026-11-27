import MindFormal.Tools.BrownianMaximal
import MindFormal.Tools.DeterministicBrownianShift.PastTube
set_option linter.style.header false

/-! The R5 noise event selects precisely the activity and relation
coordinates. Its future increments are priced on the original ground,
independently of information already present at formation completion. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : J → ℝ≥0 → Ω → ℝ}

def queryNoiseGrid (H : ℝ≥0) (s b : J → ℝ) : Set (J → ℝ≥0 → ℝ) :=
  {f | ∀ j, ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ H →
    |s j * f j (Real.toNNReal (q : ℝ))| ≤ b j}

omit [Fintype J] in
theorem queryNoiseGrid_measurable [Finite J] (H : ℝ≥0) (s b : J → ℝ) :
    MeasurableSet (queryNoiseGrid H s b) := by
  let := Fintype.ofFinite J
  simp only [queryNoiseGrid, ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro q
  apply MeasurableSet.iInter
  intro _
  apply MeasurableSet.iInter
  intro _
  exact measurableSet_le (by fun_prop) measurable_const

omit [Fintype J] in
theorem queryNoiseGrid_allTime {H : ℝ≥0} {s b : J → ℝ} {f : J → ℝ≥0 → ℝ}
    (hc : ∀ j, Continuous (f j)) (hg : f ∈ queryNoiseGrid H s b) :
    ∀ j, ∀ t ≤ H, |s j * f j t| ≤ b j := by
  intro j t ht
  exact DeterministicBrownianShift.Joint.rationalTube_allTime
    (J := Unit) (H := H) (e := s j) (b := b j) (f := fun _ => f j)
    (fun _ => hc j) (fun _ => hg j) () t ht

def queryNoiseBill (H : ℝ≥0) (s b : J → ℝ) : ℝ :=
  ∑ j, 2 * Real.exp (-(b j) ^ 2 / (2 * s j ^ 2 * (H : ℝ)))

theorem queryNoiseGrid_failure (hB : BrownianFiltration μ ℱ B)
    {H : ℝ≥0} (hH : 0 < H) (s b : J → ℝ)
    (hs : ∀ j, 0 < s j) (hb : ∀ j, 0 < b j) :
    μ.real ((fun ω j t => B j t ω) ⁻¹' queryNoiseGrid H s b)ᶜ ≤
      min 1 (queryNoiseBill H s b) := by
  classical
  apply le_min measureReal_le_one
  let bad : J → Set Ω := fun j => {ω | ∃ t ≤ H, b j / s j ≤ |B j t ω|}
  have hsub : ((fun ω j t => B j t ω) ⁻¹' queryNoiseGrid H s b)ᶜ ⊆ ⋃ j, bad j := by
    intro ω hω
    simp only [mem_compl_iff, mem_preimage, queryNoiseGrid, mem_ofPred_eq,
      not_forall, not_le] at hω
    obtain ⟨j, q, hq0, hqH, hq⟩ := hω
    apply mem_iUnion.mpr
    refine ⟨j, Real.toNNReal (q : ℝ), (Real.toNNReal_le_iff_le_coe).mpr hqH, ?_⟩
    apply (div_le_iff₀ (hs j)).mpr
    simpa only [abs_mul, abs_of_pos (hs j), mul_comm] using hq.le
  apply (measureReal_mono hsub).trans
  apply (measureReal_iUnion_fintype_le bad).trans
  unfold queryNoiseBill
  apply Finset.sum_le_sum
  intro j _
  have hh := brownian_continuous_absolute (hB.brownian j) H hH
    (b j / s j) (div_pos (hb j) (hs j))
  convert hh using 1
  congr 2
  field_simp

/-- Uniform conditional chance, expressed without supplying a successful
native event or assuming independence of the evolving state. Only future
original Brownian increments are independent of the entering information. -/
theorem future_query_noise (hB : BrownianFiltration μ ℱ B)
    (S H : ℝ≥0) (hH : 0 < H) (s b : J → ℝ)
    (hs : ∀ j, 0 < s j) (hb : ∀ j, 0 < b j)
    (A : Set Ω) (hA : MeasurableSet[ℱ S] A) :
    μ.real A * (1 - min 1 (queryNoiseBill H s b)) ≤ μ.real
      (A ∩ {ω | ∀ j, ∀ t ≤ H, |s j * (B j (S + t) ω - B j S ω)| ≤ b j}) := by
  let C := queryNoiseGrid H s b
  have hm := queryNoiseGrid_measurable H s b
  have hmap : μ ((BrownianFiltration.future B S) ⁻¹' C) =
      μ ((fun ω j t => B j t ω) ⁻¹' C) := by
    rw [← Measure.map_apply (hB.measurable_future S) hm,
      ← Measure.map_apply (Measurable.of_eval fun j =>
        Measurable.of_eval fun t => hB.measurable j t) hm,
      hB.map_future S, hB.map_paths]
  have hind := ((hB.future_indep S).symm.indepSet_of_measurableSet hA
    (show MeasurableSet[MeasurableSpace.comap (BrownianFiltration.future B S)
      inferInstance] ((BrownianFiltration.future B S) ⁻¹' C)
        from ⟨C, hm, rfl⟩)).measure_inter_eq_mul
  have hprice : 1 - min 1 (queryNoiseBill H s b) ≤
      μ.real ((BrownianFiltration.future B S) ⁻¹' C) := by
    rw [measureReal_def, hmap, ← measureReal_def]
    have hh := queryNoiseGrid_failure hB hH s b hs hb
    rw [probReal_compl_eq_one_sub (hm.preimage (Measurable.of_eval fun j =>
      Measurable.of_eval fun t => hB.measurable j t))] at hh
    linarith
  have hall : ∀ᵐ ω ∂μ, ∀ j, Continuous (fun t : ℝ≥0 => B j (S + t) ω - B j S ω) := by
    have hc := ae_all_iff.mpr (fun j => (hB.brownian j).cont)
    filter_upwards [hc] with ω hω j
    exact ((hω j).comp (continuous_const.add continuous_id)).sub continuous_const
  have hsub : A ∩ ((BrownianFiltration.future B S) ⁻¹' C) ≤ᵐ[μ]
      A ∩ {ω | ∀ j, ∀ t ≤ H, |s j * (B j (S + t) ω - B j S ω)| ≤ b j} := by
    filter_upwards [hall] with ω hω hmem
    exact ⟨hmem.1, queryNoiseGrid_allTime hω hmem.2⟩
  calc
    _ ≤ μ.real A * μ.real ((BrownianFiltration.future B S) ⁻¹' C) :=
      mul_le_mul_of_nonneg_left hprice measureReal_nonneg
    _ = μ.real (A ∩ ((BrownianFiltration.future B S) ⁻¹' C)) := by
      simpa only [measureReal_def, ENNReal.toReal_mul] using
        (congrArg ENNReal.toReal hind).symm
    _ ≤ _ := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)

end
end MindFormal.A881AcquiredRoutes
