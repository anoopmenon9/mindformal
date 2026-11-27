import MindFormal.Tools.BrownianSmallBall
import MindFormal.Tools.ItoStopping
import MindFormal.Tools.GroupsWorld.RowHorizon
import MindFormal.Tools.GroupsWorld.RowLinearity

set_option linter.style.header false

/-! Same-time transport of the original predictable Itô construction to a
measure-preserving ground. No restriction on the predictable loading is used. -/
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A897RecallCompletion
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open ItoFiltration GroupsWorld

variable {Ω Ω' J : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} {ℱ : Filtration ℝ≥0 mΩ}
  {f : Ω' → Ω} {B : J → ℝ≥0 → Ω → ℝ}

def pullFiltration (ℱ : Filtration ℝ≥0 mΩ) (f : Ω' → Ω) (hf : Measurable f) :
    Filtration ℝ≥0 mΩ' where
  seq t := (ℱ t).comap f
  mono' _ _ h := MeasurableSpace.comap_mono (ℱ.mono h)
  le' t := (MeasurableSpace.comap_mono (ℱ.le t)).trans hf.comap_le

theorem pull_measurable (hf : Measurable f) (t : ℝ≥0) :
    @Measurable _ _ (pullFiltration ℱ f hf t) (ℱ t) f :=
  measurable_iff_comap_le.mpr le_rfl

theorem indep_pull (hf : MeasurePreserving f ν μ)
    {m₁ m₂ : MeasurableSpace Ω} (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ)
    (h : Indep m₁ m₂ μ) : Indep (m₁.comap f) (m₂.comap f) ν := by
  let : MeasurableSpace Ω := mΩ
  rw [Indep_iff] at h ⊢
  rintro _ _ ⟨S, hS, rfl⟩ ⟨T, hT, rfl⟩
  rw [← preimage_inter, hf.measure_preimage ((h₁ _ hS).inter (h₂ _ hT)).nullMeasurableSet,
    hf.measure_preimage (h₁ _ hS).nullMeasurableSet,
    hf.measure_preimage (h₂ _ hT).nullMeasurableSet]
  exact h S T hS hT

theorem pull_brownian (hB : BrownianFiltration μ ℱ B)
    (hf : MeasurePreserving f ν μ) :
    BrownianFiltration ν (pullFiltration ℱ f hf.measurable)
      (fun j t ω ↦ B j t (f ω)) := by
  refine ⟨fun j ↦ BrownianTube.brownian_comp_measurePreserving (hB.brownian j) hf,
    fun j t ↦ (hB.adapted j t).comp_measurable (pull_measurable hf.measurable t), ?_, ?_⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hm
    have hme : ∀ j, Measurable fun ω ↦ fun t ↦ B j t ω :=
      fun j ↦ Measurable.of_eval (hB.measurable j)
    have hid : (⋂ j ∈ S, (fun ω ↦ fun t ↦ B j t (f ω)) ⁻¹' sets j) =
        f ⁻¹' (⋂ j ∈ S, (fun ω ↦ fun t ↦ B j t ω) ⁻¹' sets j) := by
      simp only [preimage_iInter]; rfl
    rw [hid, hf.measure_preimage (Finset.measurableSet_biInter S
      (fun j hj ↦ (hm j hj).preimage (hme j))).nullMeasurableSet,
      hB.joint_independent.measure_inter_preimage_eq_mul S hm]
    apply Finset.prod_congr rfl
    intro j hj
    exact (hf.measure_preimage ((hm j hj).preimage (hme j)).nullMeasurableSet).symm
  · intro s
    have hm : Measurable (fun ω ↦ fun p : J × ℝ≥0 ↦
        B p.1 (s + p.2) ω - B p.1 s ω) :=
      Measurable.of_eval (fun p ↦ (hB.measurable p.1 _).sub (hB.measurable p.1 _))
    simpa only [pullFiltration, MeasurableSpace.comap_comp, Function.comp_def] using
      indep_pull hf (ℱ.le s) hm.comap_le (hB.future_independent s)

def pullPoint (f : Ω' → Ω) (p : ℝ≥0 × Ω') : ℝ≥0 × Ω := (p.1, f p.2)

theorem pullPoint_predictable (hf : Measurable f) :
    @Measurable _ _ (pullFiltration ℱ f hf).predictable ℱ.predictable (pullPoint f) := by
  let : MeasurableSpace (ℝ≥0 × Ω') := (pullFiltration ℱ f hf).predictable
  change @Measurable _ _ _ (MeasurableSpace.generateFrom _) _
  apply measurable_generateFrom
  rintro S (⟨F, hF, rfl⟩ | ⟨a, F, hF, rfl⟩)
  · change MeasurableSet ({⊥} ×ˢ (f ⁻¹' F))
    exact measurableSet_predictable_singleton_bot_prod ⟨F, hF, rfl⟩
  · change MeasurableSet (Ioi a ×ˢ (f ⁻¹' F))
    exact measurableSet_predictable_Ioi_prod ⟨F, hF, rfl⟩

theorem pullPoint_preserving [SFinite ν] [SFinite μ]
    (hf : MeasurePreserving f ν μ) (T : ℝ≥0) :
    @MeasurePreserving _ _ (pullFiltration ℱ f hf.measurable).predictable ℱ.predictable
      (pullPoint f) (predMeasure (pullFiltration ℱ f hf.measurable) ν T)
      (predMeasure ℱ μ T) := by
  have hp := (MeasurePreserving.id (MathFin.ItoIntegralCLM.timeMeasure_T T)).prod hf
  have hm := pullPoint_predictable (ℱ := ℱ) hf.measurable
  refine @MeasurePreserving.mk _ _ (pullFiltration ℱ f hf.measurable).predictable
    ℱ.predictable (pullPoint f) (predMeasure (pullFiltration ℱ f hf.measurable) ν T)
    (predMeasure ℱ μ T) hm ?_
  refine @Measure.ext _ ℱ.predictable _ _ ?_
  intro S hS
  rw [Measure.map_apply hm hS, predMeasure, predMeasure,
    trim_measurableSet_eq _ (hm hS), trim_measurableSet_eq _ hS]
  exact hp.measure_preimage (ℱ.predictable_le_prod _ hS).nullMeasurableSet

def pullScalar [SFinite ν] [SFinite μ] (hf : MeasurePreserving f ν μ) (T : ℝ≥0) :
    Lp ℝ 2 (predMeasure ℱ μ T) →ₗᵢ[ℝ]
      Lp ℝ 2 (predMeasure (pullFiltration ℱ f hf.measurable) ν T) :=
  @Lp.compMeasurePreservingₗᵢ _ ℝ (pullFiltration ℱ f hf.measurable).predictable 2
    (predMeasure (pullFiltration ℱ f hf.measurable) ν T) _ _ ℱ.predictable
    (predMeasure ℱ μ T) ℝ _ _ _ _ (pullPoint f) (pullPoint_preserving hf T)

def pullOutput (hf : MeasurePreserving f ν μ) : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 ν :=
  Lp.compMeasurePreservingₗᵢ ℝ f hf

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem pullScalar_ae (hf : MeasurePreserving f ν μ) (T : ℝ≥0)
    (g : Lp ℝ 2 (predMeasure ℱ μ T)) :
    pullScalar hf T g =ᵐ[predMeasure (pullFiltration ℱ f hf.measurable) ν T]
      fun p ↦ g (pullPoint f p) :=
  @Lp.coeFn_compMeasurePreserving _ ℝ (pullFiltration ℱ f hf.measurable).predictable
    2 (predMeasure (pullFiltration ℱ f hf.measurable) ν T) _ _ ℱ.predictable
    (predMeasure ℱ μ T) _ g (pullPoint_preserving hf T)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem pullOutput_ae (hf : MeasurePreserving f ν μ) (g : Lp ℝ 2 μ) :
    pullOutput hf g =ᵐ[ν] fun ω ↦ g (f ω) :=
  Lp.coeFn_compMeasurePreserving g hf

theorem pullScalar_rect (hf : MeasurePreserving f ν μ) {T a b : ℝ≥0}
    (hab : a ≤ b) (hb : b ≤ T) {F : Set Ω} (hF : MeasurableSet[ℱ a] F) :
    pullScalar hf T (emb μ T (rect hab hb hF)) =
      emb ν T (rect hab hb (show MeasurableSet[pullFiltration ℱ f hf.measurable a]
        (f ⁻¹' F) from ⟨F, hF, rfl⟩)) := by
  have hq := @MeasurePreserving.quasiMeasurePreserving _ _
    (pullFiltration ℱ f hf.measurable).predictable ℱ.predictable _ _ _
    (pullPoint_preserving hf T)
  apply Lp.ext
  filter_upwards [pullScalar_ae hf T (emb μ T (rect hab hb hF)),
    hq.ae (coeFn_emb T (rect hab hb hF)),
    coeFn_emb T (rect hab hb (show MeasurableSet[pullFiltration ℱ f hf.measurable a]
      (f ⁻¹' F) from ⟨F, hF, rfl⟩))] with p h1 h2 h3
  rw [h1, h2, h3, uncurry_rect, uncurry_rect]
  rfl

/-- Naturality of the original L² Itô extension, proved by predictable
rectangle density. This includes general state-dependent predictable loadings. -/
theorem itoAt_pull (hB : BrownianFiltration μ ℱ B) (hf : MeasurePreserving f ν μ)
    (j : J) (T t : ℝ≥0) :
    (itoAt (pull_brownian hB hf) j T t).comp (pullScalar hf T).toContinuousLinearMap =
      (pullOutput hf).toContinuousLinearMap.comp (itoAt hB j T t) := by
  apply clm_ext_rect
  intro a b hab hb F hF
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  rw [pullScalar_rect hf hab hb hF]
  apply Lp.ext
  filter_upwards [itoAt_rect (pull_brownian hB hf) j hab hb
      (show MeasurableSet[pullFiltration ℱ f hf.measurable a] (f ⁻¹' F) from
        ⟨F, hF, rfl⟩) t,
    pullOutput_ae hf (itoAt hB j T t (emb μ T (rect hab hb hF))),
    hf.quasiMeasurePreserving.ae (itoAt_rect hB j hab hb hF t)] with ω h1 h2 h3
  rw [h1, h2, h3]
  rfl

def pullRow [Finite J] (hf : MeasurePreserving f ν μ) (T : ℝ≥0)
    (g : OriginalRow ℱ μ T J) :
    OriginalRow (pullFiltration ℱ f hf.measurable) ν T J :=
  ⟨fun j ↦ pullScalar hf T (g j), @Memℓp.all J
    (fun _ : J ↦ Lp ℝ 2 (predMeasure (pullFiltration ℱ f hf.measurable) ν T)) 2
    (fun _ ↦ inferInstance) _ _⟩

theorem rowSlice_pull [Finite J] (hB : BrownianFiltration μ ℱ B)
    (hf : MeasurePreserving f ν μ) (T t : ℝ≥0) (g : OriginalRow ℱ μ T J) :
    rowSlice (pull_brownian hB hf) T t (pullRow hf T g) =
      pullOutput hf (rowSlice hB T t g) := by
  classical
  let : Fintype J := Fintype.ofFinite J
  rw [rowSlice_finite, rowSlice_finite, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact DFunLike.congr_fun (itoAt_pull hB hf j T (min t T)) (g j)

theorem rowCont_pull_at [Finite J] (hB : BrownianFiltration μ ℱ B)
    (hf : MeasurePreserving f ν μ) (T t : ℝ≥0) (g : OriginalRow ℱ μ T J) :
    rowCont (pull_brownian hB hf) T (pullRow hf T g) t =ᵐ[ν]
      fun ω ↦ rowCont hB T g t (f ω) := by
  have hv := rowCont_version (pull_brownian hB hf) T t (pullRow hf T g)
  rw [rowSlice_pull hB hf] at hv
  exact hv.trans ((pullOutput_ae hf _).trans
    (hf.quasiMeasurePreserving.ae (rowCont_version hB T t g).symm))

/-- A single transported null set works simultaneously for all times. -/
theorem rowCont_pull [Finite J] (hB : BrownianFiltration μ ℱ B)
    (hf : MeasurePreserving f ν μ) (T : ℝ≥0) (g : OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂ν, ∀ t, rowCont (pull_brownian hB hf) T (pullRow hf T g) t ω =
      rowCont hB T g t (f ω) := by
  exact continuous_versions_indistinguishable
    (rowCont_continuous (pull_brownian hB hf) T (pullRow hf T g))
    (hf.quasiMeasurePreserving.ae (rowCont_continuous hB T g))
    (fun t ↦ rowCont_pull_at hB hf T t g)

end
end MindFormal.A897RecallCompletion
