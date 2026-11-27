import MindFormal.Tools.A897RecallCompletion.MeasurePreservingIto
set_option linter.style.header false
set_option linter.unusedFintypeInType false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

/-! The original Itô construction is unchanged when the filtration is enlarged
while the sources stay Brownian for the larger one, and when the sources are
replaced by indistinguishable ones. Both are proved on predictable rectangles
and extended by density; every predictable loading is covered. -/

namespace MindFormal.A914PrimitiveLaw
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open ItoFiltration GroupsWorld

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ ℱ' : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

theorem predictable_mono (hle : ∀ t, ℱ t ≤ ℱ' t) : ℱ.predictable ≤ ℱ'.predictable := by
  apply MeasurableSpace.generateFrom_le
  rintro S (⟨F, hF, rfl⟩ | ⟨a, F, hF, rfl⟩)
  · exact measurableSet_predictable_singleton_bot_prod (hle ⊥ _ hF)
  · exact measurableSet_predictable_Ioi_prod (hle a _ hF)

theorem predMeasure_trim (hle : ∀ t, ℱ t ≤ ℱ' t) (T : ℝ≥0) :
    (predMeasure ℱ' μ T).trim (predictable_mono hle) = predMeasure ℱ μ T := by
  unfold predMeasure
  rw [trim_trim]

theorem memLp_enlarge (hle : ∀ t, ℱ t ≤ ℱ' t) (T : ℝ≥0) (g : Lp ℝ 2 (predMeasure ℱ μ T)) :
    MemLp (⇑g) 2 (predMeasure ℱ' μ T) := by
  apply memLp_of_memLp_trim (predictable_mono hle)
  rw [predMeasure_trim hle]
  exact Lp.memLp g

theorem ae_enlarge (hle : ∀ t, ℱ t ≤ ℱ' t) (T : ℝ≥0) {P : ℝ≥0 × Ω → Prop}
    (h : ∀ᵐ z ∂(predMeasure ℱ μ T), P z) : ∀ᵐ z ∂(predMeasure ℱ' μ T), P z := by
  rw [← predMeasure_trim hle] at h
  exact ae_of_ae_trim _ h

theorem ae_eq_enlarge (hle : ∀ t, ℱ t ≤ ℱ' t) (T : ℝ≥0) {f f' : ℝ≥0 × Ω → ℝ}
    (h : f =ᵐ[predMeasure ℱ μ T] f') : f =ᵐ[predMeasure ℱ' μ T] f' :=
  ae_enlarge (P := fun z ↦ f z = f' z) hle T h

/-- The integrand space of the smaller filtration inside that of the larger one. -/
def enlargeScalar (hle : ∀ t, ℱ t ≤ ℱ' t) (T : ℝ≥0) :
    Lp ℝ 2 (predMeasure ℱ μ T) →ₗᵢ[ℝ] Lp ℝ 2 (predMeasure ℱ' μ T) where
  toFun g := (memLp_enlarge hle T g).toLp g
  map_add' g h := by
    apply Lp.ext
    filter_upwards [(memLp_enlarge hle T (g + h)).coeFn_toLp,
      Lp.coeFn_add ((memLp_enlarge hle T g).toLp g) ((memLp_enlarge hle T h).toLp h),
      (memLp_enlarge hle T g).coeFn_toLp, (memLp_enlarge hle T h).coeFn_toLp,
      ae_eq_enlarge hle T (Lp.coeFn_add g h)] with z h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
  map_smul' c g := by
    apply Lp.ext
    filter_upwards [(memLp_enlarge hle T (c • g)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_enlarge hle T g).toLp g),
      (memLp_enlarge hle T g).coeFn_toLp, ae_eq_enlarge hle T (Lp.coeFn_smul c g)]
      with z h1 h2 h3 h4
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]
  norm_map' g := by
    change ‖(memLp_enlarge hle T g).toLp g‖ = ‖g‖
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    rw [← eLpNorm_trim (predictable_mono hle) (Lp.stronglyMeasurable g), predMeasure_trim hle]

theorem enlargeScalar_ae (hle : ∀ t, ℱ t ≤ ℱ' t) (T : ℝ≥0) (g : Lp ℝ 2 (predMeasure ℱ μ T)) :
    enlargeScalar hle T g =ᵐ[predMeasure ℱ' μ T] ⇑g :=
  (memLp_enlarge hle T g).coeFn_toLp

theorem enlargeScalar_rect (hle : ∀ t, ℱ t ≤ ℱ' t) {T a b : ℝ≥0} (hab : a ≤ b) (hb : b ≤ T)
    {F : Set Ω} (hF : MeasurableSet[ℱ a] F) :
    enlargeScalar hle T (emb μ T (rect hab hb hF)) = emb μ T (rect hab hb (hle a _ hF)) := by
  apply Lp.ext
  filter_upwards [enlargeScalar_ae hle T (emb μ T (rect hab hb hF)),
    ae_eq_enlarge hle T (coeFn_emb T (rect hab hb hF)),
    coeFn_emb T (rect hab hb (hle a _ hF))] with z h1 h2 h3
  rw [h1, h2, h3, uncurry_rect, uncurry_rect]

/-- **The Itô extension is unchanged by enlarging the filtration.** -/
theorem itoAt_enlarge (hB : BrownianFiltration μ ℱ B) (hB' : BrownianFiltration μ ℱ' B)
    (hle : ∀ t, ℱ t ≤ ℱ' t) (j : J) (T t : ℝ≥0) :
    (itoAt hB' j T t).comp (enlargeScalar hle T).toContinuousLinearMap = itoAt hB j T t := by
  apply clm_ext_rect
  intro a b hab hb F hF
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  rw [enlargeScalar_rect hle hab hb hF]
  apply Lp.ext
  filter_upwards [itoAt_rect hB' j hab hb (hle a _ hF) t, itoAt_rect hB j hab hb hF t]
    with ω h1 h2
  rw [h1, h2]

def enlargeRow [Finite J] (hle : ∀ t, ℱ t ≤ ℱ' t) (T : ℝ≥0) (g : OriginalRow ℱ μ T J) :
    OriginalRow ℱ' μ T J :=
  ⟨fun j ↦ enlargeScalar hle T (g j), @Memℓp.all J
    (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ' μ T)) 2 (fun _ ↦ inferInstance) _ _⟩

theorem rowSlice_enlarge [Finite J] (hB : BrownianFiltration μ ℱ B)
    (hB' : BrownianFiltration μ ℱ' B) (hle : ∀ t, ℱ t ≤ ℱ' t) (T t : ℝ≥0)
    (g : OriginalRow ℱ μ T J) :
    rowSlice hB' T t (enlargeRow hle T g) = rowSlice hB T t g := by
  classical
  let : Fintype J := Fintype.ofFinite J
  rw [rowSlice_finite, rowSlice_finite]
  apply Finset.sum_congr rfl
  intro j _
  exact DFunLike.congr_fun (itoAt_enlarge hB hB' hle j T (min t T)) (g j)

/-- One null set for all times: the enlarged stochastic integral is the original one. -/
theorem rowCont_enlarge [Finite J] (hB : BrownianFiltration μ ℱ B)
    (hB' : BrownianFiltration μ ℱ' B) (hle : ∀ t, ℱ t ≤ ℱ' t) (T : ℝ≥0)
    (g : OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, ∀ t, rowCont hB' T (enlargeRow hle T g) t ω = rowCont hB T g t ω := by
  refine continuous_versions_indistinguishable (rowCont_continuous hB' T _)
    (rowCont_continuous hB T g) (fun t ↦ ?_)
  have hv := rowCont_version hB' T t (enlargeRow hle T g)
  rw [rowSlice_enlarge hB hB' hle] at hv
  exact hv.trans (rowCont_version hB T t g).symm

section Modify
variable {B' : J → ℝ≥0 → Ω → ℝ}

/-- **The Itô extension is unchanged by indistinguishable sources.** -/
theorem itoAt_modify (hB : BrownianFiltration μ ℱ B) (hB' : BrownianFiltration μ ℱ B')
    (hmod : ∀ j t, B' j t =ᵐ[μ] B j t) (j : J) (T t : ℝ≥0) :
    itoAt hB' j T t = itoAt hB j T t := by
  apply clm_ext_rect
  intro a b hab hb F hF
  apply Lp.ext
  filter_upwards [itoAt_rect hB' j hab hb hF t, itoAt_rect hB j hab hb hF t,
    hmod j (min b t), hmod j (min a t)] with ω h1 h2 h3 h4
  rw [h1, h2]
  simp only [indicator, h3, h4]

theorem rowCont_modify [Finite J] (hB : BrownianFiltration μ ℱ B)
    (hB' : BrownianFiltration μ ℱ B') (hmod : ∀ j t, B' j t =ᵐ[μ] B j t) (T : ℝ≥0)
    (g : OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, ∀ t, rowCont hB' T g t ω = rowCont hB T g t ω := by
  classical
  let : Fintype J := Fintype.ofFinite J
  refine continuous_versions_indistinguishable (rowCont_continuous hB' T _)
    (rowCont_continuous hB T g) (fun t ↦ ?_)
  have hs : rowSlice hB' T t g = rowSlice hB T t g := by
    rw [rowSlice_finite, rowSlice_finite]
    apply Finset.sum_congr rfl
    intro j _
    rw [itoAt_modify hB hB' hmod]
  have hv := rowCont_version hB' T t g
  rw [hs] at hv
  exact hv.trans (rowCont_version hB T t g).symm

end Modify

end
end MindFormal.A914PrimitiveLaw
