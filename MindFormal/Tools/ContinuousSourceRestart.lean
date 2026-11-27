import MindFormal.Tools.ContinuousSources
set_option linter.style.header false

namespace MindFormal.SourceReplay
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {J : Type*}

/-- Continuous path space carries exactly its evaluation information. -/
theorem family_measurableSpace :
    (inferInstance : MeasurableSpace (J → C(ℝ≥0, ℝ))) =
      MeasurableSpace.comap (fun w : J → C(ℝ≥0, ℝ) ↦ fun j t ↦ w j t)
        (inferInstance : MeasurableSpace (J → ℝ≥0 → ℝ)) := by
  change (⨆ j : J, (borel C(ℝ≥0, ℝ)).comap (fun w : J → C(ℝ≥0, ℝ) ↦ w j)) = _
  simp only [MeasurableSpace.pi, ContinuousMap.borel_eq_iSup_comap_eval,
    MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def]
  rw [← BorelSpace.measurable_eq (α := ℝ)]

/-- Equality of source evaluation laws is equality of continuous-path laws. -/
theorem map_family_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {X : Ω → J → C(ℝ≥0, ℝ)}
    {Y : Ω' → J → C(ℝ≥0, ℝ)} (hX : Measurable X) (hY : Measurable Y)
    (h : μ.map (fun ω j t ↦ X ω j t) = ν.map (fun ω j t ↦ Y ω j t)) :
    μ.map X = ν.map Y := by
  ext s hs
  change @MeasurableSet (J → C(ℝ≥0, ℝ)) inferInstance s at hs
  rw [family_measurableSpace] at hs
  obtain ⟨u, hu, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  have hc : Measurable (fun w : J → C(ℝ≥0, ℝ) ↦ fun j t ↦ w j t) :=
    Measurable.of_eval fun j ↦ Measurable.of_eval fun t ↦
      (ContinuousMap.measurable_eval t).comp (measurable_pi_apply j)
  have hh := congrArg (fun ρ : Measure (J → ℝ≥0 → ℝ) ↦ ρ u) h
  have hmx : Measurable (fun ω j t ↦ X ω j t) := hc.comp hX
  have hmy : Measurable (fun ω j t ↦ Y ω j t) := hc.comp hY
  rw [Measure.map_apply hmx hu, Measure.map_apply hmy hu] at hh
  simpa only [Measure.map_apply hX (hu.preimage hc),
    Measure.map_apply hY (hu.preimage hc), Set.preimage_preimage, Function.comp_def] using hh

end
end MindFormal.SourceReplay

namespace MindFormal.BrownianFiltration
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Finite J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- The fresh sources as continuous paths rather than product-coordinate paths. -/
def continuousFuture (B : J → ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) (ω : Ω) (j : J) :=
  SourceReplay.shifted (τ ω) (continuousSources B ω j)

omit [IsProbabilityMeasure μ] in
theorem continuousFuture_measurable (hB : BrownianFiltration μ F B)
    (complete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    Measurable (continuousFuture B τ) :=
  Measurable.of_eval fun j ↦ SourceReplay.measurable_shifted.comp
    ((measurable_finiteTime hτ).prodMk
      ((measurable_pi_apply j).comp (hB.continuousSources_measurable complete)))

omit [IsProbabilityMeasure μ] in
theorem continuousFuture_eq (hB : BrownianFiltration μ F B) (τ : Ω → ℝ≥0) :
    (fun ω j t ↦ continuousFuture B τ ω j t) =ᵐ[μ] futureAt B τ := by
  filter_upwards [hB.continuousSources_eq] with ω hω
  funext j t
  exact congrArg₂ (· - ·) (hω j (τ ω + t)) (hω j (τ ω))

/-- Fresh continuous sources have precisely the original continuous-source law. -/
theorem map_continuousFuture (hB : BrownianFiltration μ F B)
    (complete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    μ.map (continuousFuture B τ) = μ.map (continuousSources B) := by
  apply SourceReplay.map_family_eq (hB.continuousFuture_measurable complete hτ)
    (hB.continuousSources_measurable complete)
  rw [Measure.map_congr (hB.continuousFuture_eq τ),
    Measure.map_congr (hB.continuousSources_eq.mono fun _ h ↦ funext fun j ↦ funext (h j)),
    hB.map_futureAt_eq_paths hτ]

/-- The whole fresh continuous source family is independent of the entire
stopped past, including the world's own source coordinates. -/
theorem continuousFuture_indep (hB : BrownianFiltration μ F B)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    Indep (MeasurableSpace.comap (continuousFuture B τ) inferInstance)
      hτ.measurableSpace μ := by
  have hi : @IndepFun Ω (J → ℝ≥0 → ℝ) Ω mΩ inferInstance hτ.measurableSpace
      (futureAt B τ) id μ := by
    simpa only [IndepFun_iff_Indep, MeasurableSpace.comap_id] using hB.futureAt_indep hτ
  have hc := hi.congr (hB.continuousFuture_eq τ).symm (Filter.EventuallyEq.refl ..)
  rw [SourceReplay.family_measurableSpace, MeasurableSpace.comap_comp]
  simpa only [IndepFun_iff_Indep, MeasurableSpace.comap_id, Function.comp_def] using hc

/-- Conditional averaging for any measurable update from retained data and
fresh continuous sources. Native reconstruction is a separate theorem. -/
theorem condExp_continuousFuture {S : Type*} [MeasurableSpace S]
    (hB : BrownianFiltration μ F B)
    (complete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    {X : Ω → S} (hX : Measurable[hτ.measurableSpace] X)
    {g : S × (J → C(ℝ≥0, ℝ)) → ℝ} (hg : Measurable g)
    (hi : Integrable (fun ω ↦ g (X ω, continuousFuture B τ ω)) μ) :
    μ[fun ω ↦ g (X ω, continuousFuture B τ ω) | hτ.measurableSpace] =ᵐ[μ]
      fun ω ↦ ∫ w, g (X ω, w) ∂μ.map (continuousSources B) := by
  simpa only [hB.map_continuousFuture complete hτ] using
    MathFin.condExp_comp_prodMk_of_indep hτ.measurableSpace_le hX
      (hB.continuousFuture_measurable complete hτ).aemeasurable
      (hB.continuousFuture_indep hτ) hg.stronglyMeasurable hi

end
end MindFormal.BrownianFiltration
