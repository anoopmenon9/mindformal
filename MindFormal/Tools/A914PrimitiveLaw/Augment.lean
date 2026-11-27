import MindFormal.Tools.BrownianStrongMarkov
import MindFormal.Tools.A897RecallCompletion.MeasurePreservingIto
set_option linter.style.header false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false

/-! The usual augmentation of any Brownian ground. On the completed samples,
the original filtration enlarged by all null sets and made right-continuous
keeps the sources Brownian: an event known just after `s` is, up to a null
set, known at each later rational time, where it is independent of the
increments; the increments after those times converge to the increments
after `s` along continuous paths. -/

namespace MindFormal.A914PrimitiveLaw
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
open A897RecallCompletion (pullFiltration pull_brownian)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- The events that differ from an event of `m` by a null set. -/
def nullMod {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω') (m : MeasurableSpace Ω') :
    MeasurableSpace Ω' where
  MeasurableSet' A := ∃ A', MeasurableSet[m] A' ∧ A =ᵐ[ν] A'
  measurableSet_empty := ⟨∅, MeasurableSet.empty, ae_eq_refl _⟩
  measurableSet_compl A hA := by
    obtain ⟨A', h, he⟩ := hA
    exact ⟨A'ᶜ, h.compl, EventuallyEqSet.compl he⟩
  measurableSet_iUnion f hf := by
    choose g hg he using hf
    exact ⟨⋃ i, g i, MeasurableSet.iUnion hg, EventuallyEqSet.countable_iUnion he⟩

theorem exists_ae_eq_of_sup_null {Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {ν : Measure Ω'}
    {𝒢 : Filtration ℝ≥0 mΩ'} {t : ℝ≥0} {A : Set Ω'}
    (hA : MeasurableSet[𝒢 t ⊔ MeasurableSpace.generateFrom {N | ν N = 0}] A) :
    ∃ A', MeasurableSet[𝒢 t] A' ∧ A =ᵐ[ν] A' := by
  have hle : 𝒢 t ⊔ MeasurableSpace.generateFrom {N | ν N = 0} ≤ nullMod ν (𝒢 t) := by
    refine sup_le (fun A hA ↦ ⟨A, hA, ae_eq_refl _⟩) (MeasurableSpace.generateFrom_le ?_)
    intro N hN
    exact ⟨∅, @MeasurableSet.empty _ (𝒢 t), ae_eq_empty.mpr hN⟩
  exact hle A hA

variable (μ) in
/-- The completed samples read as the original ones. -/
def ofCompl : NullMeasurableSpace Ω μ → Ω := id

instance isProbabilityMeasure_completion {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure ν.completion :=
  ⟨by rw [Measure.coe_completion]; exact measure_univ⟩

theorem measurable_ofCompl : Measurable (ofCompl μ) := fun _ hs ↦ hs.nullMeasurableSet

theorem measurePreserving_ofCompl : MeasurePreserving (ofCompl μ) μ.completion μ := by
  refine ⟨measurable_ofCompl, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply measurable_ofCompl hs, Measure.coe_completion]
  rfl

variable (μ ℱ) in
/-- The original filtration on the completed samples. -/
abbrev complFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω μ)) :=
  pullFiltration ℱ (ofCompl μ) (measurePreserving_ofCompl).measurable

variable (μ ℱ) in
/-- The filtration with every null set, before right limits. -/
def preAug : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω μ)) where
  seq t := complFiltration μ ℱ t ⊔ MeasurableSpace.generateFrom {N | μ.completion N = 0}
  mono' _ _ h := sup_le_sup_right ((complFiltration μ ℱ).mono h) _
  le' t := sup_le ((complFiltration μ ℱ).le t)
    (MeasurableSpace.generateFrom_le fun _ hN ↦ NullMeasurableSet.of_null hN)

variable (μ ℱ) in
/-- **The usual augmentation.** -/
def augFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω μ)) :=
  (preAug μ ℱ).rightCont

instance : (augFiltration μ ℱ).IsRightContinuous := by
  unfold augFiltration
  infer_instance

theorem aug_null (S : Set (NullMeasurableSpace Ω μ)) (hS : μ.completion S = 0) :
    MeasurableSet[augFiltration μ ℱ 0] S :=
  Filtration.le_rightCont (preAug μ ℱ) 0 _
    (le_sup_right (a := complFiltration μ ℱ 0) _ (MeasurableSpace.measurableSet_generateFrom hS))

theorem compl_le_aug (t : ℝ≥0) : complFiltration μ ℱ t ≤ augFiltration μ ℱ t :=
  le_sup_left.trans (Filtration.le_rightCont (preAug μ ℱ) t)

/-- **The sources stay Brownian for the usual augmentation.** -/
theorem aug_brownian (hB : BrownianFiltration μ ℱ B) :
    BrownianFiltration μ.completion (augFiltration μ ℱ) (fun j t ω ↦ B j t (ofCompl μ ω)) := by
  have hBc := pull_brownian hB (measurePreserving_ofCompl (μ := μ))
  set B' : J → ℝ≥0 → NullMeasurableSpace Ω μ → ℝ := fun j t ω ↦ B j t (ofCompl μ ω)
  refine ⟨hBc.brownian, fun j t ↦ (hBc.adapted j t).mono (compl_le_aug t), hBc.joint_independent,
    fun s ↦ ?_⟩
  set X : J × ℝ≥0 → NullMeasurableSpace Ω μ → ℝ := fun p ω ↦ B' p.1 (s + p.2) ω - B' p.1 s ω
  have hX : ∀ p, AEMeasurable (X p) μ.completion := fun p ↦
    ((hBc.measurable p.1 _).sub (hBc.measurable p.1 _)).aemeasurable
  have hcont : ∀ᵐ ω ∂μ.completion, ∀ j, Continuous fun t ↦ B' j t ω :=
    ae_all_iff.mpr fun j ↦ (hBc.brownian j).cont
  set u : ℕ → ℝ≥0 := fun n ↦ s + ((n : ℝ≥0) + 1)⁻¹
  have hu : Tendsto u atTop (𝓝 s) := by
    have h : Tendsto (fun n : ℕ ↦ ((n : ℝ≥0) + 1)⁻¹) atTop (𝓝 0) := by
      rw [← NNReal.tendsto_coe]
      refine (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n ↦ ?_
      push_cast
      rw [one_div]
    have h2 := (tendsto_const_nhds (x := s)).add h
    rwa [add_zero] at h2
  have hus : ∀ n, s < u n := fun n ↦ lt_add_of_pos_right s (by positivity)
  have key : ∀ A, MeasurableSet[augFiltration μ ℱ s] A → ∀ (I : Finset (J × ℝ≥0))
      (f : (Π p : I, ℝ) →ᵇ ℝ), ∫ ω in A, f (fun p : I ↦ X p ω) ∂μ.completion =
        μ.completion.real A * ∫ ω, f (fun p : I ↦ B' p.1.1 p.1.2 ω) ∂μ.completion := by
    intro A hA I f
    have hn : ∀ n, ∫ ω in A, f (fun p : I ↦ B' p.1.1 (u n + p.1.2) ω - B' p.1.1 (u n) ω)
        ∂μ.completion = μ.completion.real A * ∫ ω, f (fun p : I ↦ B' p.1.1 p.1.2 ω)
          ∂μ.completion := by
      intro n
      have hA' : MeasurableSet[preAug μ ℱ (u n)] A := by
        have h := hA
        unfold augFiltration at h
        rw [Filtration.rightCont_eq] at h
        exact (iInf₂_le (u n) (hus n) : _ ≤ preAug μ ℱ (u n)) A h
      obtain ⟨A', hA'm, hAe⟩ := exists_ae_eq_of_sup_null hA'
      have hsm := hBc.setIntegral_futureAt_bcf (isStoppingTime_const (complFiltration μ ℱ) (u n))
        (A := A') (by rw [IsStoppingTime.measurableSpace_const]; exact hA'm)
        (fun p : I ↦ (p : J × ℝ≥0)) f
      rw [setIntegral_congr_set hAe, Measure.real, measure_congr hAe]
      exact hsm
    have hlim : Tendsto (fun n ↦ ∫ ω in A, f (fun p : I ↦ B' p.1.1 (u n + p.1.2) ω -
        B' p.1.1 (u n) ω) ∂μ.completion) atTop (𝓝 (∫ ω in A, f (fun p : I ↦ X p ω)
          ∂μ.completion)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖) (fun n ↦ ?_)
        (integrable_const _) (fun n ↦ .of_forall fun ω ↦ f.norm_coe_le_norm _) ?_
      · exact (f.continuous.measurable.comp (Measurable.of_eval fun p ↦
          ((hBc.measurable p.1.1 _).sub (hBc.measurable p.1.1 _)))).aestronglyMeasurable
      · filter_upwards [ae_restrict_of_ae hcont] with ω hc
        apply (f.continuous.tendsto _).comp
        apply tendsto_pi_nhds.mpr
        intro p
        exact ((hc p.1.1).tendsto _ |>.comp (hu.add_const p.1.2)).sub
          ((hc p.1.1).tendsto _ |>.comp hu)
    simp_rw [hn] at hlim
    exact (tendsto_nhds_unique tendsto_const_nhds hlim).symm
  apply indep_comap_process_of_bcf ((augFiltration μ ℱ).le s) hX
  intro A hA I f
  rw [key A hA I f]
  have h1 := key univ MeasurableSet.univ I f
  rw [Measure.restrict_univ, Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at h1
  rw [h1]

end
end MindFormal.A914PrimitiveLaw
