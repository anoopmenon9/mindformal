import MindFormal.Run.A914PrimitiveLaw.PrimitiveLaw
set_option linter.style.header false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 8

/-! The law of the primitives is the product of the entering law and the
law of the original source paths. The entering information and the
presentation's randomness are known at the start; the source paths are,
almost surely, their own increments from the start, which are independent
of everything known then. A Borel set of continuous paths is a set of their
values at all times, so it is read through those increments. -/

namespace MindFormal.A914PrimitiveLaw
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld
open scoped NNReal ENNReal

variable {A J : Type*} [Fintype A] [Fintype J] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] {Z : Type*} [MeasurableSpace Z]

/-- The values of the continuous source paths at all times. -/
def sourceValues (w : J → C(ℝ≥0, ℝ)) (p : J × ℝ≥0) : ℝ := w p.1 p.2

theorem measurable_sourceValues : Measurable (sourceValues (J := J)) :=
  Measurable.of_eval fun p ↦ ((continuous_eval_const p.2).measurable).comp
    (measurable_pi_apply p.1)

/-- Every Borel set of continuous source paths is a set of their values. -/
theorem exists_values_preimage {T : Set (J → C(ℝ≥0, ℝ))} (hT : MeasurableSet T) :
    ∃ T' : Set (J × ℝ≥0 → ℝ), MeasurableSet T' ∧ T = sourceValues ⁻¹' T' := by
  let m : MeasurableSpace (J → C(ℝ≥0, ℝ)) :=
    MeasurableSpace.comap sourceValues inferInstance
  have hval : ∀ (j : J) (t : ℝ≥0),
      @Measurable (J → C(ℝ≥0, ℝ)) ℝ m _ (fun w ↦ w j t) := fun j t ↦
    @Measurable.comp _ _ _ m _ _ (fun v : J × ℝ≥0 → ℝ ↦ v (j, t)) sourceValues
      (measurable_pi_apply (j, t)) (Measurable.of_comap_le le_rfl)
  have hj : ∀ j : J, @Measurable (J → C(ℝ≥0, ℝ)) C(ℝ≥0, ℝ) m _ (fun w ↦ w j) := fun j ↦
    (@ContinuousMap.measurable_iff_eval ℝ≥0 ℝ _ _ _ _ _ _ _ _ (J → C(ℝ≥0, ℝ)) m
      (fun w ↦ w j)).mpr (hval j)
  have hid : @Measurable (J → C(ℝ≥0, ℝ)) (J → C(ℝ≥0, ℝ)) m MeasurableSpace.pi id :=
    @Measurable.of_eval (J → C(ℝ≥0, ℝ)) J (fun _ ↦ C(ℝ≥0, ℝ)) m (fun _ ↦ inferInstance) id hj
  obtain ⟨T', hT', he⟩ := hid hT
  exact ⟨T', hT', he.symm⟩

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  [ℱ.IsRightContinuous] (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB} {ζ : Ω → Z}

include hnull in
/-- **The primitive law is the entering law times the law of the source paths.** -/
theorem primLaw_eq_prod (hζ : Measurable[ℱ 0] ζ) :
    primLaw μ E ζ = (μ.map fun ω ↦ (primitives E ζ ω).1).prod
      (μ.map fun ω ↦ (primitives E ζ ω).2) := by
  have hΦ := primitives_measurable (E := E) hnull hζ
  have hf : Measurable fun ω ↦ (primitives E ζ ω).1 := measurable_fst.comp hΦ
  have hg : Measurable fun ω ↦ (primitives E ζ ω).2 := measurable_snd.comp hΦ
  have hind : IndepFun (fun ω ↦ (primitives E ζ ω).1) (fun ω ↦ (primitives E ζ ω).2) μ := by
    rw [IndepFun_iff]
    rintro _ _ ⟨S, hS, rfl⟩ ⟨T, hT, rfl⟩
    obtain ⟨T', hT', rfl⟩ := exists_values_preimage hT
    have h1 : MeasurableSet[ℱ 0] ((fun ω ↦ (primitives E ζ ω).1) ⁻¹' S) :=
      primitives_entering hζ hS
    set incr : Ω → J × ℝ≥0 → ℝ := fun ω p ↦ B p.1 (0 + p.2) ω - B p.1 0 ω
    have hzero : ∀ᵐ ω ∂μ, ∀ j, B j 0 ω = 0 :=
      ae_all_iff.mpr fun j ↦ (hB.brownian j).toIsPreBrownianReal.eval_zero_ae_eq_zero
    have hae : (fun ω ↦ (primitives E ζ ω).2) ⁻¹' (sourceValues ⁻¹' T') =ᵐ[μ] incr ⁻¹' T' := by
      filter_upwards [sourceVersion_ae hB, hzero] with ω h h0
      have he : sourceValues (primitives E ζ ω).2 = incr ω := by
        funext p
        simp only [sourceValues, primitives, pathCode, ContinuousMap.coe_mk, incr, zero_add,
          h0, sub_zero]
        exact h p.1 p.2
      change (sourceValues (primitives E ζ ω).2 ∈ T') = (incr ω ∈ T')
      rw [he]
    have hind0 := hB.future_independent 0
    rw [Indep_iff] at hind0
    have hi := hind0 _ _ h1 ⟨T', hT', rfl⟩
    rw [measure_congr (EventuallyEqSet.inter EventuallyEq.rfl hae), measure_congr hae]
    exact hi
  rw [primLaw, ← (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mp hind]

end
end MindFormal.A914PrimitiveLaw
