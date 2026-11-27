import MindFormal.Run.CompletedKernel
import MindFormal.Tools.DurationOccupation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]
  {I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J}
  {G : EquationGround Ω J}

namespace HomogeneousGroupWorld
variable (W : HomogeneousGroupWorld I G) (admission : ∀ a, InstanceAdmission (I a))
  (constant : ∀ a, ConstantInstanceNoise (I a)) (complete : CompletedEquationGround G)
  (start : (a : A) → EquationStart G (N a) (n a) (T a) (Λ a))

local notation "E" => W.group admission constant complete start
local notation "X" => W.currentState admission constant complete start
local notation "P" => W.program admission constant complete start
local instance : IsProbabilityMeasure (E).freshLaw := AdmittedGroup.freshLaw_probability E

/-- Joint measurability of the full-state occupation read, extended
outside the segment by projection to its closed time interval. -/
theorem stateAt_projected_measurable (H : ℝ≥0) :
    Measurable (fun p : ((P H).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ))) × ℝ ↦
      W.stateAt admission constant complete start H p.1
        (Set.projIcc 0 (H : ℝ) H.coe_nonneg p.2)) := by
  apply (W.stateAt_measurable admission constant complete start H).comp
    (f := fun p : ((P H).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ))) × ℝ ↦
      (p.1, Set.projIcc 0 (H : ℝ) H.coe_nonneg p.2))
  exact measurable_fst.prodMk (continuous_projIcc.measurable.comp measurable_snd)

/-- OM1.1's duration-weighted complete-state occupation, using the selected
completion or idle interval and the identified original state read. -/
def completedOccupation (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (π : Measure (P H).State) :
    Measure (P H).State :=
  DurationOccupation.occupation (π.prod (E).freshLaw) ((P H).stepDuration participants)
    (fun p ↦ W.stateAt admission constant complete start H p.1
      (Set.projIcc 0 (H : ℝ) H.coe_nonneg p.2))

/-- Positive mean duration normalizes native completed occupation to a
probability. The deadline proves finiteness; invariance is not needed here. -/
theorem completedOccupation_probability (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (π : Measure (P H).State) [IsProbabilityMeasure π]
    (positive : DurationOccupation.mean (π.prod (E).freshLaw)
      ((P H).stepDuration participants) ≠ 0) :
    IsProbabilityMeasure
      (W.completedOccupation admission constant complete start H participants π) := by
  apply DurationOccupation.occupation_probability _
    ((P H).stepDuration_measurable participants)
    (W.stateAt_projected_measurable admission constant complete start H) positive
  exact DurationOccupation.mean_ne_top _ _ H fun p ↦ by
    simpa only [Real.toNNReal_coe] using (P H).stepDuration_le participants p

/-- Every nonnegative measurable occupation test is its expected native
time integral divided by expected completion duration. -/
theorem completedOccupation_lintegral (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (π : Measure (P H).State) (f : (P H).State → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f z ∂W.completedOccupation admission constant complete start H participants π =
      (DurationOccupation.mean (π.prod (E).freshLaw)
        ((P H).stepDuration participants))⁻¹ *
          ∫⁻ p, ∫⁻ t in Ico 0 ((P H).stepDuration participants p : ℝ),
            f (W.stateAt admission constant complete start H p
              (Set.projIcc 0 (H : ℝ) H.coe_nonneg t)) ∂volume ∂(π.prod (E).freshLaw) :=
  DurationOccupation.occupation_lintegral _ ((P H).stepDuration_measurable participants)
    (W.stateAt_projected_measurable admission constant complete start H) f hf

/-- Finite marks of the complete native record, retaining all forced,
free, timeout and no-act outcomes in the parent probability. -/
def completedMarkedLaw (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (π : Measure (P H).State) [IsProbabilityMeasure π]
    {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    (mark : (P H).Record × ℝ≥0 → R) (hm : Measurable mark) : MarkedMass R :=
  MarkedMass.ofLaw (π.prod (E).freshLaw)
    (mark ∘ W.completedRecord admission constant complete start H participants)
    (hm.comp (W.completedRecord_measurable admission constant complete start H participants))

/-- Every computed completed-mark mass is its probability on the original
run at the actual declared completion. -/
theorem completed_marked_mass_actual {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    (mark : (P H).Record × ℝ≥0 → R) (hm : Measurable mark) (r : R) :
    letI := G.probability
    (W.completedMarkedLaw admission constant complete start H participants (G.μ.map (X τ))
      mark hm).mass r = G.μ.real ((mark ∘ W.actualCompletedRecord admission constant complete start
        τ H participants) ⁻¹' {r}) := by
  have := G.probability
  have hx := (W.currentState_measurable admission constant complete start hτ).mono
    hτ.measurableSpace_le le_rfl
  have hw := W.world.sourceLaw.continuousFuture_measurable complete hτ
  have hr : AEMeasurable
      (W.actualCompletedRecord admission constant complete start τ H participants) G.μ :=
    ((W.completedRecord_measurable admission constant complete start H participants).comp
      (hx.prodMk hw)).aemeasurable.congr
        (W.completedRecord_actual admission constant complete start τ H participants).symm
  have he := congrArg (fun μ : Measure ((P H).Record × ℝ≥0) ↦ μ (mark ⁻¹' {r}))
    (W.completed_record_distribution admission constant complete start hτ H participants)
  rw [Measure.map_apply_of_aemeasurable hr (hm (measurableSet_singleton r)),
    Measure.map_apply
      (W.completedRecord_measurable admission constant complete start H participants)
      (hm (measurableSet_singleton r))] at he
  exact (congrArg ENNReal.toReal he).symm

/-- The free-act marginal of a completed encounter is normalized exactly
when its free mass is positive, with all parent masses identified natively. -/
theorem completed_free_read {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    {R C : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    [Fintype C] [DecidableEq C] (mark : (P H).Record × ℝ≥0 → R) (hm : Measurable mark)
    (free : R → Bool) (act : R → C)
    (positiveFree : letI := G.probability
      0 < (W.completedMarkedLaw admission constant complete start H participants
        (G.μ.map (X τ)) mark hm).accepted free) :
    letI := G.probability
    let M := W.completedMarkedLaw admission constant complete start H participants
      (G.μ.map (X τ)) mark hm
    (∀ r, M.mass r = G.μ.real ((mark ∘ W.actualCompletedRecord admission constant complete start
      τ H participants) ⁻¹' {r})) ∧
      (∀ c, 0 ≤ M.price free act c) ∧ (∑ c, M.price free act c) = 1 := by
  have := G.probability
  exact ⟨W.completed_marked_mass_actual admission constant complete start hτ H participants mark hm,
    MarkedMass.accepted_price_normalized _ free act positiveFree⟩

/-- Invariant completed flow has identical incoming and outgoing full-state
marginals. This is the entry's settling hold, not stationarity of a finite
preparation time and not an assumed equality of endpoint expectations. -/
theorem completed_endpoints_identDistrib (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (π : Measure (P H).State) [IsProbabilityMeasure π]
    (invariant : W.completedKernel admission constant complete start H participants ∘ₘ π = π) :
    IdentDistrib (W.completedUpdate admission constant complete start H participants) Prod.fst
      (π.prod (E).freshLaw) (π.prod (E).freshLaw) := by
  refine ⟨(W.completedUpdate_measurable admission constant complete start H
    participants).aemeasurable,
    measurable_fst.aemeasurable, ?_⟩
  rw [← W.completedKernel_comp admission constant complete start H participants, invariant,
    Measure.map_fst_prod, measure_univ, one_smul]

/-- Every integrable full-state observable has zero expected endpoint
increment in a settled completed encounter. Component drift equations and
stopped innovation centering are separate from this marginal statement. -/
theorem completed_endpoint_balance (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (π : Measure (P H).State) [IsProbabilityMeasure π]
    (invariant : W.completedKernel admission constant complete start H participants ∘ₘ π = π)
    (f : (P H).State → ℝ) (hf : Measurable f)
    (hi : Integrable (fun p : (P H).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ)) ↦ f p.1)
      (π.prod (E).freshLaw)) :
    (∫ p, f (W.completedUpdate admission constant complete start H participants p) - f p.1
      ∂(π.prod (E).freshLaw)) = 0 := by
  have he := (W.completed_endpoints_identDistrib admission constant complete start H participants
    π invariant).comp hf
  exact (integral_sub (he.integrable_iff.mpr hi) hi).trans (sub_eq_zero.mpr he.integral_eq)

end HomogeneousGroupWorld
end
end MindFormal
