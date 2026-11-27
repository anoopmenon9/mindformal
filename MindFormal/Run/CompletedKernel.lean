import MindFormal.Run.HomogeneousCompletion
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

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
local notation "fresh" => BrownianFiltration.continuousFuture
  (Sum.elim G.brownian W.world.privateSource)
local instance : IsProbabilityMeasure (E).freshLaw := AdmittedGroup.freshLaw_probability E

/-- The state-selected completion or idle transition on the exact current-state
space, computed from the world's own fresh-source law. -/
def completedKernel (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ)) : Kernel (P H).State (P H).State :=
  ((Kernel.id : Kernel (P H).State (P H).State).prod
    (Kernel.const (P H).State (E).freshLaw)).map
      (W.completedUpdate admission constant complete start H participants)

instance completedKernel_markov (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ)) :
    IsMarkovKernel (W.completedKernel admission constant complete start H participants) :=
  Kernel.IsMarkovKernel.map _
    (W.completedUpdate_measurable admission constant complete start H participants)

theorem completedKernel_comp (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (π : Measure (P H).State) [SFinite π] :
    W.completedKernel admission constant complete start H participants ∘ₘ π =
      (π.prod (E).freshLaw).map
        (W.completedUpdate admission constant complete start H participants) := by
  rw [completedKernel, ← Measure.map_comp _ _
    (W.completedUpdate_measurable admission constant complete start H participants),
    ← Measure.compProd_eq_comp_prod, Measure.compProd_const]

/-- The original state distribution at the declared completion is the
constructed completed kernel applied to its actual entering distribution. -/
theorem completed_next_distribution {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ)) :
    G.μ.map (X (W.completionTime admission constant complete start τ H participants)) =
      W.completedKernel admission constant complete start H participants ∘ₘ G.μ.map (X τ) := by
  have := G.probability
  have hx := (W.currentState_measurable admission constant complete start hτ).mono
    hτ.measurableSpace_le le_rfl
  have hw := W.world.sourceLaw.continuousFuture_measurable complete hτ
  rw [Measure.map_congr (W.completedUpdate_actual admission constant complete start τ H
    participants)]
  change G.μ.map ((W.completedUpdate admission constant complete start H participants) ∘
    fun ω ↦ (X τ ω, fresh τ ω)) = _
  rw [← Measure.map_map
    (W.completedUpdate_measurable admission constant complete start H participants) (hx.prodMk hw),
    W.input_distribution admission constant complete start hτ]
  exact (W.completedKernel_comp admission constant complete start H participants _).symm

/-- The whole completed-record distribution is the computed pushforward
of actual entering law times own fresh law. -/
theorem completed_record_distribution {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ)) :
    G.μ.map (W.actualCompletedRecord admission constant complete start τ H participants) =
      ((G.μ.map (X τ)).prod (E).freshLaw).map
        (W.completedRecord admission constant complete start H participants) := by
  have hx := (W.currentState_measurable admission constant complete start hτ).mono
    hτ.measurableSpace_le le_rfl
  have hw := W.world.sourceLaw.continuousFuture_measurable complete hτ
  rw [Measure.map_congr (W.completedRecord_actual admission constant complete start τ H
    participants)]
  change G.μ.map ((W.completedRecord admission constant complete start H participants) ∘
    fun ω ↦ (X τ ω, fresh τ ω)) = _
  rw [← Measure.map_map
    (W.completedRecord_measurable admission constant complete start H participants) (hx.prodMk hw),
    W.input_distribution admission constant complete start hτ]

/-- Actual recursively completed encounters iterate this same native
kernel, starting at the actual preparation law. -/
theorem completed_iterate_distribution {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (k : ℕ) :
    G.μ.map (X (W.completionTimes admission constant complete start τ H participants k)) =
      MinorizedInvariant.iterate
        (W.completedKernel admission constant complete start H participants) (G.μ.map (X τ)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [HomogeneousGroupWorld.completionTimes,
      W.completed_next_distribution admission constant complete start
        (W.completionTimes_stopping admission constant complete start hτ H participants k)
        H participants,
      MinorizedInvariant.iterate_succ, ih]

/-- The original chapter 17 iteration statement is the general menu
iteration at a constant list read, with its original actual times. -/
theorem completed_fixed_iterate_distribution {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (H : ℝ≥0) (participants : List A) (k : ℕ) :
    G.μ.map (X ((E).completionTimes τ H participants k)) =
      MinorizedInvariant.iterate
        (W.completedKernel admission constant complete start H participants) (G.μ.map (X τ)) k := by
  rw [← W.completionTimes_fixed admission constant complete start τ H participants k]
  exact W.completed_iterate_distribution admission constant complete start hτ H
    (CompletionMenu.fixed participants) k

/-- At each declared completion the next full record has the same
conditional marked law given the whole original stopped past. -/
theorem completed_iterate_condExp {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (k : ℕ)
    (f : (P H).Record × ℝ≥0 → ℝ) (hf : Measurable f)
    (hi : Integrable (fun ω ↦ f (W.actualCompletedRecord admission constant complete start
      (W.completionTimes admission constant complete start τ H participants k)
      H participants ω)) G.μ) :
    ∃ hk : IsStoppingTime G.filtration
        (fun ω ↦
          (W.completionTimes admission constant complete start τ H participants k ω : WithTop ℝ≥0)),
      G.μ[fun ω ↦ f (W.actualCompletedRecord admission constant complete start
        (W.completionTimes admission constant complete start τ H participants k)
        H participants ω) | hk.measurableSpace] =ᵐ[G.μ]
        fun ω ↦ ∫ w, f (W.completedRecord admission constant complete start H participants
          (X (W.completionTimes admission constant complete start τ H participants k) ω,w))
          ∂(E).freshLaw :=
  ⟨W.completionTimes_stopping admission constant complete start hτ H participants k,
    W.completedRecord_condExp admission constant complete start
      (W.completionTimes_stopping admission constant complete start hτ H participants k)
      H participants f hf hi⟩

end HomogeneousGroupWorld
end
end MindFormal
