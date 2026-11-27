import MindFormal.Run.CompletedKernel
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

/-- The full computed current-state path, held at completion afterwards.
It retains world-memory and clock-duration jumps as well as physical arrays. -/
def completedPath (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (p : (P H).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ)))
    (t : HorizonTime (H : ℝ)) : (P H).State :=
  W.stateAt admission constant complete start H p
    ⟨min (t : ℝ) ((P H).stepDuration participants p),
      le_min t.property.1 (NNReal.coe_nonneg _), (min_le_left _ _).trans t.property.2⟩

/-- The entire completed path is measurable for the evaluation sigma
algebra, without requiring its jumping coordinates to be continuous. -/
theorem completedPath_measurable (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ)) :
    Measurable (W.completedPath admission constant complete start H participants) := by
  apply Measurable.of_eval
  intro t
  apply (W.stateAt_measurable admission constant complete start H).comp
    (f := fun p : (P H).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ)) ↦
      (p, (⟨min (t : ℝ) ((P H).stepDuration participants p),
        le_min t.property.1 (NNReal.coe_nonneg _),
        (min_le_left _ _).trans t.property.2⟩ : HorizonTime (H : ℝ))))
  exact measurable_id.prodMk ((measurable_const.min (measurable_coe_nnreal_real.comp
    ((P H).stepDuration_measurable participants))).subtype_mk)

/-- The original current-state path through declared completion, then
held at its original endpoint. It is an output, not an enlarged state. -/
def actualCompletedPath (τ : Ω → ℝ≥0) (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (ω : Ω) (t : HorizonTime (H : ℝ)) : (P H).State :=
  X (fun η ↦ @HAdd.hAdd ℝ≥0 ℝ≥0 ℝ≥0 inferInstance (τ η)
    (min (⟨t,t.property.1⟩ : ℝ≥0)
      (W.completionTime admission constant complete start τ H participants η - τ η))) ω

/-- On one almost-sure event the whole completed original path equals
the computed path, including every memory and clock-duration read. -/
theorem completedPath_actual (τ : Ω → ℝ≥0) (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ)) :
    W.actualCompletedPath admission constant complete start τ H participants =ᵐ[G.μ] fun ω ↦
      W.completedPath admission constant complete start H participants (X τ ω, fresh τ ω) := by
  filter_upwards [W.stateAt_actual_path admission constant complete start τ H,
    W.stepDuration_actual admission constant complete start τ H participants] with ω hx hc
  funext t
  let q := (X τ ω, fresh τ ω)
  let u : HorizonTime (H : ℝ) :=
    ⟨min (t : ℝ) ((P H).stepDuration participants q),
      le_min t.property.1 (NNReal.coe_nonneg _), (min_le_left _ _).trans t.property.2⟩
  refine (W.currentState_time_congr admission constant complete start _ _ ω ?_).trans (hx u)
  rw [hc, add_tsub_cancel_left]
  apply NNReal.eq
  simp only [NNReal.coe_add, NNReal.coe_min, u]
  rfl

/-- Full completed record: both timed native histories, complete endpoint
states, duration, and the entire intervening current-state path. -/
def completedFullRecord (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (p : (P H).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ))) :=
  (W.completedRecord admission constant complete start H participants p,
    W.completedPath admission constant complete start H participants p)

theorem completedFullRecord_measurable (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ)) :
    Measurable (W.completedFullRecord admission constant complete start H participants) :=
  (W.completedRecord_measurable admission constant complete start H participants).prodMk
    (W.completedPath_measurable admission constant complete start H participants)

/-- The full original record, with the same path and event outputs. -/
def actualCompletedFullRecord (τ : Ω → ℝ≥0) (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (ω : Ω) :=
  (W.actualCompletedRecord admission constant complete start τ H participants ω,
    W.actualCompletedPath admission constant complete start τ H participants ω)

theorem completedFullRecord_actual (τ : Ω → ℝ≥0) (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ)) :
    W.actualCompletedFullRecord admission constant complete start τ H participants =ᵐ[G.μ]
      fun ω ↦ W.completedFullRecord admission constant complete start H participants
        (X τ ω, fresh τ ω) := by
  filter_upwards [W.completedRecord_actual admission constant complete start τ H participants,
    W.completedPath_actual admission constant complete start τ H participants] with ω hr hp
  exact congrArg₂ Prod.mk hr hp

/-- The full conditional marked law at declared completion, including
measurable joint tests of the entire stopped state path and both native
histories. The only read hold is integrability of the actual test. -/
theorem completedFullRecord_condExp {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (f : ((P H).Record × ℝ≥0) × (HorizonTime (H : ℝ) → (P H).State) → ℝ)
    (hf : Measurable f)
    (hi : Integrable (fun ω ↦ f
      (W.actualCompletedFullRecord admission constant complete start τ H participants ω)) G.μ) :
    G.μ[fun ω ↦ f (W.actualCompletedFullRecord admission constant complete start τ H participants ω)
      | hτ.measurableSpace] =ᵐ[G.μ] fun ω ↦ ∫ w, f
        (W.completedFullRecord admission constant complete start H participants (X τ ω,w))
          ∂(E).freshLaw := by
  have := G.probability
  have he :=
    (W.completedFullRecord_actual admission constant complete start τ H participants).fun_comp f
  exact (condExp_congr_ae he).trans
    (W.world.sourceLaw.condExp_continuousFuture complete hτ
      (W.currentState_measurable admission constant complete start hτ)
      (hf.comp (W.completedFullRecord_measurable admission constant complete start H participants))
      (hi.congr he))

end HomogeneousGroupWorld
end
end MindFormal
