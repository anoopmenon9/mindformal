import MindFormal.Example.A695LogicPaper.TC7LinkMargins
import MindFormal.Run.StateOwn

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MeasureTheory MindFormal.OmissionTests
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]

def smallStartState : PhysicalState 6 1 Unit Unit := by
  refine ⟨smallState 0,?_,?_⟩
  · intro i
    exact (tc7Levels_properties.1 i).le
  · intro i l
    exact (tc7Levels_properties.1 i).le

/-- A bounded time input defines a causal world on every strict-past
record. This is a primitive input constructor, not a response certificate. -/
def smallWorld {ν lam : ℚ} (hν : 0<ν) (hlam : 0<lam)
    (ε : ℝ) (hε : 0<ε) (noise : ℝ) (ground : EquationGround Ω Unit)
    (u : ℝ → Fin 6 → ℝ) (hu : Measurable u) {U : ℝ}
    (hU : 0 ≤ U) (hub : ∀ t,‖u t‖ ≤ U) (hun : ∀ t,0 ≤ u t) :
    ConstructedWorld (smallInstance hν hlam ε hε noise) ground where
  world := fun t _ _ ↦ u t
  causal := {
    joint := by
      change Measurable (fun p : (ℝ≥0×{h : FiniteActionHistory (Fin 6) //
        ChronologicalHistory h})×Ω ↦ u p.1.1)
      exact hu.comp (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst))
    history_progressive := fun H ↦ by
      change Measurable[(inferInstance : MeasurableSpace
        (Iic H×{h : FiniteActionHistory (Fin 6) // ChronologicalHistory h})).prod
        (ground.filtration H)] (fun p : (Iic H×
        {h : FiniteActionHistory (Fin 6) // ChronologicalHistory h})×Ω ↦
          u (p.1.1 : ℝ≥0))
      exact hu.comp (measurable_subtype_coe.comp
        (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)))
    common_bound := Filter.Eventually.of_forall (fun _ _ _ _ _ ↦
      ⟨U,hU,fun t _ ↦ hub t⟩) }
  nonnegative := fun _ _ _ t _ ↦ hun t
  off_sensed := by
    intro _ _ _ _ _ i hi
    exact False.elim (hi (by
      simp [smallInstance,smallData,omissionData,RationalMind.toInstance]))

/-- The two protocols use this same admitted mind and start on their
same finite original ground. Every nontrace row has the positive shared
loading; the driver is the installed native state experiment's own one. -/
def smallExperiment {ν lam : ℚ} (hν : 0<ν) (hlam : 0<lam)
    (ε : ℝ) (hε : 0<ε) (noise : ℝ) (hn : 0<noise)
    (ground : EquationGround Ω Unit) (complete : CompletedEquationGround ground)
    (H : ℝ≥0) (u : ℝ → Fin 6 → ℝ) (hu : Measurable u) {U : ℝ}
    (hU : 0 ≤ U) (hub : ∀ t,‖u t‖ ≤ U) (hun : ∀ t,0 ≤ u t) :
    StateExperiment Ω 6 1 Unit Unit Unit where
  mind := smallInstance hν hlam ε hε noise
  admission := small_admission hν hlam ε hε hn
  ground := ground
  completed := complete
  world := smallWorld hν hlam ε hε noise ground u hu hU hub hun
  start := ⟨fun _ ↦ smallStartState,measurable_const⟩
  start_sq := by let := ground.probability; exact memLp_const _
  horizon := H
  radius := 1
  radius_pos := by norm_num
  inputBound := 1
  allow := fun a _ ↦ noise*a ()
  allow_pos := fun a ha _ ↦ mul_pos hn (ha ())
  bound := fun _ ↦ noise
  bound_pos := fun _ ↦ hn
  amp_bound := by
    intro c z _ _ _
    rcases c with c | (c | (c | c)) <;>
      simp [smallInstance,smallData,omissionData,RationalMind.toInstance,sq_nonneg]

end
end MindFormal.A695LogicPaper.TC7
