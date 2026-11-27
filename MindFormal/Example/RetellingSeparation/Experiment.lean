import MindFormal.Example.RetellingSeparation.World
import MindFormal.Run.SupportRecords
import MindFormal.Run.RestartedExcursion
set_option linter.style.header false

/-! S1–S4: the admitted original-noise experiment. The finite solver
radius is adapter data; no state or clock enclosure is a hypothesis. -/
namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

def preparation : PhysicalState 15 1 Unit Unit := ⟨preparedState, preparedState_physical⟩

def experiment (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool)
    (X : PhysicalState 15 1 Unit Unit) : StateExperiment Ω 15 1 Unit Unit Sources where
  mind := mind s
  admission := admission hs
  ground := G
  completed := hG
  world := world s G use sourceQuery high
  start := ⟨fun _ ↦ X, measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const (μ := G.μ) X.val
  horizon := horizon
  radius := 200000
  radius_pos := by norm_num
  inputBound := 60
  allow := fun _ _ ↦ 1
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ s
  bound_pos := fun _ ↦ hs
  amp_bound := by
    intro c z _ _ _
    change (∑ j, (s*(loading c j : ℝ))^2) ≤ s^2
    rcases c with c | (c | (c | c)) <;>
      simp [loading, apply_ite, ite_pow, sq_nonneg]

theorem experiment_initial (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool)
    (X : PhysicalState 15 1 Unit Unit) (ω : Ω) :
    ((experiment s hs G hG use sourceQuery high X).supportHistory ω).state 0 = X.val := by
  rw [physicalGlobal_state_zero]
  rfl

theorem own_innovations (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool)
    (X : PhysicalState 15 1 Unit Unit) :
    ∀ᵐ ω ∂G.μ, ∀ t ≤ horizon, ∀ c,
      (experiment s hs G hG use sourceQuery high X).ownPath t ω c =
        match c with
        | .inl ij => s*G.brownian (.inl ij) t ω
        | .inr (.inl i) => s*G.brownian (.inr (.inl i)) t ω
        | .inr (.inr (.inl (i,_,_))) => s*G.brownian (.inr (.inr i)) t ω
        | .inr (.inr (.inr _)) => 0 := by
  filter_upwards [(experiment s hs G hG use sourceQuery high X).ownPath_constant
    (mind_constant s)] with ω hω t ht c
  rw [hω t ht]
  rcases c with c | (c | (c | c)) <;>
    simp [loadedSum, mind_constant, loading, experiment, apply_ite, ite_mul,
      ]

end
end MindFormal.RetellingSeparation
