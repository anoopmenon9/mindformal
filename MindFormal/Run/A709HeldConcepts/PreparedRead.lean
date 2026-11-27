import MindFormal.Run.A709HeldConcepts.ScalarPassage
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A709HeldConcepts
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory A699Shared
open scoped NNReal
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Declared preparation information for a supplied complete experiment.
All learned rows, values and traces are included in the prepared state.
This supplies no law, winning event or acquisition conclusion. -/
structure PreparedRead (a : A) where
  state : MindState (Fin (N a)) (n a) (V a) (Λ a)
  input : Fin (N a) → ℝ
  focus : Fin (N a) → ℝ
  initial : ∀ᵐ ω ∂μ, E.observed.path a 0 ω = state ∧
    E.observed.input 0 ω a = input ∧ E.observed.rawMode 0 ω a = focus

namespace PreparedRead
variable {E} {a : A} (P : PreparedRead E a)

def raw (i : Fin (N a)) : ℝ := rawInput
  (fun j ↦ (E.observed.member a).drift.drive (P.input j) (P.focus j) (mindValue P.state j))
  (fun j ↦ (E.observed.member a).drift.residue (mindTrace P.state j))
  (mindRelation P.state) (mindActivity P.state) i

def useful : Fin (N a) → ℝ := assembledInputs (E.observed.member a).drift
  P.input P.focus P.state

def completePool : ℝ := pool (E.observed.member a).activity.σ P.useful
def remaining (i : Fin (N a)) : ℝ := P.completePool - P.useful i
def clippedTarget (i : Fin (N a)) : ℝ :=
  normalizedTarget (E.observed.member a).activity.σ (E.observed.member a).activity.g P.useful i

theorem completePool_pos : 0 < P.completePool := pool_pos _ _
  (E.observed.member a).activity.σ_pos (fun _ ↦ (E.observed.member a).transform.nonneg _)

theorem useful_add_remaining (i : Fin (N a)) :
    P.useful i + P.remaining i = P.completePool := by
  dsimp [remaining]
  ring

theorem clippedTarget_full_load (i : Fin (N a)) :
    P.clippedTarget i = max (P.useful i / (P.useful i + P.remaining i) -
      (E.observed.member a).activity.g) 0 := by
  rw [P.useful_add_remaining]
  rfl

theorem target_at_preparation : ∀ᵐ ω ∂μ, ∀ i,
    target E.observed a 0 ω i = P.clippedTarget i := by
  filter_upwards [P.initial] with ω h i
  simp only [target, support, h.1, h.2.1, h.2.2, clippedTarget, useful]

end PreparedRead
end
end MindFormal.A709HeldConcepts
