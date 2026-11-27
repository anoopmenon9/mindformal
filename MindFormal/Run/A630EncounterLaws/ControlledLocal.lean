import MindFormal.Run.GroupsWorld.InputProperties
import MindFormal.Run.GroupsWorld.PhysicalNative
import MindFormal.Run.GroupsWorld.InheritedProcess
import MindFormal.Run.GroupsWorld.PrimitiveWorld

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω A P D J : Type*} [mΩ : MeasurableSpace Ω]
  {N : A → ℕ}

/-- A controlled receipt reads strictly past acts and only the player's
own delivered representation. The encoder and calendar are fixed across
games. The controlled commitments may include explicit outside outcomes. -/
def controlledInput (own : P → ℝ) (represent : ℝ → D) (zero : D)
    (commit : ℝ≥0 → Ω → P) (transcript : Ω → ActionHistories A N)
    (receive : ℝ≥0 → ((a : A) → FiniteActionHistory (Fin (N a))) →
      (ℝ≥0 → D) → Ω → Fin (N i) → ℝ) (t : ℝ≥0) (ω : Ω) : Fin (N i) → ℝ :=
  receive t (fun a ↦ actionPast t (transcript ω a).val)
    (fun s ↦ if s<t then represent (own (commit s ω)) else zero) ω

omit [MeasurableSpace Ω] in
theorem controlledInput_congr {i : A} (own other : P → ℝ) (same : own=other)
    (represent : ℝ → D) (zero : D) (commit : ℝ≥0 → Ω → P)
    (transcript : Ω → ActionHistories A N)
    (receive : ℝ≥0 → ((a : A) → FiniteActionHistory (Fin (N a))) →
      (ℝ≥0 → D) → Ω → Fin (N i) → ℝ) :
    controlledInput own represent zero commit transcript receive=
      controlledInput other represent zero commit transcript receive := by
  rw [same]

variable {i : A} {n : ℕ} {V Λ : Type*} [Fintype V] [Fintype Λ] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

omit [MeasurableSpace Ω] [Fintype V] [Countable J] in
/-- The full coefficient rule is informationally uncoupled at controlled
input: both relation writers, every value rate and horizon, traces, pool,
gain, and all original amplitude rows are evaluated without opponents'
payoff tables. No expectation or mean-zero innovation assertion is used. -/
theorem controlled_native_coefficients (I : EquationInstance (N i) n V Λ J)
    (U W : A → P → ℝ) (same : U i=W i) (represent : ℝ → D) (zero : D)
    (commit : ℝ≥0 → Ω → P) (transcript : Ω → ActionHistories A N)
    (receive : ℝ≥0 → ((a : A) → FiniteActionHistory (Fin (N a))) →
      (ℝ≥0 → D) → Ω → Fin (N i) → ℝ)
    (q : Fin (N i) → ℝ) (s : MindState (Fin (N i)) n V Λ) (t : ℝ≥0) (ω : Ω) :
    let u := controlledInput (U i) represent zero commit transcript receive t ω
    let w := controlledInput (W i) represent zero commit transcript receive t ω
    u=w ∧ assembledDrift I.drift u q s=assembledDrift I.drift w q s ∧
      I.amplitude (s,u,q)=I.amplitude (s,w,q) := by
  dsimp only
  rw [same]
  exact ⟨rfl,rfl,rfl⟩

/-- Concrete pathwise uniqueness for the controlled native equation.
The supplied objects are original-ground native realizations, not an
abstract solver interface. Holding the local focus stream, inherited
releases and innovations fixed also preserves both complete IV/V records. -/
theorem controlled_native_unique [ℱ.IsRightContinuous]
    (I : EquationInstance (N i) n V Λ J) (hI : HSInstanceAdmission I)
    (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (s₀ : Ω → MindState (Fin (N i)) n V Λ) (q : ℝ≥0 → Ω → Fin (N i) → ℝ)
    (U W : A → P → ℝ) (same : U i=W i) (represent : ℝ → D) (zero : D)
    (commit : ℝ≥0 → Ω → P) (transcript : Ω → ActionHistories A N)
    (receive : ℝ≥0 → ((a : A) → FiniteActionHistory (Fin (N a))) →
      (ℝ≥0 → D) → Ω → Fin (N i) → ℝ)
    (r : NativeInputRealization I.drift hI.nativeLoading hB H s₀
      (controlledInput (U i) represent zero commit transcript receive) q)
    (r' : NativeInputRealization I.drift hI.nativeLoading hB H s₀
      (controlledInput (W i) represent zero commit transcript receive) q)
    (hu : Progressive ℱ (controlledInput (U i) represent zero commit transcript receive))
    (hlocal : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T,
      ‖controlledInput (U i) represent zero commit transcript receive t ω‖ ≤ R)
    (hnull : ∀ s : Set Ω, μ s=0 → MeasurableSet[ℱ 0] s)
    (release : Ω → Bool → ℝ≥0) :
    ∀ᵐ ω ∂μ, (∀ t, r.path t ω=r'.path t ω) ∧
      ∀ T, carriedProcRecords I.reads I.pause hI.pause_positive release r.continuous T ω=
        carriedProcRecords I.reads I.pause hI.pause_positive release r'.continuous T ω := by
  generalize hU : U i=own at *
  generalize hW : W i=other at *
  cases same
  filter_upwards [r.unique r' hu hlocal hnull] with ω hp
  refine ⟨hp,fun T ↦ ?_⟩
  have hz : processPath r.continuous T ω=processPath r'.continuous T ω := by
    apply ContinuousMap.ext
    intro t
    exact hp _
  unfold carriedProcRecords
  rw [hz]

end
end MindFormal.A630EncounterLaws
