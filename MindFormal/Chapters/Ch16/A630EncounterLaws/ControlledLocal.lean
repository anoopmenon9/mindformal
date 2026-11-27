import MindTag
import MindFormal.Run.A630EncounterLaws.ControlledLocal

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A P D J : Type*} [mΩ : MeasurableSpace Ω] {N : A → ℕ}
  {i : A} {n : ℕ} {V Λ : Type*} [Fintype V] [Fintype Λ] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- OM2's controlled local informational boundary. The functions, delivery
representation, calendar, strictly past observed acts, local focus stream,
start and original innovations are fixed. Only the own payoff table enters
received deliveries. If that table is unchanged, concrete native realizations
agree pathwise, and both actual IV/V clock records agree with the same
inherited releases. All original amplitude rows and full writers are retained
by nativeLoading and NativeInputRealization. This is an update-rule statement;
it asserts no equality of endogenous transcript laws or hidden-state posteriors.
The fixed local focus stream belongs to the controlled local state; the result
does not posit a universal coupled-world solver or a native equilibrium. -/
@[clause "19.15" 19]
theorem result_19_15_19_L631 [ℱ.IsRightContinuous]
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
  exact controlled_native_unique I hI hB H s₀ q U W same represent zero commit transcript
    receive r r' hu hlocal hnull release

end
end MindFormal.A630EncounterLaws
