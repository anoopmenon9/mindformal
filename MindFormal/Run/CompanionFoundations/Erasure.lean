import MindFormal.Run.CompanionFoundations.Continuation
import MindFormal.Tools.CompanionFoundations.ReadLaws
set_option linter.style.header false
set_option linter.unusedFintypeInType false

namespace MindFormal.CompanionFoundations
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld A759CompleteRestart A699Shared
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {Zw Ξ Rec Y : Type*} [MeasurableSpace Zw] [MeasurableSpace Ξ] [MeasurableSpace Rec]
  [MeasurableSpace Y]
  {memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
  {respond : ℝ≥0 → MindsEntering A N n V Λ × Zw → Ξ →
    ((a : A) → FiniteActionHistory (Fin (N a))) → GroupInput A N}
  {I : Instrument A N n V Λ Zw Ξ Rec}

omit [Fintype J] in
/-- Complete matching includes residual pulses, releases, causal world and
its conditional exogenous data. The common native continuation therefore
gives equal laws for every measurable later read and exactly half error. -/
theorem native_read_erasure (P : WellPosed hB memb respond I)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)))
    (X X' : ObservedContinuation μ (cutFiltration hσ) A N n V Λ J)
    (z : Ω → MindsEntering A N n V Λ × Zw) (ξ : Ω → Ξ)
    (hz : Measurable[hσ.measurableSpace] z) (hξ : Measurable ξ)
    (hx : ∀ ω, (z ω).1 = entering X ω) (hx' : ∀ ω, (z ω).1 = entering X' ω)
    (hnx : CutNative hB memb hσ X (fun t h ω ↦ respond t (z ω) (ξ ω) h))
    (hnx' : CutNative hB memb hσ X' (fun t h ω ↦ respond t (z ω) (ξ ω) h))
    (R : ContRecord A N n V Λ → Y) (hR : Measurable R) :
    μ.map (R ∘ contRecord X) = μ.map (R ∘ contRecord X') ∧
      ∀ D : Set Y, MeasurableSet D →
        Page.binaryRisk (μ.map (R ∘ contRecord X)) (μ.map (R ∘ contRecord X')) D = 1/2 := by
  have he := native_coupled P hσ X X' z ξ hz hξ hx hx' hnx hnx'
  have hl : μ.map (R ∘ contRecord X) = μ.map (R ∘ contRecord X') := by
    apply Measure.map_congr
    filter_upwards [he] with ω hω
    exact congrArg R hω.1
  let : IsProbabilityMeasure (μ.map (R ∘ contRecord X)) :=
    (Measure.isProbabilityMeasure_map_iff
      ((hR.comp (contRecord_measurable X)).aemeasurable)).mpr inferInstance
  exact ⟨hl,fun _ hD ↦ equal_law_half _ _ hl hD⟩
end
end MindFormal.CompanionFoundations
