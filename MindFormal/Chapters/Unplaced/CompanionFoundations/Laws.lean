import MindFormal.Run.CompanionFoundations.Erasure
import MindTag
set_option linter.style.header false
set_option linter.unusedFintypeInType false

namespace MindFormal.CompanionFoundations
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld A759CompleteRestart A699Shared
open scoped NNReal

section Erasure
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
/-- 04.10.4. Matching complete residual event and causal world data gives
the identical native continuation, so any measurable later-only read has
equal laws and equal-prior error one half. The independent S5 component
states the attained optimal bound for any specified two read laws. An old
source-episode record is outside this continuation-only read. -/
@[clause "04.10" 4]
theorem result_04_10_4 (P : WellPosed hB memb respond I)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)))
    (X X' : ObservedContinuation μ (cutFiltration hσ) A N n V Λ J)
    (z : Ω → MindsEntering A N n V Λ × Zw) (ξ : Ω → Ξ)
    (hz : Measurable[hσ.measurableSpace] z) (hξ : Measurable ξ)
    (hx : ∀ ω, (z ω).1 = entering X ω) (hx' : ∀ ω, (z ω).1 = entering X' ω)
    (hnx : CutNative hB memb hσ X (fun t h ω ↦ respond t (z ω) (ξ ω) h))
    (hnx' : CutNative hB memb hσ X' (fun t h ω ↦ respond t (z ω) (ξ ω) h))
    (R : ContRecord A N n V Λ → Y) (hR : Measurable R)
    (P₀ P₁ : Measure Y) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] :
    (μ.map (R ∘ contRecord X) = μ.map (R ∘ contRecord X') ∧
      ∀ D : Set Y, MeasurableSet D →
        Page.binaryRisk (μ.map (R ∘ contRecord X)) (μ.map (R ∘ contRecord X')) D = 1/2) ∧
    (Page.binaryRisk P₀ P₁ (Page.densityDecision P₀ P₁) =
        (1 - Page.totalVariation P₀ P₁)/2 ∧
      ∀ D : Set Y, MeasurableSet D →
        (1 - Page.totalVariation P₀ P₁)/2 ≤ Page.binaryRisk P₀ P₁ D) :=
  ⟨native_read_erasure P hσ X X' z ξ hz hξ hx hx' hnx hnx' R hR,
    read_risk P₀ P₁⟩
end Erasure
end
end MindFormal.CompanionFoundations
