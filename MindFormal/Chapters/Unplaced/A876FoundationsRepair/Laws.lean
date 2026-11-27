import MindFormal.Run.A876FoundationsRepair.SourceErasure
import MindTag
set_option linter.style.header false
set_option linter.unusedFintypeInType false

namespace MindFormal.A876FoundationsRepair
noncomputable section
open MeasureTheory ProbabilityTheory Set ItoFiltration GroupsWorld GroupsWorld.PrimitiveGroup
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ₀ ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {B₀ B : J → ℝ≥0 → Ω → ℝ}
  {hB₀ : BrownianFiltration μ ℱ₀ B₀} {hB : BrownianFiltration μ ℱ B}
  {G : PrimitiveGroup μ ℱ A N n V Λ J}

/-- 04.10.4: S4 on the actual native blocks first matches the episode-end
physical state. Both post-episode runs retain that state, both releases,
live pulses, fixed ties, original innovations, causal world and conditional
exogenous data. Native event induction derives the complete later record,
then every measurable later read has the same law and error exactly 1/2.
The independent S5 bound is attained; certainty requires singular record
laws, and a source-only available event identifies that source on the event.
There is no earlier source-episode instrument or native-decoder assertion. -/
@[clause "04.10" 4]
theorem result_04_10_4_L877 {C Y : Type*} [MeasurableSpace C] [MeasurableSpace Y]
    {E E' : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB₀}
    {H : ℝ≥0} {τ : Ω → WithTop ℝ≥0}
    {D : ProtocolDomain (Ω := Ω) (N := N) (n := n) (V := V) (Λ := Λ)}
    (c : NativeSourceComparison E E' H τ D)
    (hdriver : ∀ j t ω, B j t ω =
      B₀ j (stopTime (τ ω) H + t) ω - B₀ j (stopTime (τ ω) H) ω)
    (henter : ∀ᵐ ω ∂μ, ∀ a, G.start a ω = E.observed.path a (stopTime (τ ω) H) ω)
    (r r' : NativeContinuation G hB)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (context : Ω → C) (hc : Measurable context)
    (R : NativeLaterRecord A N n V Λ × C → Y) (hR : Measurable R)
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ((∀ᵐ ω ∂μ, ∀ a, G.start a ω = E'.observed.path a (stopTime (τ ω) H) ω) ∧
      (nativeLaterRecord r =ᵐ[μ] nativeLaterRecord r') ∧
      (μ.map (fun ω ↦ R (nativeLaterRecord r ω, context ω)) =
          μ.map (fun ω ↦ R (nativeLaterRecord r' ω, context ω)) ∧
        ∀ K : Set Y, MeasurableSet K →
          Page.binaryRisk (μ.map (fun ω ↦ R (nativeLaterRecord r ω, context ω)))
            (μ.map (fun ω ↦ R (nativeLaterRecord r' ω, context ω))) K = 1/2)) ∧
    ((Page.binaryRisk P Q (Page.densityDecision P Q) = (1 - Page.totalVariation P Q)/2 ∧
      ∀ K : Set Y, MeasurableSet K →
        (1 - Page.totalVariation P Q)/2 ≤ Page.binaryRisk P Q K) ∧
      ((∃ K : Set Y, MeasurableSet K ∧ Page.binaryRisk P Q K = 0) ↔ P ⟂ₘ Q) ∧
      ∀ K : Set Y, MeasurableSet K → P K ≠ 0 → Q K = 0 →
        (P + Q) K ≠ 0 ∧ (P + Q).restrict K = P.restrict K) :=
  ⟨source_then_native_erasure c hdriver henter r r' hnull context hc R hR,
    CompanionFoundations.read_risk P Q, certain_read_iff_singular P Q,
    fun _ hK hP hQ ↦ source_only_available_event P Q hK hP hQ⟩

end
end MindFormal.A876FoundationsRepair
