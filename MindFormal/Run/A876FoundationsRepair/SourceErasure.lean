import MindFormal.Run.A876FoundationsRepair.NativeModeIntervals
import MindFormal.Run.A876FoundationsRepair.ReadErasure
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

namespace MindFormal.A876FoundationsRepair
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter ItoFiltration GroupsWorld GroupsWorld.PrimitiveGroup
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ₀ ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {B₀ B : J → ℝ≥0 → Ω → ℝ}
  {hB₀ : BrownianFiltration μ ℱ₀ B₀} {hB : BrownianFiltration μ ℱ B}
  {G : PrimitiveGroup μ ℱ A N n V Λ J}

theorem source_episode_end_match
    {E E' : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB₀}
    {H : ℝ≥0} {τ : Ω → WithTop ℝ≥0}
    {D : ProtocolDomain (Ω := Ω) (N := N) (n := n) (V := V) (Λ := Λ)}
    (c : NativeSourceComparison E E' H τ D) :
    ∀ᵐ ω ∂μ, ∀ a,
      E.observed.path a (stopTime (τ ω) H) ω = E'.observed.path a (stopTime (τ ω) H) ω := by
  filter_upwards [native_source_matched_modes c] with ω hp a
  apply hp a _ (stopTime_le _ _)
  rw [coe_stopTime]
  exact min_le_right _ _

/-- Native S4 transport determines the second episode endpoint. Complete
post-episode data then use the shared primitive group, with both releases,
all live pulses, fixed ties and world/exogenous coupling. The driver identity
keeps the post-episode innovations on the original joint Brownian ground. -/
theorem source_then_native_erasure {C Y : Type*} [MeasurableSpace C] [MeasurableSpace Y]
    {E E' : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB₀}
    {H : ℝ≥0} {τ : Ω → WithTop ℝ≥0}
    {D : ProtocolDomain (Ω := Ω) (N := N) (n := n) (V := V) (Λ := Λ)}
    (c : NativeSourceComparison E E' H τ D)
    (_hdriver : ∀ j t ω, B j t ω =
      B₀ j (stopTime (τ ω) H + t) ω - B₀ j (stopTime (τ ω) H) ω)
    (henter : ∀ᵐ ω ∂μ, ∀ a, G.start a ω = E.observed.path a (stopTime (τ ω) H) ω)
    (r r' : NativeContinuation G hB)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (context : Ω → C) (hc : Measurable context)
    (R : NativeLaterRecord A N n V Λ × C → Y) (hR : Measurable R) :
    (∀ᵐ ω ∂μ, ∀ a, G.start a ω = E'.observed.path a (stopTime (τ ω) H) ω) ∧
    (nativeLaterRecord r =ᵐ[μ] nativeLaterRecord r') ∧
    (μ.map (fun ω ↦ R (nativeLaterRecord r ω, context ω)) =
        μ.map (fun ω ↦ R (nativeLaterRecord r' ω, context ω)) ∧
      ∀ K : Set Y, MeasurableSet K →
        Page.binaryRisk (μ.map (fun ω ↦ R (nativeLaterRecord r ω, context ω)))
          (μ.map (fun ω ↦ R (nativeLaterRecord r' ω, context ω))) K = 1/2) := by
  refine ⟨?_, native_later_record_equality r r' hnull,
    native_read_erasure r r' hnull context hc R hR⟩
  filter_upwards [henter, source_episode_end_match c] with ω he hp a
  exact (he a).trans (hp a)

end
end MindFormal.A876FoundationsRepair
