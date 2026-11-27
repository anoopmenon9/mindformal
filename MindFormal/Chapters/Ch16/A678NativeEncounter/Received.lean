import MindTag
import MindFormal.Run.A678NativeEncounter.ReceivedRead
import MindFormal.Example.A678NativeEncounter.Indistinguishable

set_option linter.style.header false

namespace MindFormal.A678NativeEncounter
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal Topology

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
  {Ωw : Type*} [mw : MeasurableSpace Ωw]
  {μw : Measure Ωw} [IsProbabilityMeasure μw] {ℱw : Filtration ℝ≥0 mw}
  [ℱw.IsRightContinuous] {Bw : ReceivedWitness.Coord → ℝ≥0 → Ωw → ℝ}
  {hw : BrownianFiltration μw ℱw Bw}

/-- 19.33.1, SQ17; L679. P: every supplied native finite population,
observer, finite record horizon and controlled experiment; the observer's
own preparation, received input and original integrated innovations, with
no unreceived partner setting/state or ancillary input-code bits. H: the
printed native well-posedness and ordinary floor; every read is measurable.
Supplied steps: none. C: the actual native paths/records solve the received
response, uniqueness derives their read factor, and every binary decision
pays the two-error TV bound. The full received record has the final quotient
sigma algebra on the common experimental domain; events identify equal
received data, with no hidden coordinate appended. Random seeds belong to
the observer's preparation. The coupling branch bound gives accuracy at
most (1+p)/2. Finally, Examples constructs admitted complete continuations
from primitive preparations and an actual-act return world for every finite
number of further partners. Reached short-horizon records agree while the
private native threshold differs; the unexposed history produces different
native entry events. Two value rates, signed reward/cost read, surprise gain,
activity floor, relation/trace writers, focus and acts all remain operative.
Constant loading is confined to these explicitly asserted witnesses. -/
@[clause "19.33" 1]
theorem result_19_33_1_L679
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (floor : A674GeneralNoise.FloorOnly E) (a : A) (H : ℝ≥0)
    (frame : Θ → ReceivedFrame H (N a) (n a) (V a) (Λ a))
    (path : Θ → C(HorizonTime H, PhysicalState (N a) (n a) (V a) (Λ a)))
    (history : Θ → ClockHistories (N a))
    (solves : ∀ θ, (frame θ).Solution (path θ) (history θ))
    (read : C(HorizonTime H, PhysicalState (N a) (n a) (V a) (Λ a)) ×
      ClockHistories (N a) → Y)
    (hm : Measurable (fun θ ↦ read (path θ, history θ)))
    (P Q : Measure (ReceivedQuotient frame)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (decision : Set Y) (hd : MeasurableSet decision)
    (ρ : Measure Θ) [IsProbabilityMeasure ρ]
    (f g : Θ → Y) (hf : Measurable f) (hg : Measurable g)
    (bad : Set Θ) (same : ∀ θ ∉ bad, f θ = g θ) (p : ℝ) (hp : ρ.real bad ≤ p)
    (hnull : ∀ s : Set Ωw, μw s = 0 → MeasurableSet[ℱw 0] s) :
    NativeReceivedRecord E a H ∧
      (∃ factor : ReceivedQuotient frame → Y, Measurable factor ∧
        (∀ θ, factor (Quotient.mk'' θ) = read (path θ, history θ)) ∧
        1 - Page.totalVariation P Q ≤
          (P.map factor).real decision + (Q.map factor).real decisionᶜ) ∧
      (1 - Page.binaryRisk (ρ.map f) (ρ.map g) decision ≤ (1 + p) / 2) ∧
      ReceivedWitness.Examples (hB := hw) :=
  ⟨native_received_frame E floor a H,
    native_received_errors frame path history solves read hm P Q decision hd,
    exposure_accuracy ρ f g hf hg bad same p hp decision hd, ReceivedWitness.examples hnull⟩

end
end MindFormal.A678NativeEncounter
