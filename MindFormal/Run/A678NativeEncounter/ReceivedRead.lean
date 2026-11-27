import MindFormal.Run.A678NativeEncounter.Received
import MindFormal.Tools.A678NativeEncounter.FiberRead
import MindFormal.Tools.A678NativeEncounter.Exposure

set_option linter.style.header false

namespace MindFormal.A678NativeEncounter
noncomputable section
open Set MeasureTheory
open scoped Topology

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {H : ℝ} {N n : ℕ} {V Λ : Type*} [Fintype V] [Fintype Λ]

/-- The domain may combine arbitrary private preparations and controlled
experiments. Its key is exclusively the observer's own received frame.
Uniqueness, rather than an assumed read factor, supplies fiber constancy. -/
theorem native_received_read
    (frame : Ω → ReceivedFrame H N n V Λ)
    (path : Ω → C(HorizonTime H, PhysicalState N n V Λ))
    (history : Ω → ClockHistories N)
    (solves : ∀ ω, (frame ω).Solution (path ω) (history ω))
    (read : C(HorizonTime H, PhysicalState N n V Λ) × ClockHistories N → Y)
    (hm : Measurable (fun ω ↦ read (path ω, history ω))) :
    ∃ factor : ReceivedQuotient frame → Y, Measurable factor ∧
      ∀ ω, factor (Quotient.mk'' ω) = read (path ω, history ω) := by
  have constant : ∀ a b, frame a = frame b →
      read (path a, history a) = read (path b, history b) := by
    intro a b hab
    have hb := solves b
    rw [← hab] at hb
    obtain ⟨hx, hh⟩ := (frame a).unique _ _ _ _ (solves a) hb
    rw [hx, hh]
  exact ⟨receivedFactor frame _ constant,
    received_factor_measurable frame _ constant hm, fun _ ↦ rfl⟩

/-- Information inequalities on the same received quotient apply to every
native classifier and every controlled experiment. Randomization can be
retained in the observer's preparation before applying this statement. -/
theorem native_received_errors
    (frame : Ω → ReceivedFrame H N n V Λ)
    (path : Ω → C(HorizonTime H, PhysicalState N n V Λ))
    (history : Ω → ClockHistories N)
    (solves : ∀ ω, (frame ω).Solution (path ω) (history ω))
    (read : C(HorizonTime H, PhysicalState N n V Λ) × ClockHistories N → Y)
    (hm : Measurable (fun ω ↦ read (path ω, history ω)))
    (P Q : Measure (ReceivedQuotient frame)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (decision : Set Y) (hd : MeasurableSet decision) :
    ∃ factor : ReceivedQuotient frame → Y, Measurable factor ∧
      (∀ ω, factor (Quotient.mk'' ω) = read (path ω, history ω)) ∧
      1 - Page.totalVariation P Q ≤
        (P.map factor).real decision + (Q.map factor).real decisionᶜ := by
  obtain ⟨factor, hf, hi⟩ := native_received_read frame path history solves read hm
  refine ⟨factor, hf, hi, ?_⟩
  simpa only [Measure.real, Measure.map_apply hf hd, Measure.map_apply hf hd.compl,
    preimage_compl] using Page.binary_errors_lower P Q (hf hd)

end
end MindFormal.A678NativeEncounter
