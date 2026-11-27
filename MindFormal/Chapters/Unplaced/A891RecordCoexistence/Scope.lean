import MindFormal.Example.A891RecordCoexistence.NativeCase
import MindFormal.Tools.A891RecordCoexistence.Conclusions

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A891RecordCoexistence
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A630NativeMargins CompanionSharedEvidence
open scoped NNReal
universe v

variable {Ω A J X I R S : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  [MeasurableSpace X] [Finite X] [Countable R] [Countable S]

/-- Entire 19.14.1 scope: arbitrary finite actual instruments and arbitrary
connected supported alphabets, the printed complete binary error margins,
and a separately constructed admitted native all-moving case. The bounded
world and exact received law occur only inside the existential-case part.
No actual-report factorization or supplied successful record is a premise. -/
def Clause
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (D : FiniteInstrument (X := X) (I := I) E.observed) (K : Type v) : Prop :=
  ((positiveInstrument D).retained = {x | (μ.map D.read) {x} ≠ 0} ∧
    (positiveInstrument D).read = D.read ∧
    Measurable (positiveInstrument D).read ∧
    (positiveInstrument D).commonInformation =
      ⨅ i, information ((positiveInstrument D).partitions i) ∧
    (∀ F : Set (positiveInstrument D).Record, ∀ x,
      x ∈ commonKnowledge (positiveInstrument D).partitions F ↔
        component (positiveInstrument D).partitions x ⊆ F)) ∧
  (∀ (x : Ω → R) (y : Ω → S), ConnectedSupport μ x y → CommonConstants K μ x y) ∧
  (∀ (Q : FiniteInstrument (X := ReportWorld) (I := Bool) E.observed)
      (C : BinaryReception) (ε : ℝ), 0 ≤ ε →
    Page.totalVariation (μ.map Q.read) C.reportLaw ≤ ε →
    ConnectedSupport μ (fun ω ↦ (Q.read ω).2.1) (fun ω ↦ (Q.read ω).2.2) →
    ReportConclusion K μ Q.read C ε) ∧
  (∀ [ℱ.IsRightContinuous] {B' : Native.Coord → ℝ≥0 → Ω → ℝ}
      (hB' : BrownianFiltration μ ℱ B')
      (received : Ω → BinaryReception.World) (hr : Measurable[ℱ 0] received)
      (_hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
      (C : BinaryReception), μ.map received = C.law → 0 < C.disagreement →
    ∃ r : PrimitiveGroup.NativeContinuation (Native.program μ ℱ received hr) hB',
      ∃ L : r.Regulator, Native.NativeWitness.{v,_} r L C)

/-- Untagged whole-scope consumer, compiled after graph, complete native
instrument, quantitative, original-source box and literal report exports. -/
theorem full_scope
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (D : FiniteInstrument (X := X) (I := I) E.observed) (K : Type v) :
    Clause (R := R) (S := S) E D K := by
  refine ⟨actual_finite_instrument E D, ?_, ?_, ?_⟩
  · intro x y connected f g U hl hr
    exact connected_common_constant μ x y connected f g U hl hr
  · intro Q C ε hε bound connected
    have hh := actual_reports E Q C ε hε bound connected
    exact ⟨hh.1, fun f g U hl hr ↦ hh.2.1 K f g U hl hr, hh.2.2⟩
  · intro _ B' hB' received hr hnull C law hd
    exact Native.native_case received hr hB' hnull C law hd

end
end MindFormal.A891RecordCoexistence
