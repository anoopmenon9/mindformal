import MindTag
import MindFormal.Run.A641Awareness.MeanRows

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)

/-- An ordered received word is part of the complete causal input of E.
P: that experiment, including the actual channel, native actions and
returns. C: the receiver writes only its fixed D1 coordinate family.
Every existing relation and trace obeys its complete integrated equation;
in particular no awareness guard deletes a below-bar relation write.
The actual input, full prediction, values and focus determine the writer:
there is no extra argument carrying a sender's intended interpretation.
Physical pushes and original innovations are retained in the accounting. -/
@[clause "21.11" 1]
theorem result_21_11_1_L645 :
    (∀ a ω (t : ℝ) (i j : Fin (N a)),
      writer E a ω t.toNNReal (.inl (i,j))=
        meanForce E a ω i t*meanPresence E a ω j t-
          loss E a ω i t*meanWeight E a ω i j t) ∧
    (∀ᵐ ω ∂μ,∀ H : ℝ≥0,∃ k : ℕ,H ≤ (E.equations.window k).time ω ∧
      ∀ a (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)),
        IntervalIntegrable (fun t : ℝ ↦ writer E a ω t.toNNReal c) volume 0 H ∧
        ∀ t : ℝ≥0,t ≤ H → E.observed.path a t ω c=
          E.observed.path a 0 ω c+
          (∫ s in (0:ℝ)..(t:ℝ),writer E a ω s.toNNReal c)+
          innovation E k a c ω t+E.observed.push a t ω c) := by
  refine ⟨fun a ω t i j ↦ mean_writer E a ω i j t,?_⟩
  filter_upwards [coordinate_dynamics E,E.equations.coverage] with ω he hc H
  obtain ⟨k,hk⟩ := hc H
  refine ⟨k,hk,?_⟩
  intro a c
  simpa only [add_right_comm] using he k a H hk c

end
end MindFormal.A641Awareness
