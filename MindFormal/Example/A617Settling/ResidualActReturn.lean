import MindFormal.Example.A617Settling.ResidualFields
import MindFormal.Example.A617Settling.ActReturn
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Every residual native act changes its sender's actual strict-past input.
Arbitrary coincident acts of the other members are retained. -/
namespace MindFormal.A617Settling.Residual
noncomputable section
open Set MeasureTheory ProbabilityTheory RetainedClock
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

theorem native_act_changes_input (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (w : A595Continuing.GroupSource A)
    (H : ℝ≥0) (a : A) (m : ℕ) (r t : ℝ≥0) (i : Fin 1)
    (he : ((((residualSegment ε hε G complete H s w).observe
      (residualSegment ε hε G complete H s w).path (a, false)).search m).event =
        some ((r : ℝ), i))) (hrt : r < t) (htr : t ≤ r + 2) (htH : t < H) :
    (1 / 2 : ℝ) ≤ |residualInput ε hε G complete s w a t 0 -
      residualInput ε hε G complete s w a r 0| := by
  let D := residualSegment ε hε G complete H s w
  let P := fun u : ℝ≥0 ↦ fun b ↦ actionPast u (D.history (b, false)).val
  have hhist : (D.history (a, false)).val =
      nativeActionHistory (D.observe D.path (a, false)) :=
    (residual_group_full_solution D).2 (a,false)
  have hc0 : nextIndex (P r a) = m := by
    change nextIndex (actionPast r (D.history (a,false)).val) = m
    rw [hhist]
    exact native_past_count_at_hit _ he
  have hc1 : nextIndex (P t a) = m + 1 := by
    change nextIndex (actionPast t (D.history (a,false)).val) = m + 1
    rw [hhist]
    apply RetellingSeparation.native_past_count_of_hit _ he
    · exact_mod_cast hrt
    · change (t : ℝ) ≤ r + 2
      exact_mod_cast htr
  have hresponse := own_bit_input_separation (A595Continuing.advanceBits s.2 (P t))
    (A595Continuing.advanceBits s.2 (P r)) a
    (successive_prefix_bits s.2 (P r) (P t) a m hc0 hc1).symm
  have hi (u : ℝ≥0) (hu : u < H) :
      residualInput ε hε G complete s w a u 0 =
        A595Continuing.received (A595Continuing.advanceBits s.2 (P u)) a := by
    rw [(residual_fields_before ε hε G complete s w a H).1
      (show (u : ℝ) ∈ Ico 0 (H : ℝ) from ⟨u.coe_nonneg, hu⟩)]
    rw [ResidualGroupData.input, physical_group_input]
    simp only [max_eq_left u.coe_nonneg]
    rfl
  rw [hi t htH, hi r (hrt.trans htH)]
  exact hresponse

end
end MindFormal.A617Settling.Residual
