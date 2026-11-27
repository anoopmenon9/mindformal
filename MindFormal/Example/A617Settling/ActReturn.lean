import MindFormal.Example.A617Settling.Native
import MindFormal.Example.A617Settling.ActInput
import MindFormal.Run.A617Settling.ActPrefix
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Every actual native V act changes the sender's subsequent received
input, allowing arbitrary coincident acts of the other members. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory RetainedClock
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

omit [Fintype A] [Nonempty A] in
theorem successive_prefix_bits (bits : A → Bool)
    (h k : A → FiniteActionHistory (Fin 1)) (a : A) (m : ℕ)
    (hh : nextIndex (h a) = m) (hk : nextIndex (k a) = m + 1) :
    A595Continuing.advanceBits bits h a ≠ A595Continuing.advanceBits bits k a := by
  simp only [A595Continuing.advanceBits, hh, hk, UnconfinedLearning.parity_add]
  cases bits a <;> cases decide (m % 2 = 1) <;> decide

theorem native_act_changes_input (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A → Physical) (bits : A → Bool) :
    let E := A595Continuing.groupFamily .settling ε hε G complete s bits
    ∀ᵐ ω ∂G.μ, ∀ (H : ℝ≥0) (a : A) (m : ℕ) (r t : ℝ≥0) (i : Fin 1),
      let D := (E.data.globalData ω).toFinite H
      ((D.observe D.path (a, false)).search m).event = some ((r : ℝ), i) →
      r < t → t ≤ r + 2 → t ≤ H →
      (1 / 2 : ℝ) ≤ |(E.data.globalData ω).input t a 0 -
        (E.data.globalData ω).input r a 0| := by
  let E := A595Continuing.groupFamily .settling ε hε G complete s bits
  filter_upwards [physicalGroup_good_ae E.data] with ω hgood
  intro H a m r t i
  dsimp only
  intro he hrt htr htH
  let D := (E.data.globalData ω).toFinite H
  let P := fun u : ℝ≥0 ↦ fun b ↦ actionPast u (D.history (b, false)).val
  have hhist : (D.history (a, false)).val =
      nativeActionHistory (D.observe D.path (a, false)) :=
    (physical_group_solution D a).2 false
  have hc0 : nextIndex (P r a) = m := by
    change nextIndex (actionPast r (D.history (a, false)).val) = m
    rw [hhist]
    exact native_past_count_at_hit _ he
  have hc1 : nextIndex (P t a) = m + 1 := by
    change nextIndex (actionPast t (D.history (a, false)).val) = m + 1
    rw [hhist]
    apply RetellingSeparation.native_past_count_of_hit _ he
    · exact_mod_cast hrt
    · change (t : ℝ) ≤ r + 2
      exact_mod_cast htr
  have hresponse := own_bit_input_separation (A595Continuing.advanceBits bits (P t))
    (A595Continuing.advanceBits bits (P r)) a
    (successive_prefix_bits bits (P r) (P t) a m hc0 hc1).symm
  have hinput (u : ℝ≥0) (hu : u ≤ H) :
      (E.data.globalData ω).input u a 0 =
        A595Continuing.received (A595Continuing.advanceBits bits (P u)) a := by
    rw [physicalGroupGlobal_input_eq _ H u hu]
    change (if E.data.Good ω then
      (fun _ : Fin 1 ↦ A595Continuing.received
        (A595Continuing.advanceBits bits (P u)) a) else 0) 0 = _
    rw [ite_eq_left hgood]
  rw [hinput t htH, hinput r (hrt.le.trans htH)]
  exact hresponse

end
end MindFormal.A617Settling
