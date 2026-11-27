import MindFormal.Example.RedundantPrice.Endpoints
import MindFormal.Example.RedundantPrice.NativeStart
import MindFormal.Example.RedundantPrice.CommonEvent

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RedundantPrice
noncomputable section
open Set MeasureTheory
open scoped NNReal

def winner (expanded : Bool) : Fin 13 := if expanded then 0 else 1

variable {Ω : Type*} [MeasurableSpace Ω]

theorem native_on_event (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10000000)
    (expanded : Bool) (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ω : Ω) (hω : (experiment ε hε expanded G hG).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ∈ Icc (0:ℝ) horizon,InCorridorBox start.val 1 1 (30*ε) (4/5)
      (((experiment ε hε expanded G hG).supportHistory ω).state t))
    (hn : ∀ t ∈ Icc (0:ℝ) horizon,∀ c,
      |((experiment ε hε expanded G hG).supportHistory ω).driver t.toNNReal c| ≤ ε) :
    let E := experiment ε hε expanded G hG
    E.supportRecord 3 false 1 ω=(horizon,Sum.inl (winner expanded)) ∧
    (if expanded then mindActivity ((E.supportHistory ω).state horizon) 2 < 23/100
      else 23/100 < mindActivity ((E.supportHistory ω).state horizon) 2) := by
  let E := experiment ε hε expanded G hG
  let R := E.supportHistory ω
  have hu := test_input ε hε expanded G hG ω hω
  have hs := actual_start ε hε expanded G hG ω
  have hc := cue_endpoint hε hsmall expanded R rfl hs hb hn hu
  have hd := contrast_endpoint hε hsmall expanded R rfl hs hb hn hu
  have hw := winner_endpoint hε hsmall expanded R rfl hs hb hn hu
  have hm := six_margins hsmall
  have hq : E.mind.reads.actionBar ≤ R.reads.scores false (R.realPath horizon)
      (winner expanded) := by
    rw [actual_output]
    change ((23/100:ℚ):ℝ) ≤ score (R.state horizon) (winner expanded)
    cases expanded <;> simp only [winner,Bool.false_eq_true,ite_false,ite_true] at *
    · norm_num at ⊢; linarith [hm.2.2.2.2.1]
    · norm_num at ⊢; linarith [hm.2.2.2.2.2]
  have hr : ∀ j, j ≠ winner expanded → E.mind.reads.outputs j=true →
      R.reads.scores false (R.realPath horizon) j <
        R.reads.scores false (R.realPath horizon) (winner expanded) := by
    intro j hj ho
    rw [actual_output,actual_output]
    change score (R.state horizon) j < score (R.state horizon) (winner expanded)
    rcases (output_iff ε j).mp ho with rfl | rfl
    · cases expanded
      · simp only [winner,Bool.false_eq_true,ite_false] at hd ⊢
        linarith [hm.2.2.1]
      · exact False.elim (hj rfl)
    · cases expanded
      · exact False.elim (hj rfl)
      · simp only [winner,ite_true] at hd ⊢
        linarith [hm.2.2.2.1]
  constructor
  · apply TaskPreparations.act_at_release E ω 3 1 horizon (winner expanded)
      (test_release ε hε expanded G hG ω 3) horizon_lt_three.le
    · apply (output_iff ε _).mpr
      cases expanded <;> simp [winner]
    · exact hq
    · exact hr
  · cases expanded <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hc ⊢
    · linarith [hm.1]
    · linarith [hm.2.1]

/-- One original-coordinate event gives both complete native continuations. -/
theorem native_family (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10000000)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω,MeasurableSet good ∧ 1-failure ε ≤ G.μ.real good ∧
      ∀ ω ∈ good,∀ expanded : Bool,
        let E := experiment ε hε expanded G hG
        E.own.data.toPhysicalNoiseData.Good ω ∧
        E.supportRecord 3 false 0 ω=(0,Sum.inl 0) ∧
        E.supportRecord 3 true 0 ω=(0,Sum.inl 11) ∧
        E.supportRecord 3 false 1 ω=(horizon,Sum.inl (winner expanded)) ∧
        (if expanded then mindActivity ((E.supportHistory ω).state horizon) 2 < 23/100
          else 23/100 < mindActivity ((E.supportHistory ω).state horizon) 2) ∧
        (∀ t ∈ Icc (0:ℝ) horizon,InCorridorBox start.val 1 1 (30*ε) (4/5)
          ((E.supportHistory ω).state t)) := by
  obtain ⟨good,hm,hp,hgood⟩ := common_event ε hε hsmall G hG
  refine ⟨good,hm,hp,fun ω hω expanded ↦ ?_⟩
  have hh := hgood ω hω expanded
  have hb := fun t ht ↦ (hh.2.1 t ht).1
  have hn := fun t ht c ↦ ((hh.2.1 t ht).2 c).le
  have he := native_on_event ε hε hsmall expanded G hG ω hh.1 hb hn
  exact ⟨hh.1,first_act ε hε expanded G hG ω 3,
    first_focus ε hε hsmall expanded G hG ω 3,he.1,he.2,hb⟩

end
end MindFormal.RedundantPrice
