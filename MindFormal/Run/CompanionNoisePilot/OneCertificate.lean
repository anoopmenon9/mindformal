import MindFormal.Run.CompanionNoisePilot.OneLower
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- The complete native finite certificate in 04.14: one focus and one
act versus quiet, its actual half-open pulse, equal activity/D4 paths,
and the exact complete-II mark with quantitative strictly positive floor. -/
structure OnePairCertificate (G Q : PhysicalGlobalData 1 2 Unit Unit) (a m : ℝ) : Prop where
  first : ∀ c : Bool, ((G.native 2 c).search 0).event = some (0, 0)
  later : ∀ c : Bool, ∀ k : ℕ, ((G.native 2 c).search (k + 1)).event = none
  quiet : ∀ c : Bool, ∀ k : ℕ, ((Q.native 2 c).search k).event = none
  pulse : ∀ t ∈ Icc (0 : ℝ) 2,
    G.pulse t 0 = (if t < 1 then 1 else 0) ∧ Q.pulse t 0 = 0
  same_activity_trace : ∀ t ∈ Icc (0 : ℝ) 2,
    mindActivity (G.state t) 0 = mindActivity (Q.state t) 0 ∧
      mindTrace (G.state t) 0 () = mindTrace (Q.state t) 0 ()
  mark_identity : mindRelation (G.state 2) 0 0 - mindRelation (Q.state 2) 0 0 =
    m * a / 2 * ∫ s in (0 : ℝ)..1,
      mindTrace (G.state s) 0 () * doseKernel (oneWriteLoss G m) 2 s
  mark_lower : oneMarkFloor a m ≤ mindRelation (G.state 2) 0 0 - mindRelation (Q.state 2) 0 0
  mark_positive : 0 < mindRelation (G.state 2) 0 0 - mindRelation (Q.state 2) 0 0

/-- First native consumer of the complete mark analysis. Every event,
target, scalar stability condition and paired equality is derived from
the printed primitive parameters and the raw original-innovation tube. -/
theorem one_content_mark_path {G Q : PhysicalGlobalData 1 2 Unit Unit} {a m γ : ℝ}
    (P : OneSetup G a m γ) (R : OneSetup Q a m γ) (hG : OneTube G) (hQ : OneTube Q)
    (hsharedX : ∀ t ∈ Icc (0 : ℝ) 2,
      G.driver t.toNNReal (.inr (.inl 0)) = Q.driver t.toNNReal (.inr (.inl 0)))
    (hsharedW : ∀ t ∈ Icc (0 : ℝ) 2,
      G.driver t.toNNReal (.inl (0, 0)) = Q.driver t.toNNReal (.inl (0, 0)))
    (hp : mindValue (G.state 0) 0 0 () = 0)
    (hn : mindValue (G.state 0) 0 1 () = 0)
    (hqp : mindValue (Q.state 0) 0 0 () = -1 / 5)
    (hqn : mindValue (Q.state 0) 0 1 () = 0) : OnePairCertificate G Q a m := by
  have he := one_native_mark_identity P R hG hQ hsharedX hsharedW hp hn hqp hqn
  have hf := P.focused_records hG hp hn
  have hq := R.quiet_records hQ hqp hqn
  have hl := P.mark_dose_lower hG
  rw [← he] at hl
  exact ⟨hf.1, hf.2.1, hq.1, (fun t ht ↦ ⟨hf.2.2 t ht, hq.2 t ht⟩),
    one_native_pair_equal P R hG hQ hsharedX, he, hl,
    (oneMarkFloor_pos P.a_pos P.m_pos).trans_le hl⟩

end
end MindFormal.CompanionNoisePilot
