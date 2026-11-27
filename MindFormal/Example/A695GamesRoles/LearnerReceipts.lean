import MindFormal.Example.A695GamesRoles.LearnerPrimitives
import MindFormal.Example.A695GamesRoles.FeedbackWorld

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set MeasureTheory GroupsWorld
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev RawHist := Fin 2 → FiniteActionHistory (Fin 7)

def label (i : Fin 7 ⊕ Unit) : Fin 4 ⊕ Unit :=
  match i with
  | .inl i => if i=0 then .inl 0 else if i=1 then .inl 1 else .inr ()
  | .inr _ => .inr ()

def table (focal partner : Fin 7 ⊕ Unit) (c : Fin 3) : ℝ :=
  Feedback.payoff (label focal) (label partner) c

theorem table_bounds (focal partner : Fin 7 ⊕ Unit) (c : Fin 3) :
    table focal partner c ∈ Icc (0:ℝ) 4 := Feedback.payoff_bounds _ _ _

theorem slot_measurable (a : Fin 2) (k : ℕ) :
    Measurable (fun h : RawHist ↦ (h a).val k) :=
  (measurable_pi_apply k).comp (measurable_subtype_coe.comp (measurable_pi_apply a))

def freePay (h : RawHist) (j : ℕ) (c : Fin 3) : ℝ :=
  table ((h 0).val j).2 ((h 1).val (3*j)).2 c

/-- The actual two own-action commitments supply two positive primary
receipts. The calendar delivers their equally weighted aggregate. Missing
or different commitments are read literally; no successful own act is
supplied to the world. -/
def pairPay (h : RawHist) (j : ℕ) (c : Fin 3) : ℝ :=
  (table ((h 0).val j).2 ((h 1).val (3*j+1)).2 c+
    table ((h 0).val j).2 ((h 1).val (3*j+2)).2 c)/2

theorem freePay_bounds (h : RawHist) (j : ℕ) (c : Fin 3) :
    freePay h j c ∈ Icc (0:ℝ) 4 := table_bounds _ _ _

theorem pairPay_bounds (h : RawHist) (j : ℕ) (c : Fin 3) :
    pairPay h j c ∈ Icc (0:ℝ) 4 := by
  have hY := table_bounds ((h 0).val j).2 ((h 1).val (3*j+1)).2 c
  have hR := table_bounds ((h 0).val j).2 ((h 1).val (3*j+2)).2 c
  constructor <;> dsimp [pairPay] <;> linarith [hY.1,hY.2,hR.1,hR.2]

theorem freePay_measurable (j : ℕ) (c : Fin 3) :
    Measurable (fun h ↦ freePay h j c) :=
  (measurable_of_countable (fun p : (Fin 7 ⊕ Unit)×(Fin 7 ⊕ Unit) ↦
    table p.1 p.2 c)).comp ((slot_measurable 0 j).snd.prodMk (slot_measurable 1 (3*j)).snd)

theorem pairPay_measurable (j : ℕ) (c : Fin 3) :
    Measurable (fun h ↦ pairPay h j c) := by
  have hM := measurable_of_countable (fun p : (Fin 7 ⊕ Unit)×(Fin 7 ⊕ Unit) ↦ table p.1 p.2 c)
  exact ((hM.comp ((slot_measurable 0 j).snd.prodMk (slot_measurable 1 (3*j+1)).snd)).add
    (hM.comp ((slot_measurable 0 j).snd.prodMk (slot_measurable 1 (3*j+2)).snd))).div_const 2

theorem paired_table (focal : Bool) :
    let f : Fin 7 ⊕ Unit := .inl (if focal then 0 else 1)
    (table f (.inl 0) 2+table f (.inl 1) 2)/2 = (if focal then (1:ℝ) else 1/2) ∧
      (table f (.inl 0) 0-table f (.inl 0) 1+
        (table f (.inl 1) 0-table f (.inl 1) 1))/2 = 1 := by
  cases focal <;> norm_num [table,label,Feedback.payoff]

end
end MindFormal.A695GamesRoles.Learner
