import MindFormal.Example.A641Practice.PreparationExperiment

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Preparation
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem favored_inj (a b : Bool) : favored a=favored b ↔ a=b := by
  cases a <;> cases b <;> norm_num [favored]

theorem primary_core (cost : ℝ) (label : Fin 6 ⊕ Unit) (i : Fin 6) (hi : i.val < 4) :
    primary cost label i=0 := by
  cases label <;> fin_cases i <;> simp_all [primary]
  all_goals split_ifs <;> rfl

theorem returned_core (cost : ℝ) (probe changed : Bool) (p : ℝ × FiniteActionHistory (Fin 6))
    (i : Fin 6) (hi : i.val < 4) :
    returned cost probe changed p i=diagnostic probe changed p.1 p.2 i := by
  change primary cost (pulseLabel p.1 p.2) i+_= _
  rw [primary_core cost _ i hi,zero_add]

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) (ε noise : ℝ) (he : 0 < ε) (hn : 0 < noise)
  (cost : ℝ) (hc : cost∈Icc (0:ℝ) 1) (prep probe changed : Bool)

theorem first_label {t : ℝ} (ht : 0 < t) (z : Ω) :
    let G := (experiment B hB ε noise he hn cost hc prep probe changed).supportHistory z
    ((actionPast t (nativeActionHistory (G.native horizon false))).val 0).2=Sum.inl (favored prep) := by
  dsimp only
  let G := (experiment B hB ε noise he hn cost hc prep probe changed).supportHistory z
  have hinit := initial_events G prep (actual_initial B hB ε noise he hn cost hc prep probe changed z)
    (ε:=ε) (noise:=noise) rfl horizon false
  dsimp only [G] at hinit
  simp only [actionPast,nativeActionHistory,hinit,ht,ite_true]

/-- The distinction is returned exactly on the arm arranged by the
native preparatory act. No future act or winner is supplied as a premise. -/
theorem actual_inputs {z : Ω}
    (hz : (experiment B hB ε noise he hn cost hc prep probe changed).own.data.toPhysicalNoiseData.Good z)
    {t : ℝ} (ht : t∈Icc (0:ℝ) (3/2)) :
    let G := (experiment B hB ε noise he hn cost hc prep probe changed).supportHistory z
    G.input t 0=0 ∧ G.input t 1=0 ∧
      G.input t 2=(if changed ∧ 1 ≤ t then 10 else 0) ∧
      G.input t 3=(if changed ∧ 1 ≤ t ∧ prep=probe then 10 else 0) := by
  dsimp only
  let G := (experiment B hB ε noise he hn cost hc prep probe changed).supportHistory z
  have hinput := actual_input B hB ε noise he hn cost hc prep probe changed hz ht
  change G.input t=_ at hinput
  rw [hinput]
  rw [returned_core _ _ _ _ 0 (by decide),returned_core _ _ _ _ 1 (by decide),
    returned_core _ _ _ _ 2 (by decide),returned_core _ _ _ _ 3 (by decide)]
  by_cases hlate : 1 ≤ t
  · have hfirst := first_label B hB ε noise he hn cost hc prep probe changed (by linarith : 0 < t) z
    cases changed <;> simp [diagnostic,hlate,ht.2,hfirst,favored_inj]
  · simp [diagnostic,hlate]

end
end MindFormal.A641Practice.Preparation
