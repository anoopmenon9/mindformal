import MindFormal.Example.SharedNoiseOptimizer.Construction
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Native initial-score and focus/action ordering facts for OC18.
The existence of a finite first act is not assumed or proved here. -/

namespace MindFormal.SharedNoiseOptimizer
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

/-- 03.19 OC18: every native focus qualification implies strict action
qualification of that same output in the same physical state. This uses the
bounded tanh perturbation and iota>ω+c₀, without any state symmetry premise. -/
theorem focus_implies_action (P : Parameters) (s : PhysicalState 2 1 Unit Unit)
    (i : Fin 2) (hf : 0 ≤ (mind P).reads.guards true s i) :
    0 < (mind P).reads.guards false s i := by
  change 0 ≤ min (mindActivity s.val i - 0) (mindActivity s.val i - P.iota) at hf
  have hx : P.iota ≤ mindActivity s.val i := by
    have h := hf.trans (min_le_right _ _)
    linarith
  change 0 < score P.c₀ (physicalReadState i s) - P.ω
  have h := score_lower P.c₀_pos (physicalReadState i s)
  change mindActivity s.val i - P.c₀ < score P.c₀ (physicalReadState i s) at h
  linarith [P.iota_gt]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- 03.19 OC18: every initial output guard of the constructed physical
run is strictly negative. Its zero activity is derived from the actual start,
while its two values retain their prescribed nonzero preparation gap. -/
theorem global_initial_guard (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) (i : Fin 2) :
    (global P G hG ω).reads.guards false ((global P G hG ω).realPath 0) i < 0 := by
  let z := physicalReadState i ((global P G hG ω).realPath 0)
  have hx : z.val.1 = 0 := congrFun (global_start P G hG ω) (.inr (.inl i))
  change score P.c₀ z - P.ω < 0
  apply sub_neg.mpr
  change z.val.1 + P.c₀ * Real.tanh (scalarValue z) < P.ω
  rw [hx]
  exact score_initial_unqualified P.c₀_pos P.c₀_lt_ω (scalarValue z)

/-- 03.19 OC18: a first action recorded by the native finite-horizon
search of the actual constructed run has strictly positive time. The event
equation here is only the premise of this conditional positivity lemma;
existence of an almost surely finite action remains a separate obligation. -/
theorem first_action_positive (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) (H t : ℝ) (i : Fin 2)
    (he : (((global P G hG ω).native H false).search 0).event = some (t, i)) :
    0 < t := by
  have ha := (((global P G hG ω).native H false).search 0).attained t i he
  rw [((global P G hG ω).native H false).initial_release] at ha
  by_contra! ht
  have ht0 : t = 0 := le_antisymm ht ha.1
  subst t
  exact (not_le_of_gt (global_initial_guard P G hG ω i)) ha.2.2

/-- 03.19 OC18: an actual first native focus by a finite horizon entails
an actual first native action no later on that same run and horizon. Guard
inclusion, native attainment, deferral and earliest-hit laws prove this;
neither a quiet schedule nor a finite act is supplied to the family. -/
theorem first_action_by_focus (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) (H t : ℝ) (i : Fin 2)
    (he : (((global P G hG ω).native H true).search 0).event = some (t, i)) :
    ∃ s j, (((global P G hG ω).native H false).search 0).event = some (s, j) ∧ s ≤ t := by
  have hf := (((global P G hG ω).native H true).search 0).attained t i he
  rw [((global P G hG ω).native H true).initial_release] at hf
  have hq := focus_implies_action P ((global P G hG ω).realPath t) i hf.2.2
  cases ha : (((global P G hG ω).native H false).search 0).event with
  | none =>
    have hd := (((global P G hG ω).native H false).search 0).deferred ha t
      ⟨by rw [((global P G hG ω).native H false).initial_release]; exact hf.1, hf.2.1⟩ i
    exact False.elim ((not_lt_of_gt hq) hd)
  | some p =>
    refine ⟨p.1, p.2, rfl, ?_⟩
    by_contra! ht
    have hd := (((global P G hG ω).native H false).search 0).earliest p.1 p.2 ha t
      (by rw [((global P G hG ω).native H false).initial_release]; exact hf.1) ht i
    exact (not_lt_of_gt hq) hd

end
end MindFormal.SharedNoiseOptimizer
