import MindFormal.Example.ConditionalRoutes.Acquired

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.ConditionalRoutes.Acquired
noncomputable section
open Set MeasureTheory PageFamily Page
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def demoTarget (negative : Bool) : ℝ :=
  (if negative then 1/5 else 1/4)-parameters.activity.g

theorem teaching_plateau (negative : Bool) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    display negative t endorse = 1 ∧ target negative t endorse = demoTarget negative ∧
      target negative t (premise negative) = demoTarget negative := by
  have hp : t ∈ Ioc (pulseStart 0) (pulseEnd 0) := by simpa [pulseStart,pulseEnd] using ht
  have hu := pulse_value pulseStart pulseEnd (vector negative) pulse_order pulse_disjoint hp
  have hx := pulse_value pulseStart pulseEnd
    (fun k ↦ normalizedTarget 1 parameters.activity.g (vector negative k)) pulse_order pulse_disjoint hp
  dsimp only [display,target,cut,inputJump,targetJump]
  rw [hu,hx]
  simp only [vector_target]
  cases negative <;> norm_num [vector,mask,prepMask,premise,demoTarget,parameters,PageRole.parameters,
    endorse,antecedent,consequent,negativeAntecedent,negativeConsequent,negativeWord]

theorem target_zero (negative : Bool) : target negative 0 = 0 := by
  apply pulse_zero pulseStart pulseEnd _ pulse_order
  intro k hk
  have hs : 0 ≤ pulseStart k := by fin_cases k <;> norm_num [pulseStart]
  linarith [hk.1]

theorem opposite_target_zero (negative : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (j : Content) (hj : j ∈ queryMask (!negative)) : target negative t j = 0 := by
  rcases eq_or_lt_of_le ht.1 with he | he
  · rw [← he,target_zero]; rfl
  · have hp : t ∈ Ioc (pulseStart 0) (pulseEnd 0) := by simpa [pulseStart,pulseEnd] using And.intro he ht.2
    have hx := pulse_value pulseStart pulseEnd
      (fun k ↦ normalizedTarget 1 parameters.activity.g (vector negative k)) pulse_order pulse_disjoint hp
    dsimp only [target,cut,targetJump]
    rw [hx,vector_target]
    have hn : j ∉ mask negative 0 := by
      cases negative <;> fin_cases j <;> norm_num [mask,prepMask,queryMask,
        endorse,antecedent,consequent,negativeAntecedent,negativeConsequent,negativeWord,queryCue] at *
    simp [hn]

theorem endorse_after (negative : Bool) {t : ℝ} (ht : 1 < t) :
    display negative t endorse = 0 ∧ target negative t endorse = 0 := by
  have hu : display negative t endorse = 0 := by
    unfold display cut inputJump
    rw [pulse_steps pulseStart pulseEnd _ pulse_order]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = 0
    · subst k
      have hn : t ∉ Ioc (pulseStart 0) (pulseEnd 0) :=
        fun hh ↦ (not_le.mpr ht) (by simpa [pulseEnd] using hh.2)
      simp [hn]
    · have hv : vector negative k endorse = 0 := by
        fin_cases k <;> simp_all [vector,mask,endorse,ifWord,antecedent,consequent]
      split_ifs <;> simp [hv]
  refine ⟨hu,?_⟩
  rw [← congrFun (display_model negative t) endorse]
  simp [normalizedTarget,hu,parameters.activity.g_pos.le]

theorem decline_absent (negative : Bool) (t : ℝ) : display negative t decline = 0 := by
  unfold display cut inputJump
  rw [pulse_steps pulseStart pulseEnd _ pulse_order]
  apply Finset.sum_eq_zero
  intro k _
  have hv : vector negative k decline = 0 := by
    cases negative <;> fin_cases k <;> norm_num [vector,mask,prepMask,decline,
      endorse,antecedent,consequent,negativeAntecedent,negativeConsequent,negativeWord,ifWord]
  split_ifs <;> simp [hv]

theorem same_telling {t : ℝ} (ht : 1 < t) : display false t = display true t := by
  funext i
  unfold display cut inputJump
  rw [pulse_steps pulseStart pulseEnd _ pulse_order,pulse_steps pulseStart pulseEnd _ pulse_order]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k = 0
  · subst k
    have hn : t ∉ Ioc (pulseStart 0) (pulseEnd 0) :=
      fun hh ↦ (not_le.mpr ht) (by simpa [pulseEnd] using hh.2)
    simp [hn]
  · have hv : vector false k i = vector true k i := by
      fin_cases k <;> simp_all [vector,mask]
    simp [hv]

theorem world_query {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω (Coord 11))
    (negative task : Bool) {t : ℝ} (ht : t ∈ Ioc (ready : ℝ) deadline)
    (hist : FiniteActionHistory Content) (ω : Ω) :
    strictPastInput (world B negative task).world t hist ω = queryVector task := by
  rw [world_read,received_before_deadline _ _ _ _ _ _ _ t ht.2]
  funext i
  simp [presentation,not_le.mpr ht.1,ht.2]

theorem world_blank {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω (Coord 11))
    (negative task : Bool) {t : ℝ} (ht : t ∈ Ioc (blank : ℝ) ready)
    (hist : FiniteActionHistory Content) (ω : Ω) (i : Content) :
    strictPastInput (world B negative task).world t hist ω i ≤ parameters.a := by
  have hh := (world_acquisition B negative task ht.2 hist ω i).2
  simpa [display_blank negative ht.1] using hh

end
end MindFormal.ConditionalRoutes.Acquired
