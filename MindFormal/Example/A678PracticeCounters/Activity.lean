import MindFormal.Example.A678PracticeCounters.Event

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A678PracticeCounters
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair
open scoped NNReal BigOperators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {k : Fin 3} {r : Native k hB} {L : r.Regulator} {ω : Ω}

namespace Certified
variable (Q : Certified L ω)

theorem data_eq : Q.realization.path.data = (mind k).drift := Q.realization.data

theorem input_bounds (t : ℝ) (i : Fin 2) :
    (base k i : ℝ) ≤ Q.realization.path.input t i ∧
      Q.realization.path.input t i ≤ (base k i : ℝ) + small := by
  rw [Q.realization.input]
  exact returned_bounds k _ i

theorem targets {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (5 / 2)) :
    ∀ i : Fin 2, k = 1 →
      (if i = 0 then 7 / 1000 else 898 / 1000) ≤ Q.realization.path.target i t ∧
      Q.realization.path.target i t ≤ (if i = 0 then 11 / 1000 else 902 / 1000) := by
  intro i hk
  subst k
  have hc := targets_checked i
  have he := (RExpr.bound_sound (coefficientBox 1) ((data 1).targetE i) hc.1).1 _
    (coefficient_mem (Q.box t ht) _ _ (Q.input_bounds t) (Q.realization.path.pulse_mem t))
  have hl : ((if i = 0 then 7 / 1000 else 898 / 1000 : ℚ) : ℝ) ≤
      ((RExpr.bound (coefficientBox 1) ((data 1).targetE i)).lo : ℝ) :=
    Rat.cast_le.mpr hc.2.1
  have hu : ((RExpr.bound (coefficientBox 1) ((data 1).targetE i)).hi : ℝ) ≤
      ((if i = 0 then 11 / 1000 else 902 / 1000 : ℚ) : ℝ) :=
    Rat.cast_le.mpr hc.2.2
  rw [(data 1).eval_targetE (admissible 1)] at he
  change _ ≤ normalizedTarget (mind 1).drift.activity.σ (mind 1).drift.activity.g
      (assembledInputs (mind 1).drift (Q.realization.path.input t)
        (Q.realization.path.pulse t) (Q.realization.path.state t)) i ∧
    normalizedTarget (mind 1).drift.activity.σ (mind 1).drift.activity.g
      (assembledInputs (mind 1).drift (Q.realization.path.input t)
        (Q.realization.path.pulse t) (Q.realization.path.state t)) i ≤ _ at he
  have hd := Q.data_eq
  unfold SharpPath.target
  rw [hd]
  fin_cases i <;> norm_num at hl hu ⊢ <;> exact ⟨hl.trans he.1,he.2.trans hu⟩

theorem small_activity (hk : k ≠ 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (5 / 2))
    (i : Fin 2) :
    ((activityBox k i).1 : ℝ) ≤ mindActivity (Q.realization.path.state t) i ∧
      mindActivity (Q.realization.path.state t) i ≤ (activityBox k i).2 := by
  have hb := A617Judgment.sharp_activity_bounds Q.realization.path i ht.1
    (fun s hs ↦ Q.innovation _ _
      (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans ht.2)))
    (a := 0) (b := 1) (fun s _ ↦
      ⟨(Q.realization.path.target_bounds i s).1,by
        have h := (Q.realization.path.target_bounds i s).2
        have hg := Q.realization.path.data.activity.g_pos
        linarith⟩)
  have hν : Q.realization.path.data.activity.ν = 1 / 1000000 := by
    rw [Q.data_eq]
    simp [mind,EquationInstance.drift,RationalMind.toInstance,data,hk]
  rw [hν,Q.initial] at hb
  have he := Real.add_one_le_exp (-(1 / 1000000 : ℝ)*t)
  simp only [neg_mul] at he
  fin_cases i <;>
    norm_num [RedundantPrice.held,start,data,mindActivity,initialActivity,
      activityBox,hk,allowance] at hb ⊢ <;>
    constructor <;> nlinarith [hb.1,hb.2,ht.2]

theorem race_activity {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (5 / 2)) (i : Fin 2)
    (hk : k = 1) :
    ((activityBox k i).1 : ℝ) ≤ mindActivity (Q.realization.path.state t) i ∧
      mindActivity (Q.realization.path.state t) i ≤ (activityBox k i).2 := by
  subst k
  have hb := A617Judgment.sharp_activity_bounds Q.realization.path i ht.1
    (fun s hs ↦ Q.innovation _ _
      (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans ht.2)))
    (a := if i = 0 then 7 / 1000 else 898 / 1000)
    (b := if i = 0 then 11 / 1000 else 902 / 1000)
    (fun s hs ↦ Q.targets ⟨hs.1,hs.2.trans ht.2⟩ i rfl)
  have hν : Q.realization.path.data.activity.ν = 1 / 10 := by
    rw [Q.data_eq]
    norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data]
  rw [hν,Q.initial] at hb
  have hp : Real.exp ((1 / 10 : ℝ)*t) ≤ 9 / 7 := by
    have h := exp_le_expUpper (y := (1 / 4 : ℚ)) (by norm_num) (by norm_num)
    apply (Real.exp_le_exp.mpr (show (1 / 10 : ℝ)*t ≤ (1 / 4 : ℚ) by
      norm_num; linarith [ht.2])).trans
    exact h.trans (by norm_num [expUpper,Finset.sum_range_succ])
  have he : 7 / 9 ≤ Real.exp (-((1 / 10 : ℝ)*t)) := by
    rw [Real.exp_neg,← one_div]
    convert one_div_le_one_div_of_le (Real.exp_pos _) hp using 1
    norm_num
  have he1 : Real.exp (-((1 / 10 : ℝ)*t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
  fin_cases i <;>
    norm_num [RedundantPrice.held,start,data,mindActivity,initialActivity,
      activityBox,allowance] at hb ⊢ <;>
    constructor <;> nlinarith [hb.1,hb.2]

theorem activity {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (5 / 2)) (i : Fin 2) :
    ((activityBox k i).1 : ℝ) ≤ mindActivity (Q.realization.path.state t) i ∧
      mindActivity (Q.realization.path.state t) i ≤ (activityBox k i).2 := by
  by_cases hk : k = 1
  · exact Q.race_activity ht i hk
  · exact Q.small_activity hk ht i

theorem trace {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (5 / 2)) (i : Fin 2) :
    ((activityBox k i).1 : ℝ) ≤ mindTrace (Q.realization.path.state t) i () ∧
      mindTrace (Q.realization.path.state t) i () ≤ (activityBox k i).2 := by
  apply trace_interval Q.realization.path i () ht.1
  · rw [Q.initial]
    fin_cases k <;> fin_cases i <;>
      norm_num [start,data,mindTrace,activityBox,initialActivity]
  · intro s hs
    exact Q.activity ⟨hs.1,hs.2.trans ht.2⟩ i

end Certified
end
end MindFormal.A678PracticeCounters
