import MindFormal.Example.A678PracticeCounters.Writers

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A678PracticeCounters
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair
open scoped NNReal

theorem exp_neg_bounds {x : ℝ} (hx : 0 ≤ x) :
    1 - x ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ 1 / (1 + x) := by
  constructor
  · linarith [Real.add_one_le_exp (-x)]
  · rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp x])

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {k : Fin 3} {r : Native k hB} {L : r.Regulator} {ω : Ω}

namespace Certified
variable (Q : Certified L ω)

theorem race_formula (hk : k = 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (5 / 2))
    (i : Fin 2) :
    RedundantPrice.held (1 / 10) t (initialActivity 1 i)
        (if i = 0 then 7 / 1000 else 898 / 1000) - 2 * allowance ≤
      mindActivity (Q.realization.path.state t) i ∧
    mindActivity (Q.realization.path.state t) i ≤
      RedundantPrice.held (1 / 10) t (initialActivity 1 i)
        (if i = 0 then 11 / 1000 else 902 / 1000) + 2 * allowance := by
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
  simpa [start,data,mindActivity] using hb

set_option maxHeartbeats 800000 in
-- Seven fixed-time reads are reduced together before the linear comparisons.
theorem race_moments (hk : k = 1) :
    (1 / 25 < mindActivity (Q.realization.path.state 1) 0 -
        mindActivity (Q.realization.path.state 1) 1 ∧
      3 / 20 < mindActivity (Q.realization.path.state 1) 0) ∧
    (1 / 100 < mindActivity (Q.realization.path.state 2) 1 -
        mindActivity (Q.realization.path.state 2) 0 ∧
      3 / 20 < mindActivity (Q.realization.path.state 2) 1) ∧
    (mindActivity (Q.realization.path.state (1 / 2)) 1 ≤ 141 / 1000 ∧
      1 / 5 ≤ mindActivity (Q.realization.path.state (3 / 2)) 1 ∧
      21 / 100 ≤ mindActivity (Q.realization.path.state (3 / 2)) 0) := by
  have ha := Q.race_formula hk (t := 1) (by norm_num) 0
  have hb := Q.race_formula hk (t := 1) (by norm_num) 1
  have hc := Q.race_formula hk (t := 2) (by norm_num) 0
  have hd := Q.race_formula hk (t := 2) (by norm_num) 1
  have he := Q.race_formula hk (t := 1 / 2) (by norm_num) 1
  have hf := Q.race_formula hk (t := 3 / 2) (by norm_num) 1
  have hg := Q.race_formula hk (t := 3 / 2) (by norm_num) 0
  have h1 := exp_neg_bounds (x := 1 / 10) (by norm_num)
  have h2 := exp_neg_bounds (x := 1 / 5) (by norm_num)
  have h3 := exp_neg_bounds (x := 1 / 20) (by norm_num)
  have h4 := exp_neg_bounds (x := 3 / 20) (by norm_num)
  norm_num [RedundantPrice.held,initialActivity,allowance] at ha hb hc hd he hf hg h1 h2 h3 h4
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_⟩
  · linarith only [ha.1,hb.2,h1.1]
  · linarith only [ha.1,h1.1]
  · linarith only [hc.2,hd.1,h2.2]
  · linarith only [hd.1,h2.2]
  · linarith only [he.2,h3.1]
  · linarith only [hf.1,h4.2]
  · linarith only [hg.1,h4.1]

end Certified
end
end MindFormal.A678PracticeCounters
