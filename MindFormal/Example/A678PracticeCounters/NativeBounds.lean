import MindFormal.Example.A678PracticeCounters.NativeRead

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A678PracticeCounters
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {k : Fin 3} {r : Native k hB} {L : r.Regulator} {ω : Ω}

namespace Certified
variable (Q : Certified L ω)
include Q

theorem value_correct (hk : k = 0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ (actual L).nativeGuard (5 / 2) ω () false t 0 := by
  have ht' : t ∈ Icc (0 : ℝ) (5 / 2) := ⟨ht.1,by linarith [ht.2]⟩
  rw [guard_eq (L := L) ht',Q.score_eq ht']
  have hx := Q.activity ht' 0
  have hv := Q.adverse_value hk ht'
  subst k
  norm_num [data,activityBox,allowance] at hx hv ⊢
  linarith [hx.1,hv.2,ht.2]

theorem value_rival (hk : k = 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (5 / 2)) :
    (actual L).nativeGuard (5 / 2) ω () false t 1 < 0 := by
  rw [guard_eq (L := L) ht,Q.score_eq ht]
  have hx := Q.activity ht 1
  have hv := (Q.banks ht).2 1
  subst k
  norm_num [data,activityBox,initialValue,valueRate,allowance] at hx hv ⊢
  linarith [hx.2,(abs_le.mp hv).1,ht.2]

theorem value_closed (hk : k = 0) {t : ℝ} (ht : t ∈ Icc (2 : ℝ) (5 / 2))
    (i : Fin 2) : (actual L).nativeGuard (5 / 2) ω () false t i < 0 := by
  have ht' : t ∈ Icc (0 : ℝ) (5 / 2) := ⟨by linarith [ht.1],ht.2⟩
  fin_cases i
  · rw [guard_eq (L := L) ht',Q.score_eq ht']
    have hx := Q.activity ht' 0
    have hv := Q.adverse_value hk ht'
    subst k
    norm_num [data,activityBox,allowance] at hx hv ⊢
    linarith [hx.2,hv.1,ht.1]
  · exact Q.value_rival hk ht'

theorem opposing_value (hk : k = 0) :
    mindValue (Q.realization.path.state (1 / 2)) 0 0 () <
      mindValue (Q.realization.path.state (3 / 2)) 0 0 () := by
  have h0 := Q.adverse_value hk (t := 1 / 2) (by norm_num)
  have h1 := Q.adverse_value hk (t := 3 / 2) (by norm_num)
  norm_num [allowance] at h0 h1
  linarith [h0.2,h1.1]

theorem release_correct (hk : k = 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (5 / 2)) :
    0 ≤ (actual L).nativeGuard (5 / 2) ω () false t 0 ∧
      (actual L).nativeGuard (5 / 2) ω () false t 1 < 0 := by
  rw [guard_eq (L := L) ht 0,Q.score_eq ht,guard_eq (L := L) ht 1]
  have hx := Q.activity ht 0
  subst k
  norm_num [data,activityBox] at hx ⊢
  linarith [hx.1]

theorem race_zero (hk : k = 1) :
    0 ≤ (actual L).nativeGuard (5 / 2) ω () false 0 0 ∧
      (actual L).nativeScore (5 / 2) ω () false 0 1 <
        (actual L).nativeScore (5 / 2) ω () false 0 0 := by
  simp only [guard_eq (L := L) (by norm_num : (0 : ℝ) ∈ Icc 0 (5 / 2)),
    Q.score_eq (by norm_num : (0 : ℝ) ∈ Icc 0 (5 / 2)),Q.initial]
  subst k
  norm_num [data,start,mindActivity,initialActivity]

theorem race_one (hk : k = 1) :
    0 ≤ (actual L).nativeGuard (5 / 2) ω () false 1 0 ∧
      (actual L).nativeScore (5 / 2) ω () false 1 1 <
        (actual L).nativeScore (5 / 2) ω () false 1 0 := by
  have hm := (Q.race_moments hk).1
  simp only [guard_eq (L := L) (by norm_num : (1 : ℝ) ∈ Icc 0 (5 / 2)),
    Q.score_eq (by norm_num : (1 : ℝ) ∈ Icc 0 (5 / 2))]
  subst k
  norm_num [data]
  constructor <;> linarith [hm.1,hm.2]

theorem race_two (hk : k = 1) :
    0 ≤ (actual L).nativeGuard (5 / 2) ω () false 2 1 ∧
      (actual L).nativeScore (5 / 2) ω () false 2 0 <
        (actual L).nativeScore (5 / 2) ω () false 2 1 := by
  have hm := (Q.race_moments hk).2.1
  simp only [guard_eq (L := L) (by norm_num : (2 : ℝ) ∈ Icc 0 (5 / 2)),
    Q.score_eq (by norm_num : (2 : ℝ) ∈ Icc 0 (5 / 2))]
  subst k
  norm_num [data]
  constructor <;> linarith [hm.1,hm.2]

end Certified
end
end MindFormal.A678PracticeCounters
