import MindFormal.Chapters.Ch10.CompletedResponse
import MindFormal.Equations.NativeRecursion
import MindFormal.Tools.RationalExpr
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Logic.Reasoning
noncomputable section
open Set
open scoped BigOperators

def wasonFirst : Fin 5 → ℝ := ![24/100,12/100,1/100,1/100,3/100]
def wasonSecond (three : Bool) : Fin 5 → ℝ :=
  if three then ![1/100,22/100,1/100,1/100,7/100]
  else ![1/100,3/100,1/100,1/100,24/100]
def wasonLast : Fin 5 → ℝ := ![1/100,1/100,1/100,1/100,24/100]
def wasonAtD : Fin 5 → ℝ := ![2/25,1/25,1/300,1/300,1/100]
def wasonAtThree : Fin 5 → ℝ := ![29/450,2/25,13/2700,13/2700,7/300]
def wasonD : ℝ := Real.log (3/2)
def wasonThree : ℝ := wasonD+Real.log (9/7)
def wasonDone (three : Bool) : ℝ :=
  if three then wasonThree+Real.log (65/48) else wasonD+Real.log (23/16)

/-- Exact evolution of all five activities at the first act, before any
change of targets. The next phase starts from this state. -/
theorem wason_first_carried (i : Fin 5) :
    referenceActivity 1 (wasonFirst i) 0 wasonD = wasonAtD i := by
  have he : Real.exp (-wasonD) = 2/3 := by
    rw [wasonD,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<3/2)]
    norm_num
  fin_cases i <;> norm_num [referenceActivity,wasonFirst,wasonAtD,he]

/-- The entire refractory interval is included in this evolution; no
coordinate is reset at the second release or at the second act. -/
theorem wason_second_carried (i : Fin 5) :
    referenceActivity 1 (wasonSecond true i) (wasonAtD i) (Real.log (9/7)) =
      wasonAtThree i := by
  have he : Real.exp (-Real.log ((9:ℝ)/7)) = 7/9 := by
    rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<9/7)]
    norm_num
  fin_cases i <;> norm_num [referenceActivity,wasonSecond,wasonAtD,wasonAtThree,he]

theorem wason_release_room :
    (1/5:ℝ)<Real.log (9/7) ∧ (1/5:ℝ)<Real.log (65/48) ∧
      (1/5:ℝ)<Real.log (23/16) := by
  have he : Real.exp ((1:ℝ)/5) ≤ (expUpper (1/5) : ℝ) := by
    simpa using exp_le_expUpper (y:=1/5) (by norm_num) (by norm_num)
  have hu : Real.exp ((1:ℝ)/5) < 9/7 := he.trans_lt (by
    norm_num [expUpper,Finset.sum_range_succ])
  refine ⟨(Real.lt_log_iff_exp_lt (by norm_num)).mpr hu,
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (hu.trans (by norm_num)),
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (hu.trans (by norm_num))⟩

theorem below_after_release {target start bar t : ℝ}
    (hT : target < bar) (hx : start ≤ bar) (ht : 0 < t) :
    referenceActivity 1 target start t < bar := by
  have he : 0 < Real.exp (-t) := Real.exp_pos _
  have he1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  unfold referenceActivity
  norm_num only [neg_mul,one_mul]
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) he.le,
    mul_pos (sub_pos.mpr hT) (sub_pos.mpr he1)]

/-- A later held phase, with the actual release strictly after its switch.
Rivals at the old threshold have decayed during the refractory interval. -/
theorem held_later_event {N : ℕ} (target start : Fin N → ℝ) (w : Fin N)
    {phase release H bar : ℝ} (score : ℝ → Fin N → ℝ)
    (S : NativeSearch (fun t j ↦ score t j-bar) score release H)
    (hphase : phase < release)
    (hx : start w < bar) (hT : bar < target w)
    (hr : release ≤ phase+arrival 1 (target w) (start w) bar)
    (hH : phase+arrival 1 (target w) (start w) bar ≤ H)
    (held : ∀ t ∈ Icc release (phase+arrival 1 (target w) (start w) bar), ∀ j,
      score t j = referenceActivity 1 (target j) (start j) (t-phase))
    (rivals : ∀ j, j ≠ w → target j < bar ∧ start j ≤ bar) :
    S.event = some (phase+arrival 1 (target w) (start w) bar,w) := by
  apply (native_event_iff S w).mpr
  refine ⟨hr,hH,?_,?_,?_,?_⟩
  · rw [held _ ⟨hr,le_rfl⟩ w]
    simpa using (arrival_hits (by norm_num : (0:ℝ)<1) hx hT).2.ge
  · intro t hrt hth j
    rw [held t ⟨hrt,hth.le⟩ j]
    by_cases hj : j=w
    · subst j
      have hb := arrival_before (by norm_num : (0:ℝ)<1) hx hT
        (show t-phase<arrival 1 (target w) (start w) bar by linarith)
      linarith
    · have hb := below_after_release (rivals j hj).1 (rivals j hj).2
        (show 0<t-phase by linarith)
      linarith
  · intro j hj
    by_cases hjw : j=w
    · subst j; rfl
    · rw [held _ ⟨hr,le_rfl⟩ j] at hj
      have hb := below_after_release (rivals j hjw).1 (rivals j hjw).2
        (show 0<phase+arrival 1 (target w) (start w) bar-phase by
          linarith [(arrival_hits (by norm_num : (0:ℝ)<1) hx hT).1])
      exact False.elim (by linarith)
  · intro j hj _
    by_cases hjw : j=w
    · exact hjw.symm.le
    · rw [held _ ⟨hr,le_rfl⟩ j] at hj
      have hb := below_after_release (rivals j hjw).1 (rivals j hjw).2
        (show 0<phase+arrival 1 (target w) (start w) bar-phase by
          linarith [(arrival_hits (by norm_num : (0:ℝ)<1) hx hT).1])
      exact False.elim (by linarith)

/-- The source's carried, piecewise held comparison. Target switches are
at the calculated act times, whose native status is proved below. -/
def wasonScore (three : Bool) (t : ℝ) (i : Fin 5) : ℝ :=
  if t ≤ wasonD then referenceActivity 1 (wasonFirst i) 0 t
  else if three && decide (wasonThree < t) then
    referenceActivity 1 (wasonLast i) (wasonAtThree i) (t-wasonThree)
  else referenceActivity 1 (wasonSecond three i) (wasonAtD i) (t-wasonD)

theorem wason_first_native (three : Bool) {H : ℝ} (hH : wasonD ≤ H)
    (S : NativeSchedule (fun t i ↦ wasonScore three t i-2/25)
      (wasonScore three) H (1/5)) : (S.search 0).event = some (wasonD,0) := by
  have hd : 0 < wasonD := Real.log_pos (by norm_num)
  apply (native_event_iff (S.search 0) 0).mpr
  refine ⟨by rw [S.initial_release]; exact hd.le,hH,?_,?_,?_,?_⟩
  · simp [wasonScore,wason_first_carried,wasonAtD]
  · intro t hrt htd j
    rw [S.initial_release] at hrt
    have he : 2/3 < Real.exp (-t) := by
      have hh := Real.exp_lt_exp.mpr (neg_lt_neg htd)
      have hD : Real.exp (-wasonD) = 2/3 := by
        rw [wasonD,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<3/2)]
        norm_num
      rwa [hD] at hh
    have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    fin_cases j <;> simp [wasonScore,htd.le,wasonFirst,referenceActivity] <;> nlinarith
  · intro j hj
    simp only [wasonScore,le_refl,ite_true,wason_first_carried] at hj ⊢
    fin_cases j <;> norm_num [wasonAtD] at *
  · intro j hj _
    exact Fin.zero_le _

theorem wason_second_native {H : ℝ} (hH : wasonThree ≤ H)
    (S : NativeSchedule (fun t i ↦ wasonScore true t i-2/25)
      (wasonScore true) H (1/5)) : (S.search 1).event=some (wasonThree,1) := by
  have hrm := wason_release_room.1
  have hd3 : wasonD < wasonThree := by dsimp [wasonThree]; linarith
  have hd := wason_first_native true (hd3.le.trans hH) S
  have hr := S.next_release 0 wasonD 0 hd
  have he : arrival 1 (wasonSecond true 1) (wasonAtD 1) (2/25)=Real.log (9/7) := by
    norm_num [arrival,wasonSecond,wasonAtD]
  have hf := held_later_event (wasonSecond true) wasonAtD (1:Fin 5)
    (phase:=wasonD) (wasonScore true) (S.search 1)
    (by rw [hr]; linarith) (by norm_num [wasonAtD]) (by norm_num [wasonSecond])
    (by rw [hr,he]; linarith) (by rw [he]; exact hH)
    (by
      intro t ht j
      rw [hr] at ht
      have htd : ¬t ≤ wasonD := by linarith [ht.1]
      have ht3 : ¬wasonThree<t := by rw [he] at ht; exact not_lt.mpr ht.2
      simp [wasonScore,htd,ht3])
    (by intro j hj; fin_cases j <;> norm_num [wasonSecond,wasonAtD] at *)
  simpa only [he,wasonThree] using hf

/-- Both complete native records in GI1.5, including the final done act.
The schedule's releases are derived from its preceding acts and pause. -/
theorem wason_complete_native (three : Bool) {H : ℝ} (hH : wasonDone three ≤ H)
    (S : NativeSchedule (fun t i ↦ wasonScore three t i-2/25)
      (wasonScore three) H (1/5)) :
    (S.search 0).event=some (wasonD,0) ∧
      (if three then (S.search 1).event=some (wasonThree,1) ∧
        (S.search 2).event=some (wasonDone true,4)
       else (S.search 1).event=some (wasonDone false,4)) := by
  have hm := wason_release_room
  cases three with
  | false =>
    have hdH : wasonD ≤ H := by simp only [wasonDone,Bool.false_eq_true,ite_false] at hH; linarith [hm.2.2]
    have hd := wason_first_native false hdH S
    refine ⟨hd,?_⟩
    simp only [Bool.false_eq_true,ite_false]
    have hr := S.next_release 0 wasonD 0 hd
    have he : arrival 1 (wasonSecond false 4) (wasonAtD 4) (2/25)=Real.log (23/16) := by
      norm_num [arrival,wasonSecond,wasonAtD]
    have hf := held_later_event (wasonSecond false) wasonAtD (4:Fin 5)
      (phase:=wasonD) (wasonScore false) (S.search 1)
      (by rw [hr]; linarith) (by norm_num [wasonAtD]) (by norm_num [wasonSecond])
      (by rw [hr,he]; linarith [hm.2.2]) (by simpa [he,wasonDone] using hH)
      (by
        intro t ht j
        rw [hr] at ht
        have htd : ¬t ≤ wasonD := by linarith [ht.1]
        simp [wasonScore,htd])
      (by intro j hj; fin_cases j <;> norm_num [wasonSecond,wasonAtD] at *)
    simpa [he,wasonDone] using hf
  | true =>
    have h3H : wasonThree ≤ H := by simp only [wasonDone,ite_true] at hH; linarith [hm.2.1]
    have hdH : wasonD ≤ H := by dsimp [wasonThree] at h3H; linarith [hm.1]
    have hd := wason_first_native true hdH S
    have h3 := wason_second_native h3H S
    refine ⟨hd,?_⟩
    simp only [ite_true]
    refine ⟨h3,?_⟩
    have hr := S.next_release 1 wasonThree 1 h3
    have he : arrival 1 (wasonLast 4) (wasonAtThree 4) (2/25)=Real.log (65/48) := by
      norm_num [arrival,wasonLast,wasonAtThree]
    have hf := held_later_event wasonLast wasonAtThree (4:Fin 5)
      (phase:=wasonThree) (wasonScore true) (S.search 2)
      (by rw [hr]; linarith) (by norm_num [wasonAtThree]) (by norm_num [wasonLast])
      (by rw [hr,he]; linarith [hm.2.1]) (by simpa [he,wasonDone] using hH)
      (by
        intro t ht j
        rw [hr] at ht
        have ht3 : wasonThree<t := by linarith [ht.1]
        have htd : ¬t ≤ wasonD := by dsimp [wasonThree] at ht3; linarith [hm.1]
        simp [wasonScore,htd,ht3])
      (by intro j hj; fin_cases j <;> norm_num [wasonLast,wasonAtThree] at *)
    simpa [he,wasonDone] using hf

/-- These target tables really are I's full normalized targets with the
printed floor and subtraction. The denominator is strictly positive. -/
theorem wason_normalized (three : Bool) (stage : Fin 3) :
    let target := ![wasonFirst,wasonSecond three,wasonLast] stage
    0 < 1-∑ j, (target j+1/50) ∧
      ∀ i, normalizedTarget 1 (1/50)
        (fun j ↦ (target j+1/50)/(1-∑ k, (target k+1/50))) i=target i := by
  cases three <;> fin_cases stage <;>
    norm_num [wasonFirst,wasonSecond,wasonLast,Fin.sum_univ_succ,normalizedTarget,pool] <;>
    intro i <;> fin_cases i <;> norm_num

/-- The calculated switches are continuous because every coordinate is
carried. Thus the original constructor supplies a genuine native schedule. -/
theorem wason_score_continuous (three : Bool) (i : Fin 5) :
    Continuous (fun t ↦ wasonScore three t i) := by
  have hc (T x a : ℝ) : Continuous (fun t ↦ referenceActivity 1 T x (t-a)) := by
    unfold referenceActivity; fun_prop
  have hd3 : wasonD < wasonThree := by
    dsimp [wasonThree]; linarith [wason_release_room.1]
  cases three with
  | false =>
    change Continuous (fun t ↦ if t ≤ wasonD then _ else _)
    simp only [Bool.false_and]
    apply Continuous.if_le (by unfold referenceActivity; fun_prop) (hc _ _ _)
      continuous_id continuous_const
    intro t ht
    change t=wasonD at ht
    subst t
    simpa only [sub_self,referenceActivity_zero] using wason_first_carried i
  | true =>
    have hinner : Continuous (fun t ↦ if t ≤ wasonThree then
        referenceActivity 1 (wasonSecond true i) (wasonAtD i) (t-wasonD)
        else referenceActivity 1 (wasonLast i) (wasonAtThree i) (t-wasonThree)) := by
      apply Continuous.if_le (hc _ _ _) (hc _ _ _) continuous_id continuous_const
      intro t ht
      change t=wasonThree at ht
      subst t
      simpa [wasonThree,referenceActivity_zero] using wason_second_carried i
    have heq : (fun t ↦ wasonScore true t i) =
        (fun t ↦ if t ≤ wasonD then referenceActivity 1 (wasonFirst i) 0 t else
          if t ≤ wasonThree then referenceActivity 1 (wasonSecond true i) (wasonAtD i) (t-wasonD)
          else referenceActivity 1 (wasonLast i) (wasonAtThree i) (t-wasonThree)) := by
      funext t
      by_cases ht : t ≤ wasonThree <;> simp [wasonScore,ht,not_lt.mpr,not_le.mp]
    rw [heq]
    apply Continuous.if_le (by unfold referenceActivity; fun_prop) hinner continuous_id continuous_const
    intro t ht
    change t=wasonD at ht
    subst t
    rw [ite_eq_left hd3.le,sub_self,referenceActivity_zero]
    exact wason_first_carried i

/-- Nonempty held numeric witness, on the original native schedule type. -/
theorem wason_corner_exists (three : Bool) :
    ∃ S : NativeSchedule (fun t i ↦ wasonScore three t i-2/25)
      (wasonScore three) (wasonDone three) (1/5),
      (S.search 0).event=some (wasonD,0) ∧
        (if three then (S.search 1).event=some (wasonThree,1) ∧
          (S.search 2).event=some (wasonDone true,4)
         else (S.search 1).event=some (wasonDone false,4)) := by
  let S := nativeScheduleOfPaths (fun t i ↦ wasonScore three t i-2/25)
    (wasonScore three) (wasonDone three) (1/5) (by norm_num)
    (fun i ↦ ((wason_score_continuous three i).sub continuous_const).continuousOn)
  exact ⟨S,wason_complete_native three le_rfl S⟩

/-- B and 7 stay below .01 in every phase, including both refractory
intervals and all time after completion. -/
theorem wason_unmentioned_below (three : Bool) (t : ℝ) (i : Fin 5)
    (hi : i=2 ∨ i=3) : wasonScore three t i<1/100 := by
  have bound (x s : ℝ) (hx : x<1/100) :
      referenceActivity 1 (1/100) x s<1/100 := by
    dsimp [referenceActivity]
    have := mul_neg_of_neg_of_pos (sub_neg.mpr hx) (Real.exp_pos (-1*s))
    linarith
  rcases hi with rfl | rfl <;> cases three <;>
    unfold wasonScore <;> split_ifs <;>
    norm_num [wasonFirst,wasonSecond,wasonLast,wasonAtD,wasonAtThree] <;>
    apply bound <;> norm_num

/-- The release control uses scores, even when D precedes 7 in priority.
All other output contents, not only the displayed pair, are retained. -/
theorem already_eligible_seven {N : ℕ} (d seven : Fin N) {score : ℝ → Fin N → ℝ}
    {release H : ℝ} (S : NativeSearch (fun t i ↦ score t i-2/25) score release H)
    (hH : release ≤ H) (hd : score release d=9/100) (h7 : score release seven=12/100)
    (others : ∀ i, i ≠ seven → score release i<12/100) :
    d ≠ seven ∧ 0 ≤ score release d-2/25 ∧ S.event=some (release,seven) := by
  have hne : d ≠ seven := by intro h; rw [h,h7] at hd; norm_num at hd
  refine ⟨hne,by rw [hd]; norm_num,(native_release_iff S hH seven).mpr ?_⟩
  refine ⟨by rw [h7]; norm_num,?_,?_⟩
  · intro i _
    by_cases hi : i=seven
    · rw [hi]
    · exact (others i hi).le.trans_eq h7.symm
  · intro i _ he
    by_cases hi : i=seven
    · exact hi.symm.le
    · exact False.elim ((ne_of_lt (others i hi)) (he.trans h7))

end
end MindFormal.Logic.Reasoning
