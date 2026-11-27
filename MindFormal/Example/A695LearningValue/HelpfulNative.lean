import MindFormal.Example.A695LearningValue.HelpfulScores
import MindFormal.Run.RetellingSeparation.NativeRelease

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Helpful
noncomputable section
open Set MeasureTheory RetellingSeparation
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def turn (m : ℕ) : Fin 2 := ⟨m%2,Nat.mod_lt _ (by norm_num)⟩

theorem native_focus_slot (eps : ℝ) (H : ℝ≥0) (m : ℕ) (hm : m < 10)
    (hmH : (m : ℝ) / 100 ≤ H) :
    (((R eps).native H true).search m).event = some ((m:ℝ)/100,turn m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    let S := (R eps).native H true
    have hprev (k : ℕ) (hk : k < m) : (S.search k).event=some ((k:ℝ)/100,turn k) := by
      apply ih k hk (hk.trans hm)
      have hh : (k:ℝ) ≤ m := by exact_mod_cast hk.le
      linarith
    have hrel : S.release m=(m:ℝ)/100 := by
      cases m with
      | zero => simpa using S.initial_release
      | succ k =>
        rw [S.next_release k _ _ (hprev k (Nat.lt_succ_self k))]
        change (k:ℝ)/100+1/100=((k+1:ℕ):ℝ)/100
        push_cast
        ring
    let l : Fin 11 := ⟨m,by omega⟩
    have hm9 : (m:ℝ) ≤ 9 := by exact_mod_cast (show m ≤ 9 by omega)
    have hwin : 0 ≤ (R eps).reads.guards true ((R eps).realPath ((m:ℝ)/100)) (turn m) := by
      rw [guard_formula]
      have hs := winner_release_score eps l hm
      change (R eps).reads.scores true ((R eps).realPath ((m:ℝ)/100)) (turn m)=
        -3*(m:ℝ)+1 at hs
      rw [hs]
      apply le_min
      · linarith [x_survives eps (turn m) (show 0 ≤ (m:ℝ)/100 by positivity)]
      · linarith
    apply event_at_release (S.search m) hrel hmH (turn m) hwin
    intro j hj _
    have hj' : j ≠ choose l := hj
    have hs := winner_release_score eps l hm
    have hr := rival_release_score eps l j hj'
    change (R eps).reads.scores true ((R eps).realPath ((m:ℝ)/100)) (turn m)=
      -3*(m:ℝ)+1 at hs
    change (R eps).reads.scores true ((R eps).realPath ((m:ℝ)/100)) j=
      -3*(m:ℝ) at hr
    change (R eps).reads.scores true ((R eps).realPath ((m:ℝ)/100)) j <
      (R eps).reads.scores true ((R eps).realPath ((m:ℝ)/100)) (turn m)
    linarith

/-- All ten visits occur at their native refractory releases. The same
record proves every later absence, including the below-threshold release. -/
theorem native_focus_record (eps : ℝ) (H : ℝ≥0) (m : ℕ) :
    (((R eps).native H true).search m).event =
      if m<10 ∧ (m:ℝ)/100 ≤ H then some ((m:ℝ)/100,turn m) else none := by
  by_cases hm : m<10 ∧ (m:ℝ)/100 ≤ H
  · rw [ite_eq_left hm]
    exact native_focus_slot eps H m hm.1 hm.2
  rw [ite_eq_right hm]
  cases he : (((R eps).native H true).search m).event with
  | none => rfl
  | some p =>
    obtain ⟨t,i⟩ := p
    have hl := native_event_time_lower ((R eps).native H true) m t i he
    change (m:ℝ)*(1/100) ≤ t at hl
    have ha := (((R eps).native H true).search m).attained t i he
    by_cases hm10 : m<10
    · exact False.elim (hm ⟨hm10,by linarith [ha.2.1]⟩)
    · have hmreal : (10:ℝ) ≤ m := by exact_mod_cast (not_lt.mp hm10)
      have ht : 1/10 ≤ t := by linarith
      exact False.elim ((not_le_of_gt (late_guard_negative eps ht i)) ha.2.2)

theorem pulse_off (eps : ℝ) {t : ℝ} (ht : 1 / 10 ≤ t) (i : Fin 2) :
    (R eps).pulse t i = 0 := by
  let H : ℝ≥0 := ⟨t,by linarith⟩
  rw [physicalGlobal_native_focus_field (R eps) H t ⟨by linarith,le_rfl⟩ i]
  unfold nativeFocusPulse
  apply ite_eq_right
  rintro ⟨m,s,he,_,hs⟩
  rw [native_focus_record eps H m] at he
  split_ifs at he with hm
  · have htime := congrArg Prod.fst (Option.some.inj he)
    change (m:ℝ)/100=s at htime
    have hmreal : (m:ℝ) ≤ 9 := by exact_mod_cast (show m ≤ 9 by omega)
    change t<s+1/100 at hs
    linarith

theorem target_after_stop (eps : ℝ) {t : ℝ} (ht : 1 / 10 ≤ t) (i : Fin 2) :
    1151/4900 ≤ target eps i t := by
  apply target_lower_off eps (by linarith) (fun j ↦ pulse_off eps ht j)
    (fun j ↦ by linarith [x_survives eps j (show 0 ≤ t by linarith)])
  intro j k
  have hh := w_acquired eps j k ht
  exact ⟨by linarith,by linarith⟩

theorem action_guard_negative (eps : ℝ) {t : ℝ} (ht : 0 ≤ t) (i : Fin 2) :
    (R eps).reads.guards false ((R eps).realPath t) i < 0 := by
  have hx : x eps i t ≤ 1 := by
    fin_cases i
    · change x eps 0 t ≤ 1
      linarith [x_total eps ht,x_nonnegative eps 1 t]
    · change x eps 1 t ≤ 1
      linarith [x_total eps ht,x_nonnegative eps 0 t]
  have he : (R eps).reads.guards false ((R eps).realPath t) i = x eps i t-2 := by
    simp [PhysicalNativeReads.guards,physicalReadState,R,mind,Holding.withClock,data,
      RationalMind.toInstance,RationalMind.readMap,linearRead_apply,x,mindActivity,
      PhysicalGlobalData.state]
  rw [he]
  linarith

theorem native_action_record (eps : ℝ) (H : ℝ≥0) (m : ℕ) :
    (((R eps).native H false).search m).event = none := by
  cases he : (((R eps).native H false).search m).event with
  | none => rfl
  | some p =>
    obtain ⟨t,i⟩ := p
    have hl := native_event_time_lower ((R eps).native H false) m t i he
    change (m:ℝ)*1 ≤ t at hl
    have ht : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg m) (by norm_num)).trans hl
    exact False.elim ((not_le_of_gt (action_guard_negative eps ht i))
      ((((R eps).native H false).search m).attained t i he).2.2)

end
end MindFormal.A695LearningValue.Helpful
