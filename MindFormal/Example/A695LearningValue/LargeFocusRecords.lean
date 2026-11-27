import MindFormal.Example.A695LearningValue.LargeFocusPrefix

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Large
noncomputable section
open Set MeasureTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Every release selects the same native maximum. The strict lead is
derived from the earlier endogenous pulses and the full pool and writers. -/
theorem focus_held (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    (hzero : a = 0 → winner = 0) (H : ℝ≥0) :
    ∀ m : ℕ, (m : ℝ) * releaseTime ≤ H →
      (((R eps winner a).native H true).search m).event = some ((m : ℝ) * releaseTime, winner) := by
  let S := (R eps winner a).native H true
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hm0 : m = 0
    · subst m
      simpa only [Nat.cast_zero,zero_mul] using first_focus eps winner a hzero H
    have hprev : ∀ k < m, (S.search k).event = some ((k : ℝ) * releaseTime, winner) := by
      intro k hk
      exact ih k hk ((mul_le_mul_of_nonneg_right
        (by exact_mod_cast hk.le : (k : ℝ) ≤ m) releaseTime_pos.le).trans hm)
    have hrel : S.release m = (m : ℝ) * releaseTime := by
      cases m with
      | zero => contradiction
      | succ k =>
        rw [S.next_release k _ _ (hprev k (Nat.lt_succ_self k))]
        change (k : ℝ) * releaseTime+releaseTime = ((k+1:ℕ):ℝ) * releaseTime
        push_cast
        ring
    have hlead (j : Fin 2) (hj : j ≠ winner) :=
      release_lead eps winner a ha hzero j hj H m (by omega) hm hprev
    apply (native_event_iff (S.search m) winner).mpr
    refine ⟨hrel.le,hm,?_,?_,?_,?_⟩
    · rw [guard_eq_x]
      exact (x_bounds eps winner a ha winner (mul_nonneg (Nat.cast_nonneg m) releaseTime_pos.le)).1
    · intro s hs hslt
      rw [hrel] at hs
      exact False.elim ((not_lt_of_ge hs) hslt)
    · intro j _
      rw [score_eq_x,score_eq_x]
      by_cases hj : j = winner
      · subst j
        exact le_rfl
      · linarith [hlead j hj]
    · intro j _ he
      by_cases hj : j = winner
      · subst j
        exact le_rfl
      · rw [score_eq_x,score_eq_x] at he
        linarith [hlead j hj]

theorem focus_record (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    (hzero : a = 0 → winner = 0) (H : ℝ≥0) (m : ℕ) :
    (((R eps winner a).native H true).search m).event =
      if (m : ℝ) * releaseTime ≤ H then some ((m : ℝ) * releaseTime, winner) else none :=
  native_schedule_fixed_record ((R eps winner a).native H true) H.coe_nonneg winner
    (focus_held eps winner a ha hzero H) m

theorem pulse_held (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    (hzero : a = 0 → winner = 0) {t : ℝ} (ht : 0 ≤ t) (i : Fin 2) :
    (R eps winner a).pulse t i = if i = winner then 1 else 0 := by
  let H : ℝ≥0 := ⟨t+releaseTime,by linarith [releaseTime_pos]⟩
  let S := (R eps winner a).native H true
  let m := ⌊t/releaseTime⌋₊+1
  have hf : (⌊t/releaseTime⌋₊:ℝ) * releaseTime ≤ t := by
    have hh := mul_le_mul_of_nonneg_right
      (Nat.floor_le (div_nonneg ht releaseTime_pos.le)) releaseTime_pos.le
    have he : t/releaseTime*releaseTime=t := div_mul_cancel₀ t (ne_of_gt releaseTime_pos)
    linarith
  have htm : t < (m : ℝ) * releaseTime := by
    have hh := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (t/releaseTime))
      releaseTime_pos
    dsimp [m]
    push_cast
    have he : t/releaseTime*releaseTime=t := div_mul_cancel₀ t (ne_of_gt releaseTime_pos)
    linarith
  have hprev : ∀ k < m, (S.search k).event = some ((k : ℝ) * releaseTime, winner) := by
    intro k hk
    apply focus_held eps winner a ha hzero H k
    have hkm : k ≤ ⌊t/releaseTime⌋₊ := by dsimp [m] at hk; omega
    have hh := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hkm : (k : ℝ) ≤ ⌊t/releaseTime⌋₊) releaseTime_pos.le
    change (k : ℝ) * releaseTime ≤ t+releaseTime
    linarith [releaseTime_pos]
  rw [physicalGlobal_native_focus_field (R eps winner a) H t
    ⟨ht,by change t ≤ t+releaseTime; linarith [releaseTime_pos]⟩]
  have hh := congrFun (native_schedule_held_pulse S winner hprev ht htm) i
  simpa only [heldMode,Option.some.injEq,eq_comm] using hh

end
end MindFormal.A695LearningValue.Large
