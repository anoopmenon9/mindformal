import MindFormal.Example.A695LearningValue.NeutralFocusPrefix

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Neutral
noncomputable section
open Set MeasureTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Every release selects the same native maximum. The strict lead is
derived from the earlier endogenous pulses and the full pool and writers. -/
theorem focus_held (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    (hzero : a = 0 → winner = 0) (H : ℝ≥0) :
    ∀ m : ℕ, (m : ℝ) * 3 ≤ H →
      (((R eps winner a).native H true).search m).event = some ((m : ℝ) * 3, winner) := by
  let S := (R eps winner a).native H true
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hm0 : m = 0
    · subst m
      simpa only [Nat.cast_zero,zero_mul] using first_focus eps winner a hzero H
    have hprev : ∀ k < m, (S.search k).event = some ((k : ℝ) * 3, winner) := by
      intro k hk
      exact ih k hk ((mul_le_mul_of_nonneg_right
        (by exact_mod_cast hk.le : (k : ℝ) ≤ m) (by norm_num : (0:ℝ) ≤ 3)).trans hm)
    have hrel : S.release m = (m : ℝ) * 3 := by
      cases m with
      | zero => contradiction
      | succ k =>
        rw [S.next_release k _ _ (hprev k (Nat.lt_succ_self k))]
        change (k : ℝ) * 3+3 = ((k+1:ℕ):ℝ) * 3
        push_cast
        ring
    have hlead (j : Fin 2) (hj : j ≠ winner) :=
      release_lead eps winner a ha j hj H m (by omega) hm hprev
    apply (native_event_iff (S.search m) winner).mpr
    refine ⟨hrel.le,hm,?_,?_,?_,?_⟩
    · rw [guard_eq_x]
      exact (x_bounds eps winner a ha winner (by positivity)).1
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
      if (m : ℝ) * 3 ≤ H then some ((m : ℝ) * 3, winner) else none :=
  native_schedule_fixed_record ((R eps winner a).native H true) H.coe_nonneg winner
    (focus_held eps winner a ha hzero H) m

theorem pulse_held (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    (hzero : a = 0 → winner = 0) {t : ℝ} (ht : 0 ≤ t) (i : Fin 2) :
    (R eps winner a).pulse t i = if i = winner then 1 else 0 := by
  let H : ℝ≥0 := ⟨t+3,by linarith⟩
  let S := (R eps winner a).native H true
  let m := ⌊t/3⌋₊+1
  have hf : (⌊t/3⌋₊:ℝ) * 3 ≤ t := by
    have hh := mul_le_mul_of_nonneg_right
      (Nat.floor_le (show 0 ≤ t/3 by positivity)) (by norm_num : (0:ℝ) ≤ 3)
    nlinarith
  have htm : t < (m : ℝ) * 3 := by
    have hh := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (t/3))
      (by norm_num : (0:ℝ) < 3)
    dsimp [m]
    push_cast
    nlinarith
  have hprev : ∀ k < m, (S.search k).event = some ((k : ℝ) * 3, winner) := by
    intro k hk
    apply focus_held eps winner a ha hzero H k
    have hkm : k ≤ ⌊t/3⌋₊ := by dsimp [m] at hk; omega
    have hh := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hkm : (k : ℝ) ≤ ⌊t/3⌋₊) (by norm_num : (0:ℝ) ≤ 3)
    change (k : ℝ) * 3 ≤ t+3
    linarith
  rw [physicalGlobal_native_focus_field (R eps winner a) H t ⟨ht,by change t ≤ t+3; linarith⟩]
  have hh := congrFun (native_schedule_held_pulse S winner hprev ht htm) i
  simpa only [heldMode,Option.some.injEq,eq_comm] using hh

end
end MindFormal.A695LearningValue.Neutral
