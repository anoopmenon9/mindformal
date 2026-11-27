import MindFormal.Example.A705SupportChoices.FiveEvent

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.16.9: the members' moving parts and own original sources, and §3's three prepared
profiles: three seeds (FM1.3: receivers `1/2`, seeds `1`, every free act new), one seed
(seed `-2`, the others `-5/2`, every free act old), two seeds (seeds `-1/2`, receivers `-1`,
every free act old). -/

namespace MindFormal.A705SupportChoices
noncomputable section
open Set
open scoped BigOperators

theorem five_amp (a : Fin 5) (e : ℝ) (z : InstanceArguments 3 2 Unit Unit) (c : CoordinateIndex (Fin 3) 2 Unit Unit)
    (j : Fin 90) : (fiveMind a e).amplitude z c j = e * ((fiveLoading a c j : ℚ) : ℝ) := rfl

theorem fiveLoading_binary (a : Fin 5) (c : CoordinateIndex (Fin 3) 2 Unit Unit) (j : Fin 90) :
    fiveLoading a c j = 0 ∨ fiveLoading a c j = 1 := by
  unfold fiveLoading
  split
  · split_ifs <;> simp
  · simp

theorem fiveLoading_own (a : Fin 5) (c : CoordinateIndex (Fin 3) 2 Unit Unit)
    (hc : ∀ i l, c ≠ .inr (.inr (.inr (i, l)))) : ∃ j, fiveLoading a c j = 1 := by
  rcases h : fiveSource c with _ | s
  · exfalso
    rcases c with ⟨i, j⟩ | i | ⟨i, b, t⟩ | ⟨i, l⟩ <;> simp [fiveSource] at h
    exact hc i l rfl
  · refine ⟨⟨s.val + 18 * a.val, by omega⟩, ?_⟩
    simp [fiveLoading, h]

theorem fiveSource_inj : ∀ c c' : CoordinateIndex (Fin 3) 2 Unit Unit,
    fiveSource c = fiveSource c' → fiveSource c ≠ none → c = c' := by decide

theorem fiveSource_injective (c c' : CoordinateIndex (Fin 3) 2 Unit Unit) (s : Fin 18)
    (h : fiveSource c = some s) (h' : fiveSource c' = some s) : c = c' :=
  fiveSource_inj c c' (h.trans h'.symm) (by rw [h]; simp)

theorem fiveLoading_distinct (a a' : Fin 5) (c c' : CoordinateIndex (Fin 3) 2 Unit Unit) (j : Fin 90)
    (h : fiveLoading a c j ≠ 0) (h' : fiveLoading a' c' j ≠ 0) : a = a' ∧ c = c' := by
  unfold fiveLoading at h h'
  rcases hs : fiveSource c with _ | s <;> rcases hs' : fiveSource c' with _ | s' <;> rw [hs] at h <;>
    rw [hs'] at h' <;> simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h h'
  · simp at h
  · simp at h
  · simp at h'
  · have hs18 := s.isLt
    have hs18' := s'.isLt
    have ha : a = a' := by
      apply Fin.ext
      omega
    subst ha
    have hss : s = s' := Fin.ext (by omega)
    subst hss
    exact ⟨rfl, fiveSource_injective c c' s hs hs'⟩

theorem five_eta (a : Fin 5) (e : ℝ) : (fiveMind a e).η 0 = 221 / 5000 ∧ (fiveMind a e).η 1 = 1 / 10 := by
  constructor
  · change (((if (0 : Fin 2) = 0 then eta0 else 1 / 10 : ℚ)) : ℝ) = _; simp [eta0]
  · change (((if (1 : Fin 2) = 0 then eta0 else 1 / 10 : ℚ)) : ℝ) = _; simp

theorem five_drive_value {u : ℝ} (hu : 0 < u) (q : ℝ) :
    fiveDrive u q 0 < fiveDrive u q (fun _ _ ↦ 1) := by
  unfold fiveDrive
  simp only [Pi.zero_apply, Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton]
  norm_num
  positivity

/-- §3's prepared profiles: the first three, two or one minds seeded. -/
def seedsOf (m : ℕ) : Fin 5 → Bool := fun j ↦ decide (j.val < m)

theorem kOf_seeds1 : ∀ a : Fin 5, kOf (seedsOf 1) a = if a.val < 1 then 0 else 1 := by decide
theorem kOf_seeds2 : ∀ a : Fin 5, kOf (seedsOf 2) a = if a.val < 2 then 1 else 2 := by decide
theorem kOf_seeds3 : ∀ a : Fin 5, kOf (seedsOf 3) a = if a.val < 3 then 2 else 3 := by decide

theorem example_values (m : ℕ) (hm : m = 1 ∨ m = 2 ∨ m = 3) (a : Fin 5) :
    retained (1 / 2) 1 (contrast (fun _ _ ↦ 1) (fun _ ↦ 0) (Finset.univ.filter fun j ↦ seedsOf m j = true) a)
      (if seedsOf m a then 4 else -4) 2 =
    (if m = 3 then (if a.val < 3 then 1 else 1 / 2) else if m = 1 then (if a.val < 1 then -2 else -5 / 2)
      else (if a.val < 2 then -1 / 2 else -1)) := by
  rw [← refOf_retained]
  rcases hm with rfl | rfl | rfl
  · rw [kOf_seeds1]; fin_cases a <;> norm_num [refOf, seedsOf]
  · rw [kOf_seeds2]; fin_cases a <;> norm_num [refOf, seedsOf]
  · rw [kOf_seeds3]; fin_cases a <;> norm_num [refOf, seedsOf]

theorem example_free (m : ℕ) (hm : m = 1 ∨ m = 2 ∨ m = 3) (a : Fin 5) :
    freeAct (seedsOf m) a = if m = 3 then 1 else 0 := by
  unfold freeAct
  rw [example_values m hm a]
  rcases hm with rfl | rfl | rfl <;> fin_cases a <;> norm_num

end
end MindFormal.A705SupportChoices
