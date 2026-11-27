import MindFormal.Run.A630TwoRaces.Coefficients
import MindFormal.Run.A630TwoRaces.NativePaths
import MindFormal.Run.NativeHeldFocus
set_option linter.style.header false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set
attribute [local instance] Classical.propDecidable

/-- The entire native record compatible with a constant mode. Qualified
outputs still act at every eligible release, using their own pause. -/
def persistentSelection {N : ℕ} {g f : Fin N → ℝ} {H p : ℝ}
    (S : NativeSchedule (fun _ ↦ g) (fun _ ↦ f) H p) (e : Option (Fin N)) : Prop :=
  match e with
  | none => ∀ m, (S.search m).event = none
  | some i => ∀ m : ℕ, (m : ℝ) * p ≤ H → (S.search m).event = some ((m : ℝ) * p, i)

def selectedConstant {N : ℕ} (g f : Fin N → ℝ) (e : Option (Fin N)) : Prop :=
  match e with
  | none => ∀ i, g i < 0
  | some i => 0 ≤ g i ∧ (∀ j, 0 ≤ g j → f j ≤ f i) ∧
      (∀ j, 0 ≤ g j → f j = f i → i ≤ j)

theorem constant_schedule_selection {N : ℕ} {g f : Fin N → ℝ} {H p : ℝ}
    (S : NativeSchedule (fun _ ↦ g) (fun _ ↦ f) H p) (hH : 0 ≤ H)
    (e : Option (Fin N)) : persistentSelection S e ↔ selectedConstant g f e := by
  cases e with
  | none =>
    constructor
    · intro h i
      exact (S.search 0).deferred (h 0) 0 ⟨S.initial_release.le, hH⟩ i
    · intro h
      exact native_schedule_quiet S fun _ _ _ ↦ h
  | some i =>
    constructor
    · intro h
      have he : (S.search 0).event = some (0, i) := by
        simpa only [Nat.cast_zero, zero_mul] using h 0 (by simpa using hH)
      exact ⟨(S.search 0).attained 0 i he |>.2.2,
        (S.search 0).maximal 0 i he, (S.search 0).priority 0 i he⟩
    · rintro ⟨hi, hm, hp⟩ m
      induction m with
      | zero =>
        intro h
        apply (native_event_iff (S.search 0) i).mpr
        exact ⟨by rw [S.initial_release]; simp, h, hi,
          fun _ hs ht _ ↦ by
            simp only [S.initial_release, Nat.cast_zero, zero_mul] at hs ht
            linarith, hm, hp⟩
      | succ m ih =>
        intro h
        have hmH : (m : ℝ) * p ≤ H :=
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m)
            S.positive_pause.le).trans h
        have hr : S.release (m + 1) = ((m + 1 : ℕ) : ℝ) * p := by
          rw [S.next_release m _ _ (ih hmH)]
          push_cast
          ring
        apply (native_event_iff (S.search (m + 1)) i).mpr
        exact ⟨hr.le, h, hi, fun _ hs ht _ ↦ (not_lt_of_ge (hr ▸ hs) ht).elim, hm, hp⟩

def modeBalance {N n : ℕ} {T Λ : Type*} (R : PhysicalNativeReads N n T)
    (s : PhysicalState N n T Λ) (e : Option (Fin N)) : Prop :=
  match e with
  | none => ∀ i, mindActivity s.val i < R.awarenessBar ∨
      R.attention (physicalReadState i s) < R.attentionBar
  | some i => R.awarenessBar ≤ mindActivity s.val i ∧
      R.attentionBar ≤ R.attention (physicalReadState i s) ∧
      (∀ j, R.awarenessBar ≤ mindActivity s.val j →
        R.attentionBar ≤ R.attention (physicalReadState j s) →
          R.attention (physicalReadState j s) ≤ R.attention (physicalReadState i s)) ∧
      (∀ j, R.awarenessBar ≤ mindActivity s.val j →
        R.attentionBar ≤ R.attention (physicalReadState j s) →
        R.attention (physicalReadState j s) = R.attention (physicalReadState i s) → i ≤ j)

theorem modeBalance_iff {N n : ℕ} {T Λ : Type*} (R : PhysicalNativeReads N n T)
    (s : PhysicalState N n T Λ) (e : Option (Fin N)) :
    selectedConstant (R.guards true s) (R.scores true s) e ↔ modeBalance R s e := by
  cases e with
  | none => simp [selectedConstant, modeBalance, PhysicalNativeReads.guards, min_lt_iff]
  | some i =>
    simp only [selectedConstant, modeBalance, PhysicalNativeReads.scores]
    simp only [(guard_qualification R s _).1]
    aesop

theorem persistentSelection_pulse {N : ℕ} {g f : Fin N → ℝ} {H p : ℝ}
    (S : NativeSchedule (fun _ ↦ g) (fun _ ↦ f) H p) (e : Option (Fin N))
    (h : persistentSelection S e) {t : ℝ} (ht : t ∈ Icc 0 H) :
    nativeFocusPulse S t = heldMode e := by
  cases e with
  | none => exact native_schedule_quiet_pulse S h t
  | some i =>
    let k := ⌊t / p⌋₊
    have hkt : (k : ℝ) * p ≤ t := by
      have hh := mul_le_mul_of_nonneg_right
        (Nat.floor_le (div_nonneg ht.1 S.positive_pause.le)) S.positive_pause.le
      simpa only [div_mul_cancel₀ _ S.positive_pause.ne'] using hh
    have htk : t < ((k + 1 : ℕ) : ℝ) * p := by
      have hh := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (t / p)) S.positive_pause
      simpa only [div_mul_cancel₀ _ S.positive_pause.ne', Nat.cast_add, Nat.cast_one] using hh
    apply native_schedule_held_pulse S i (m := k + 1) ?_ ht.1 htk
    intro l hl
    exact h l ((mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_of_lt_succ hl) S.positive_pause.le).trans (hkt.trans ht.2))

end
end MindFormal.A630TwoRaces
