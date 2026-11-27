import MindFormal.Tools.A595Paper.ControlCompiler

set_option linter.style.header false

/-! Counted literal tape scans. Scan hypotheses describe the symbols in
the traversed segment and the fixed transition table on those symbols;
they do not supply a successful native command history. -/
namespace MindFormal.A595Paper

variable {Q A : Type*}

theorem MachineRun.append {δ : Transition Q A} {a b c : Configuration Q A} {m n : ℕ}
    (h : MachineRun δ a m b) (k : MachineRun δ b n c) : MachineRun δ a (m + n) c := by
  induction h with
  | nil => simpa using k
  | cons ht hr ih =>
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using MachineRun.cons ht (ih k)

theorem MachineRun.single {δ : Transition Q A} {c : Configuration Q A}
    {q : Q} {s : A} {right : Bool}
    (h : δ c.control (c.tape.cells c.tape.head) = some (q, s, right)) :
    MachineRun δ c 1 (c.step q s right) := .cons h (.nil _)

@[ext] theorem configuration_ext {c d : Configuration Q A}
    (ht : c.tape = d.tape) (hq : c.control = d.control) : c = d := by
  cases c
  cases d
  cases ht
  cases hq
  rfl

theorem step_same_data (f : ℤ → A) (h : ℤ) (p q : Q) (right : Bool) :
    (Configuration.mk ⟨f, h⟩ p).step q (f h) right = ⟨⟨f, h + direction right⟩, q⟩ := by
  simp [Configuration.step, Function.update_eq_self]

/-- Exactly `n` single-square transitions, with no address jump and no
change to the data. The endpoint is the first square not traversed. -/
theorem scan_segment (δ : Transition Q A) (f : ℤ → A) (h : ℤ) (q : Q)
    (right : Bool) (n : ℕ)
    (hs : ∀ k < n, δ q (f (h + (k : ℤ) * direction right)) =
      some (q, f (h + (k : ℤ) * direction right), right)) :
    MachineRun δ ⟨⟨f, h⟩, q⟩ n ⟨⟨f, h + (n : ℤ) * direction right⟩, q⟩ := by
  induction n generalizing h with
  | zero => simpa using MachineRun.nil (δ := δ) (Configuration.mk ⟨f, h⟩ q)
  | succ n ih =>
    have h0 := hs 0 (by omega)
    simp only [Nat.cast_zero, zero_mul, add_zero] at h0
    have ht : MachineRun δ ⟨⟨f, h + direction right⟩, q⟩ n
        ⟨⟨f, h + direction right + (n : ℤ) * direction right⟩, q⟩ := by
      apply ih
      intro k hk
      have he : h + direction right + (k : ℤ) * direction right =
          h + ((k + 1 : ℕ) : ℤ) * direction right := by push_cast; ring
      rw [he]
      exact hs (k + 1) (by omega)
    have he : h + direction right + (n : ℤ) * direction right =
        h + ((n + 1 : ℕ) : ℤ) * direction right := by push_cast; ring
    rw [he] at ht
    refine MachineRun.cons (c := ⟨⟨f, h⟩, q⟩) h0 ?_
    rw [step_same_data]
    exact ht

theorem scan_right (δ : Transition Q A) (f : ℤ → A) (h : ℤ) (q : Q) (n : ℕ)
    (hs : ∀ k < n, δ q (f (h + (k : ℤ))) = some (q, f (h + (k : ℤ)), true)) :
    MachineRun δ ⟨⟨f, h⟩, q⟩ n ⟨⟨f, h + n⟩, q⟩ := by
  simpa [direction] using scan_segment δ f h q true n (by simpa [direction] using hs)

theorem scan_left (δ : Transition Q A) (f : ℤ → A) (h : ℤ) (q : Q) (n : ℕ)
    (hs : ∀ k < n, δ q (f (h - (k : ℤ))) = some (q, f (h - (k : ℤ)), false)) :
    MachineRun δ ⟨⟨f, h⟩, q⟩ n ⟨⟨f, h - n⟩, q⟩ := by
  simpa [direction, sub_eq_add_neg] using
    scan_segment δ f h q false n (by simpa [direction, sub_eq_add_neg] using hs)

/-- Search right for a unique mark and enter the next control on the
square following it. Every intervening square is read by a transition. -/
theorem seek_right_to (δ : Transition Q A) (f : ℤ → A) (mark : A → Bool)
    (q next : Q) (h target : ℤ) (hle : h ≤ target)
    (hu : ∀ z, mark (f z) = true ↔ z = target)
    (ht : ∀ c, δ q c = if mark c then some (next, c, true) else some (q, c, true)) :
    MachineRun δ ⟨⟨f, h⟩, q⟩ ((target - h).toNat + 1)
      ⟨⟨f, target + 1⟩, next⟩ := by
  have hd : ((target - h).toNat : ℤ) = target - h := Int.toNat_of_nonneg (by omega)
  have scan := scan_right δ f h q (target - h).toNat (by
    intro k hk
    rw [ht]
    have hm : mark (f (h + k)) ≠ true := by
      intro heq
      have := (hu _).1 heq
      omega
    simp [hm])
  have he : h + ((target - h).toNat : ℤ) = target := by omega
  rw [he] at scan
  have last : MachineRun δ ⟨⟨f, target⟩, q⟩ 1 ⟨⟨f, target + 1⟩, next⟩ := by
    have hh : δ q (f target) = some (next, f target, true) := by
      rw [ht]
      simp [(hu target).2 rfl]
    have hs := MachineRun.single (c := ⟨⟨f, target⟩, q⟩) hh
    simpa only [step_same_data, direction, Bool.true_eq, ↓reduceIte] using hs
  exact scan.append last

/-- Search left for a unique mark, then step right into its field. -/
theorem seek_left_to (δ : Transition Q A) (f : ℤ → A) (mark : A → Bool)
    (q next : Q) (h target : ℤ) (hle : target ≤ h)
    (hu : ∀ z, mark (f z) = true ↔ z = target)
    (ht : ∀ c, δ q c = if mark c then some (next, c, true) else some (q, c, false)) :
    MachineRun δ ⟨⟨f, h⟩, q⟩ ((h - target).toNat + 1)
      ⟨⟨f, target + 1⟩, next⟩ := by
  have hd : ((h - target).toNat : ℤ) = h - target := Int.toNat_of_nonneg (by omega)
  have scan := scan_left δ f h q (h - target).toNat (by
    intro k hk
    rw [ht]
    have hm : mark (f (h - k)) ≠ true := by
      intro heq
      have := (hu _).1 heq
      omega
    simp [hm])
  have he : h - ((h - target).toNat : ℤ) = target := by omega
  rw [he] at scan
  have last : MachineRun δ ⟨⟨f, target⟩, q⟩ 1 ⟨⟨f, target + 1⟩, next⟩ := by
    have hh : δ q (f target) = some (next, f target, true) := by
      rw [ht]
      simp [(hu target).2 rfl]
    have hs := MachineRun.single (c := ⟨⟨f, target⟩, q⟩) hh
    simpa only [step_same_data, direction, Bool.true_eq, ↓reduceIte] using hs
  exact scan.append last

end MindFormal.A595Paper
