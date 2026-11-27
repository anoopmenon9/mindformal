import MindFormal.Tools.A595Paper.Scans

set_option linter.style.header false

namespace MindFormal.A595Paper

variable {Q A : Type*}

def mapSegment (f : ℤ → A) (h : ℤ) (n : ℕ) (u : A → A) (z : ℤ) : A :=
  if h ≤ z ∧ z < h + n then u (f z) else f z

@[simp] theorem mapSegment_zero (f : ℤ → A) (h : ℤ) (u : A → A) :
    mapSegment f h 0 u = f := by
  funext z
  simp [mapSegment]

theorem mapSegment_next (f : ℤ → A) (h : ℤ) (n : ℕ) (u : A → A) :
    mapSegment (Function.update f h (u (f h))) (h + 1) n u =
      mapSegment f h (n + 1) u := by
  funext z
  by_cases he : z = h
  · subst z
    simp [mapSegment]
  · have hh : (h + 1 ≤ z ∧ z < h + 1 + n) ↔ (h ≤ z ∧ z < h + (n + 1 : ℕ)) := by
      omega
    simp only [mapSegment, Function.update_of_ne he, hh]

/-- A whole-field restoration is a sequence of single-cell writes and
unit moves. The output function is only the mathematical description of
those updates; it is not a command available to the machine. -/
theorem write_scan (δ : Transition Q A) (f : ℤ → A) (h : ℤ) (q : Q) (n : ℕ)
    (u : A → A)
    (hs : ∀ k < n, δ q (f (h + (k : ℤ))) = some (q, u (f (h + (k : ℤ))), true)) :
    MachineRun δ ⟨⟨f, h⟩, q⟩ n ⟨⟨mapSegment f h n u, h + n⟩, q⟩ := by
  induction n generalizing f h with
  | zero => simpa using MachineRun.nil (δ := δ) (Configuration.mk ⟨f, h⟩ q)
  | succ n ih =>
    have h0 := hs 0 (by omega)
    simp only [Nat.cast_zero, add_zero] at h0
    have ht := ih (Function.update f h (u (f h))) (h + 1) (by
      intro k hk
      have he : h + 1 + (k : ℤ) = h + ((k + 1 : ℕ) : ℤ) := by omega
      rw [he]
      have hn : h + ((k + 1 : ℕ) : ℤ) ≠ h := by omega
      simp only [Function.update_of_ne hn]
      exact hs (k + 1) (by omega))
    rw [mapSegment_next] at ht
    have he : h + 1 + (n : ℤ) = h + ((n + 1 : ℕ) : ℤ) := by omega
    rw [he] at ht
    refine MachineRun.cons (c := ⟨⟨f, h⟩, q⟩) h0 ?_
    simpa only [Configuration.step, direction, Bool.true_eq, ↓reduceIte] using ht

end MindFormal.A595Paper
