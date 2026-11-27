import MindFormal.Tools.CompanionTransactions.MarketMath
import Mathlib.Dynamics.PeriodicPts.Defs

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open Set Function

/-- Following an autonomous finite orbit needs at most the cardinality
of its state space to find its first accepting state. -/
theorem finite_orbit_hit {Q : Type*} [Fintype Q] (f : Q → Q) (accept : Set Q) (x : Q) :
    (∃ n : ℕ, f^[n] x ∈ accept) ↔
      ∃ n < Fintype.card Q, f^[n] x ∈ accept := by
  classical
  constructor
  · intro h
    let n := Nat.find h
    have hn : f^[n] x ∈ accept := Nat.find_spec h
    have hmin : ∀ k < n, f^[k] x ∉ accept := fun k hk ↦ Nat.find_min h hk
    have inject : Injective (fun i : Fin (n + 1) ↦ f^[i.val] x) := by
      intro i j hij
      have not_lt (i j : Fin (n + 1)) (he : f^[i.val] x = f^[j.val] x)
          (hlt : i.val < j.val) : False := by
        have hj : j.val ≤ n := by omega
        have hstep := congrArg (f^[n - j.val]) he
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
          Nat.sub_add_cancel hj] at hstep
        exact hmin (n - j.val + i.val) (by omega) (hstep ▸ hn)
      apply Fin.ext
      exact le_antisymm (le_of_not_gt (not_lt j i hij.symm))
        (le_of_not_gt (not_lt i j hij))
    have hcard := Fintype.card_le_of_injective _ inject
    simp only [Fintype.card_fin] at hcard
    exact ⟨n, by omega, hn⟩
  · rintro ⟨n, _, hn⟩
    exact ⟨n, hn⟩

/-- Before accepting or repeating, all visited states are distinct.
The finite Boolean procedure is the actual bounded orbit search. -/
def orbitDecision {Q : Type*} [Fintype Q] (f : Q → Q) (accept : Set Q)
    [DecidablePred (· ∈ accept)] (x : Q) : Bool :=
  decide (∃ n : Fin (Fintype.card Q), f^[n.val] x ∈ accept)

theorem orbitDecision_correct {Q : Type*} [Fintype Q]
    (f : Q → Q) (accept : Set Q) [DecidablePred (· ∈ accept)] (x : Q) :
    orbitDecision f accept x = true ↔ ∃ n : ℕ, f^[n] x ∈ accept := by
  rw [finite_orbit_hit f accept x]
  simp only [orbitDecision, decide_eq_true_eq]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n.val, n.isLt, hn⟩
  · rintro ⟨n, hn, ha⟩
    exact ⟨⟨n, hn⟩, ha⟩

/-- A certified quotient projects ALL complete histories and intertwines
their actual deterministic evolution with one fixed finite map. Acceptance
is retained by the quotient; autonomy is not inferred from a price label. -/
structure DeterministicCertificate (History Q : Type*) (advance : History → History)
    (accept : Set History) where
  read : History → Q
  step : Q → Q
  marked : Set Q
  decidableMarked : DecidablePred (· ∈ marked)
  closed : ∀ h, read (advance h) = step (read h)
  retains : ∀ h, h ∈ accept ↔ read h ∈ marked

instance {H Q : Type*} {advance : H → H} {accept : Set H}
    (C : DeterministicCertificate H Q advance accept) : DecidablePred (· ∈ C.marked) :=
  C.decidableMarked

theorem DeterministicCertificate.iterate {H Q : Type*} {advance : H → H} {accept : Set H}
    (C : DeterministicCertificate H Q advance accept) (n : ℕ) (h : H) :
    C.read (advance^[n] h) = C.step^[n] (C.read h) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', C.closed, ih, Function.iterate_succ_apply']

theorem DeterministicCertificate.decides {H Q : Type*} [Fintype Q]
    {advance : H → H} {accept : Set H}
    (C : DeterministicCertificate H Q advance accept) (h : H) :
    (orbitDecision C.step C.marked (C.read h) = true ↔
      ∃ n : ℕ, advance^[n] h ∈ accept) ∧
    ((∃ n : ℕ, advance^[n] h ∈ accept) ↔
      ∃ n < Fintype.card Q, advance^[n] h ∈ accept) := by
  have he : ∀ n, advance^[n] h ∈ accept ↔ C.step^[n] (C.read h) ∈ C.marked := by
    intro n
    rw [C.retains, C.iterate]
  constructor
  · rw [orbitDecision_correct]
    exact exists_congr fun n ↦ (he n).symm
  · simp_rw [he]
    exact finite_orbit_hit C.step C.marked (C.read h)

end
end MindFormal.CompanionTransactions
