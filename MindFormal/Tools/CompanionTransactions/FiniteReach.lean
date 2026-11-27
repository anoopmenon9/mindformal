import MindFormal.Tools.CompanionTransactions.FiniteMarkov

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open Set Function
open scoped ENNReal

def graphStep {Q : Type*} [Fintype Q] [DecidableEq Q]
    (edge : Q → Q → Prop) [DecidableRel edge] (S : Finset Q) : Finset Q :=
  S ∪ Finset.univ.filter (fun y => ∃ x ∈ S, edge x y)

theorem graphStep_mono {Q : Type*} [Fintype Q] [DecidableEq Q]
    (edge : Q → Q → Prop) [DecidableRel edge] : Monotone (graphStep edge) := by
  intro S T h x hx
  simp only [graphStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at *
  rcases hx with hx | ⟨y, hy, hxy⟩
  · exact Or.inl (h hx)
  · exact Or.inr ⟨y, h hy, hxy⟩

theorem supportPath_append {Q : Type*} (P : Q → Q → ℝ≥0∞)
    {n m : ℕ} {x y z : Q} (h : supportPath P n x y) (k : supportPath P m y z) :
    supportPath P (n+m) x z := by
  induction n generalizing x with
  | zero => simpa only [Nat.zero_add, (show x = y from h)] using k
  | succ n ih =>
    obtain ⟨w, hw, hpath⟩ := h
    rw [Nat.succ_add]
    exact ⟨w, hw, ih hpath⟩

theorem supportPath_last {Q : Type*} (P : Q → Q → ℝ≥0∞)
    {n : ℕ} {x y : Q} (h : supportPath P (n + 1) x y) :
    ∃ z, supportPath P n x z ∧ 0 < P z y := by
  induction n generalizing x with
  | zero =>
    obtain ⟨z, he, heq⟩ := h
    exact ⟨x, rfl, (show z = y from heq) ▸ he⟩
  | succ n ih =>
    obtain ⟨w, hw, ht⟩ := h
    obtain ⟨z, hz, hzy⟩ := ih ht
    exact ⟨z, ⟨w, hw, hz⟩, hzy⟩

theorem graphStep_orbit {Q : Type*} [Fintype Q] [DecidableEq Q]
    (P : Q → Q → ℝ≥0∞) [DecidableRel (fun x y => 0 < P x y)]
    (S : Finset Q) (n : ℕ) (y : Q) :
    y ∈ (graphStep (fun x y => 0 < P x y))^[n] S ↔
      ∃ x ∈ S, ∃ k ≤ n, supportPath P k x y := by
  induction n generalizing y with
  | zero => simp [supportPath]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [graphStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (hy | ⟨z, hz, hzy⟩)
      · obtain ⟨x, hx, k, hk, hpath⟩ := (ih y).mp hy
        exact ⟨x, hx, k, hk.trans (Nat.le_succ n), hpath⟩
      · obtain ⟨x, hx, k, hk, hpath⟩ := (ih z).mp hz
        exact ⟨x, hx, k+1, Nat.succ_le_succ hk,
          supportPath_append P hpath (show supportPath P 1 z y from ⟨y, hzy, rfl⟩)⟩
    · rintro ⟨x, hx, k, hk, hpath⟩
      by_cases hkn : k ≤ n
      · exact Or.inl ((ih y).mpr ⟨x, hx, k, hkn, hpath⟩)
      · have hke : k = n+1 := by omega
        subst k
        obtain ⟨z, hz, hzy⟩ := supportPath_last P hpath
        exact Or.inr ⟨z, (ih z).mpr ⟨x, hx, n, le_rfl, hz⟩, hzy⟩

/-- An executable finite graph search. The generous bound is the number
of subsets, so it also follows directly from the proved orbit certificate. -/
def graphDecision {Q : Type*} [Fintype Q] [DecidableEq Q]
    (edge : Q → Q → Prop) [DecidableRel edge] (S A : Finset Q) : Bool :=
  orbitDecision (graphStep edge) {T | ∃ y ∈ T, y ∈ A} S

theorem graphDecision_correct {Q : Type*} [Fintype Q] [DecidableEq Q]
    (P : Q → Q → ℝ≥0∞) [DecidableRel (fun x y => 0 < P x y)] (S A : Finset Q) :
    graphDecision (fun x y => 0 < P x y) S A = true ↔
      ∃ x ∈ S, ∃ y ∈ A, ∃ n, supportPath P n x y := by
  rw [graphDecision, orbitDecision_correct]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, y, hy, ha⟩
    obtain ⟨x, hx, k, _, hk⟩ := (graphStep_orbit P S n y).mp hy
    exact ⟨x, hx, y, ha, k, hk⟩
  · rintro ⟨x, hx, y, hy, n, hn⟩
    exact ⟨n, y, (graphStep_orbit P S n y).mpr ⟨x, hx, n, le_rfl, hn⟩, hy⟩

end
end MindFormal.CompanionTransactions
