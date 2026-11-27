import Mathlib.Data.Finset.Max
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CompanionSharedEvidence
noncomputable section
open scoped BigOperators
universe u v

structure FiniteCoverage (Z : Type u) (U : Type v) [Fintype Z] where
  allowed : Z → Finset U
  hit : Z → Bool
  kernel : U → Z → Z → ℝ
  nonnegative : ∀ u z z', 0 ≤ kernel u z z'
  stochastic : ∀ u z, ∑ z', kernel u z z' = 1

namespace FiniteCoverage
variable {Z : Type u} {U : Type v} [Fintype Z]
attribute [local instance] Classical.propDecidable
attribute [local instance] Classical.decEq

def commands (M : FiniteCoverage Z U) (z : Z) : Finset (Option U) :=
  insert none ((M.allowed z).image some)

def average (M : FiniteCoverage Z U) (z : Z) (v : Z → ℝ) : Option U → ℝ
  | none => 0
  | some u => ∑ z', M.kernel u z z'*v z'

def choices (M : FiniteCoverage Z U) (z : Z) (v : Z → ℝ) : Finset ℝ :=
  (M.commands z).image (M.average z v)

theorem choices_nonempty (M : FiniteCoverage Z U) (z : Z) (v : Z → ℝ) :
    (M.choices z v).Nonempty := by
  exact Finset.Nonempty.image ⟨none,Finset.mem_insert_self _ _⟩ _

def value (M : FiniteCoverage Z U) : ℕ → Z → ℝ
  | 0,z => if M.hit z then 1 else 0
  | n+1,z => if M.hit z then 1 else
      (M.choices z (M.value n)).max' (M.choices_nonempty z (M.value n))

def Plan (Z : Type u) (U : Type v) : ℕ → Type (max u v)
  | 0 => PUnit
  | n+1 => Option U × (Z → Plan Z U n)

def stop : (n : ℕ) → Plan Z U n
  | 0 => PUnit.unit
  | n+1 => (none,fun _ ↦ stop n)

def valid (M : FiniteCoverage Z U) : (n : ℕ) → Z → Plan Z U n → Prop
  | 0,_,_ => True
  | n+1,z,p => p.1 ∈ M.commands z ∧ ∀ z', M.valid n z' (p.2 z')

def evaluate (M : FiniteCoverage Z U) : (n : ℕ) → Z → Plan Z U n → ℝ
  | 0,z,_ => if M.hit z then 1 else 0
  | n+1,z,p => if M.hit z then 1 else
      M.average z (fun z' ↦ M.evaluate n z' (p.2 z')) p.1

theorem stop_valid (M : FiniteCoverage Z U) (n : ℕ) (z : Z) :
    M.valid n z (stop n) := by
  induction n generalizing z with
  | zero => trivial
  | succ n ih => exact ⟨Finset.mem_insert_self _ _,ih⟩

theorem average_bounds (M : FiniteCoverage Z U) (z : Z) (v : Z → ℝ)
    (bounds : ∀ z', 0 ≤ v z' ∧ v z' ≤ 1) (u : Option U) :
    0 ≤ M.average z v u ∧ M.average z v u ≤ 1 := by
  cases u with
  | none => simp [average]
  | some u =>
    constructor
    · exact Finset.sum_nonneg (fun z' _ ↦ mul_nonneg (M.nonnegative u z z') (bounds z').1)
    · calc
        ∑ z', M.kernel u z z'*v z' ≤ ∑ z', M.kernel u z z'*1 :=
          Finset.sum_le_sum (fun z' _ ↦ mul_le_mul_of_nonneg_left (bounds z').2
            (M.nonnegative u z z'))
        _ = 1 := by simpa only [mul_one] using M.stochastic u z

theorem average_mono (M : FiniteCoverage Z U) (z : Z) {v w : Z → ℝ}
    (le : ∀ z', v z' ≤ w z') (u : Option U) : M.average z v u ≤ M.average z w u := by
  cases u with
  | none => exact le_rfl
  | some u => exact Finset.sum_le_sum fun z' _ ↦
      mul_le_mul_of_nonneg_left (le z') (M.nonnegative u z z')

/-- The finite Bellman table bounds every contingent plan, and a valid
plan attains it. Stopping is allowed because the horizon is 'within n'
steps. No command prescribes a private focus or overrides a native act. -/
theorem bellman (M : FiniteCoverage Z U) (n : ℕ) :
    (∀ z, 0 ≤ M.value n z ∧ M.value n z ≤ 1) ∧
    (∀ z p, M.valid n z p → M.evaluate n z p ≤ M.value n z) ∧
    (∀ z, ∃ p, M.valid n z p ∧ M.evaluate n z p = M.value n z) := by
  induction n with
  | zero =>
    refine ⟨?_,fun _ _ _ ↦ le_rfl,fun _ ↦ ⟨PUnit.unit,True.intro,rfl⟩⟩
    intro z
    simp only [value]
    split_ifs <;> norm_num
  | succ n ih =>
    have bounds (z : Z) : 0 ≤ M.value (n+1) z ∧ M.value (n+1) z ≤ 1 := by
      simp only [value]
      split_ifs with hit
      · norm_num
      · obtain ⟨u,hu,he⟩ := Finset.mem_image.mp
          ((M.choices z (M.value n)).max'_mem (M.choices_nonempty z (M.value n)))
        rw [← he]
        exact M.average_bounds z _ ih.1 u
    refine ⟨bounds,?_,?_⟩
    · intro z p hp
      simp only [evaluate,value]
      split_ifs with hit
      · exact le_rfl
      · exact (M.average_mono z (fun z' ↦ ih.2.1 z' (p.2 z') (hp.2 z')) p.1).trans
          (Finset.le_max' _ _ (Finset.mem_image.mpr ⟨p.1,hp.1,rfl⟩))
    · intro z
      choose child hvalid hvalue using ih.2.2
      obtain ⟨u,hu,he⟩ := Finset.mem_image.mp
        ((M.choices z (M.value n)).max'_mem (M.choices_nonempty z (M.value n)))
      refine ⟨(u,child),⟨hu,hvalid⟩,?_⟩
      simp only [evaluate,value,hvalue]
      split_ifs <;> first | rfl | exact he

theorem evaluate_bounds (M : FiniteCoverage Z U) (n : ℕ) (z : Z) (p : Plan Z U n) :
    0 ≤ M.evaluate n z p ∧ M.evaluate n z p ≤ 1 := by
  induction n generalizing z with
  | zero => simp only [evaluate]; split_ifs <;> norm_num
  | succ n ih =>
    simp only [evaluate]
    split_ifs
    · norm_num
    · exact M.average_bounds z _ (fun z' ↦ ih z' (p.2 z')) p.1

end FiniteCoverage
end
end MindFormal.CompanionSharedEvidence
