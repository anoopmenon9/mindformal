import MindFormal.Tools.CompanionTransactions.MarkovLaws
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.Fintype.Lattice
import Mathlib.Order.Minimal

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open Set Function
open scoped ENNReal
attribute [local instance] Classical.propDecidable

variable {Q : Type*} [Fintype Q]

def finiteStep (P : Q → Q → ℝ≥0∞) (f : Q → ℝ≥0∞) (x : Q) : ℝ≥0∞ :=
  ∑ y, P x y * f y

def SupportClosed (P : Q → Q → ℝ≥0∞) (S : Set Q) : Prop :=
  ∀ x ∈ S, ∀ y, 0 < P x y → y ∈ S

def hitMass (P : Q → Q → ℝ≥0∞) (A : Set Q) (n : ℕ) : Q → ℝ≥0∞ :=
  (finiteStep P)^[n] (A.indicator 1)

def hitLimit (P : Q → Q → ℝ≥0∞) (A : Set Q) (x : Q) : ℝ≥0∞ :=
  ⨆ n, hitMass P A n x

theorem finiteStep_mono (P : Q → Q → ℝ≥0∞) : Monotone (finiteStep P) := by
  intro f g h x
  exact Finset.sum_le_sum (fun y _ ↦ mul_le_mul le_rfl (h y) zero_le zero_le)

theorem finiteStep_one (P : Q → Q → ℝ≥0∞) (stochastic : ∀ x, ∑ y, P x y = 1) :
    finiteStep P 1 = 1 := by
  funext x
  simpa only [finiteStep, Pi.one_apply, mul_one] using stochastic x

theorem hitMass_succ (P : Q → Q → ℝ≥0∞) (A : Set Q) (n : ℕ) :
    hitMass P A (n+1) = finiteStep P (hitMass P A n) :=
  Function.iterate_succ_apply' _ _ _

theorem hitMass_le_one (P : Q → Q → ℝ≥0∞)
    (stochastic : ∀ x, ∑ y, P x y = 1) (A : Set Q) (n : ℕ) :
    hitMass P A n ≤ 1 := by
  induction n with
  | zero => intro x; by_cases hx : x ∈ A <;> simp [hitMass, hx]
  | succ n ih =>
    rw [hitMass_succ, ← finiteStep_one P stochastic]
    exact finiteStep_mono P ih

theorem hitMass_mono (P : Q → Q → ℝ≥0∞)
    (stochastic : ∀ x, ∑ y, P x y = 1) (A : Set Q) (closed : SupportClosed P A)
    (x : Q) : Monotone (fun n ↦ hitMass P A n x) := by
  have hbase : hitMass P A 0 ≤ hitMass P A 1 := by
    intro x
    by_cases hx : x ∈ A
    · change A.indicator 1 x ≤ ∑ y, P x y * A.indicator 1 y
      rw [Set.indicator_of_mem hx]
      change (1 : ℝ≥0∞) ≤ _
      rw [← stochastic x]
      apply Finset.sum_le_sum
      intro y _
      by_cases hy : y ∈ A
      · simp [hy]
      · have hz : P x y = 0 := by
          by_contra hn
          exact hy (closed x hx y (pos_iff_ne_zero.mpr hn))
        simp [hz]
    · simp [hitMass, hx]
  have hs : ∀ n, hitMass P A n ≤ hitMass P A (n+1) := by
    intro n
    induction n with
    | zero => exact hbase
    | succ n ih =>
      simpa only [hitMass_succ] using finiteStep_mono P ih
  exact monotone_nat_of_le_succ (fun n ↦ hs n x)

theorem hitLimit_le_one (P : Q → Q → ℝ≥0∞)
    (stochastic : ∀ x, ∑ y, P x y = 1) (A : Set Q) (x : Q) :
    hitLimit P A x ≤ 1 := iSup_le (fun n ↦ hitMass_le_one P stochastic A n x)

theorem hitLimit_on_accept (P : Q → Q → ℝ≥0∞)
    (stochastic : ∀ x, ∑ y, P x y = 1) (A : Set Q) {x : Q} (hx : x ∈ A) :
    hitLimit P A x = 1 := by
  apply le_antisymm (hitLimit_le_one P stochastic A x)
  calc
    1 = hitMass P A 0 x := by simp [hitMass, hx]
    _ ≤ _ := le_iSup (fun n : ℕ ↦ hitMass P A n x) 0

/-- The finite hitting limit is harmonic on the complete finite quotient.
Monotone finite sums justify the limit; no absorption conclusion is assumed. -/
theorem hitLimit_harmonic (P : Q → Q → ℝ≥0∞)
    (stochastic : ∀ x, ∑ y, P x y = 1) (A : Set Q) (closed : SupportClosed P A)
    (x : Q) : finiteStep P (hitLimit P A) x = hitLimit P A x := by
  calc
    _ = ∑ y, ⨆ n, P x y * hitMass P A n y := by
      simp only [finiteStep, hitLimit, ENNReal.mul_iSup]
    _ = ⨆ n, ∑ y, P x y * hitMass P A n y :=
      ENNReal.finsetSum_iSup_of_monotone (fun y ↦
        fun n m h ↦ mul_le_mul le_rfl (hitMass_mono P stochastic A closed y h)
          zero_le zero_le)
    _ = ⨆ n, hitMass P A (n+1) x := by simp only [hitMass_succ, finiteStep]
    _ = _ := (hitMass_mono P stochastic A closed x).iSup_nat_add 1

theorem hitMass_eq_matrix (P : Q → Q → ℝ≥0∞) (A : Set Q) (n : ℕ) (x : Q) :
    hitMass P A n x = ∑ y ∈ Finset.univ.filter (· ∈ A), markovMass P n x y := by
  classical
  induction n generalizing x with
  | zero => simp [hitMass, markovMass, Set.indicator]
  | succ n ih =>
    rw [hitMass_succ]
    simp only [finiteStep, ih, Finset.mul_sum, markovMass]
    rw [Finset.sum_comm]

theorem hitLimit_zero_of_closed (P : Q → Q → ℝ≥0∞) (A C : Set Q)
    (closed : SupportClosed P C) (disjoint : Disjoint C A) {x : Q} (hx : x ∈ C) :
    hitLimit P A x = 0 := by
  have hn : ∀ n x, x ∈ C → hitMass P A n x = 0 := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have ha : x ∉ A := fun ha ↦ Set.disjoint_left.mp disjoint hx ha
      simp [hitMass, ha]
    | succ n ih =>
      intro x hx
      rw [hitMass_succ]
      apply Finset.sum_eq_zero
      intro y _
      by_cases he : P x y = 0
      · simp [he]
      · rw [ih y (closed x hx y (pos_iff_ne_zero.mpr he)), mul_zero]
  simp [hitLimit, hn _ x hx]

end
end MindFormal.CompanionTransactions
