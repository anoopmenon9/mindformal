import MindFormal.Tools.A617Judgment.EpisodeBalance
set_option linter.style.header false

/-! Actual additional episode types make balanced exposure nonempty,
including zero conditional frequencies. For n alternatives use ZMod n. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Finset
open scoped BigOperators
variable {G : Type*} [AddCommGroup G] [Fintype G]

def cyclicTable (p : G → ℝ) (hp : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : Table G G where
  π := fun _ ↦ 1/(Fintype.card G : ℝ)
  P := fun e h ↦ p (h-e)
  a := a
  b := b
  π_pos := fun _ ↦ by positivity
  π_sum := by simp
  P_nonneg := fun e h ↦ hp (h-e)
  P_sum := fun e ↦ ((Equiv.subRight e).sum_comp p).trans hpsum
  a_pos := ha
  b_pos := hb
  coverage := by
    intro h
    have hs : (∑ e, p (h-e)) = 1 := by
      have he : Function.Involutive (fun e : G ↦ h-e) := by intro e; simp
      exact (Fintype.sum_bijective _ he.bijective _ _ (fun _ ↦ rfl)).trans hpsum
    rw [← Finset.mul_sum,hs,mul_one]
    positivity

theorem cyclicTable_balanced (p : G → ℝ) (hp : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (cyclicTable p hp hpsum a b ha hb).Balanced := by
  classical
  refine ⟨fun _ ↦ rfl,?_⟩
  intro h
  change (∑ e, (1/(Fintype.card G : ℝ))*p (h-e)) = 1/(Fintype.card G : ℝ)
  have hs : (∑ e, p (h-e)) = 1 := by
    have he : Function.Involutive (fun e : G ↦ h-e) := by intro e; simp
    exact (Fintype.sum_bijective _ he.bijective _ _ (fun _ ↦ rfl)).trans hpsum
  rw [← Finset.mul_sum,hs,mul_one]

theorem cyclicTable_query_zero (p : G → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hpsum : ∑ i, p i = 1) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (i : G) :
    (cyclicTable p hp hpsum a b ha hb).P 0 i = p i := by simp [cyclicTable]

end
end MindFormal.A617Judgment.Episodes
