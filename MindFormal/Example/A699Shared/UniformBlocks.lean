import MindFormal.Example.AstraCarried.BlockCalendar
import MindFormal.Example.AstraCarried.GainParameters
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open AstraCarried
open scoped BigOperators
variable {N : ℕ}

/-- A source coholding block at activity 1/5 on a finite group. -/
def groupActivity (S : Finset (Fin N)) (i : Fin N) : ℝ := if i ∈ S then 1/5 else 0

theorem groupActivity_nonnegative (S : Finset (Fin N)) (i : Fin N) :
    0 ≤ groupActivity S i := by unfold groupActivity; split_ifs <;> norm_num

theorem groupActivity_square_sum (S : Finset (Fin N)) :
    (∑ i, groupActivity S i ^ 2) = (S.card : ℝ) / 25 := by
  classical
  simp only [groupActivity, ite_pow, zero_pow (by omega : 2 ≠ 0)]
  rw [Finset.sum_ite_mem]
  simp
  ring

def groupBank (S : Finset (Fin N)) (w : ℝ) : RelationBank N :=
  fun ij ↦ if ij.1 ∈ S ∧ ij.2 ∈ S then w else 0

def groupWeight (S : Finset (Fin N)) (t : ℝ) : ℝ :=
  9 / ((S.card : ℝ) + 45) * (1 - Real.exp (-(((S.card : ℝ) + 45) / 250 * t)))

/-- Full II from the zero bank. The diagonal, source term and both
prediction and binding losses are evaluated, including inactive rows. -/
theorem heldBank_group_zero (P : Parameters) (S : Finset (Fin N)) (t : ℝ) :
    heldBank (P.withGain 1 (by norm_num)) (groupActivity S) 0 t =
      groupBank S (groupWeight S t) := by
  ext ij
  simp only [heldBank, coholdRow, Parameters.withGain, Rat.cast_one, Pi.zero_apply,
    mul_zero, Finset.sum_const_zero, zero_div, groupActivity_square_sum]
  by_cases hi : ij.1 ∈ S <;> by_cases hj : ij.2 ∈ S
  · simp only [groupActivity, groupBank, hi, hj, and_self, ite_true]
    have hd : ((1 - 9/10 : ℝ) * ((S.card : ℝ)/25) + 9/10*(1/5)) =
        ((S.card : ℝ)+45)/250 := by ring
    rw [hd]
    unfold groupWeight
    have hc : (S.card : ℝ) + 45 ≠ 0 := by positivity
    field_simp
    ring
  all_goals simp [groupActivity, groupBank, hi, hj]

/-- A disjoint old bank is retained by the full writer, not reset.
This identity permits a finite sequence of independent feature/whole
formations to be evaluated starting at the single plain zero bank. -/
theorem heldBank_add_disjoint (P : Parameters) (S : Finset (Fin N))
    (W V : RelationBank N) (t : ℝ)
    (hrow : ∀ i ∈ S, ∀ j, W (i, j) = 0)
    (hcol : ∀ i j, j ∈ S → W (i, j) = 0) :
    heldBank P (groupActivity S) (W+V) t = W + heldBank P (groupActivity S) V t := by
  ext ij
  have hp : (∑ l, groupActivity S l * (W (ij.1,l) + V (ij.1,l))) =
      ∑ l, groupActivity S l * V (ij.1,l) := by
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : l ∈ S
    · rw [hcol _ _ hl, zero_add]
    · simp [groupActivity, hl]
  simp only [heldBank, coholdRow, Pi.add_apply]
  rw [hp]
  by_cases hi : ij.1 ∈ S
  · rw [hrow _ hi]
    ring
  · simp only [groupActivity, hi, ite_false, mul_zero, zero_mul, neg_zero, Real.exp_zero, one_mul]
    ring

theorem heldBank_group_disjoint (P : Parameters) (S : Finset (Fin N))
    (W : RelationBank N) (t : ℝ)
    (hrow : ∀ i ∈ S, ∀ j, W (i, j) = 0)
    (hcol : ∀ i j, j ∈ S → W (i, j) = 0) :
    heldBank (P.withGain 1 (by norm_num)) (groupActivity S) W t =
      W + groupBank S (groupWeight S t) := by
  have hh := heldBank_add_disjoint (P.withGain 1 (by norm_num)) S W 0 t hrow hcol
  simpa only [add_zero, heldBank_group_zero] using hh

theorem heldBank_disjoint_groups (P : Parameters) (S T : Finset (Fin N))
    (w t : ℝ) (hST : Disjoint S T) :
    heldBank (P.withGain 1 (by norm_num)) (groupActivity T) (groupBank S w) t =
      groupBank S w + groupBank T (groupWeight T t) := by
  apply heldBank_group_disjoint
  · intro i hi j
    have hn : i ∉ S := fun hs ↦ Finset.disjoint_left.mp hST hs hi
    simp [groupBank, hn]
  · intro i j hj
    have hn : j ∉ S := fun hs ↦ Finset.disjoint_left.mp hST hs hj
    simp [groupBank, hn]

end
end MindFormal.A699Shared
