import MindFormal.Tools.A617Judgment.EpisodeMatrix
set_option linter.style.header false

/-! Uniformization of NC1's two-stage world. The clock rate is exactly the
source's maximum exit rate, and the transition rows are derived from Q. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix Finset
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

namespace Generator

def transition (G : Generator I) (q : ℝ) (i j : I) : ℝ :=
  (if i = j then 1 else 0)+G.Q i j/q

theorem transition_nonneg (G : Generator I) {q : ℝ} (hq : 0 < q)
    (hcap : ∀ i, -q ≤ G.Q i i) (i j : I) : 0 ≤ G.transition q i j := by
  unfold transition
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    have hh : -1 ≤ G.Q i i/q := by
      rw [le_div_iff₀ hq]
      simpa using hcap i
    linarith
  · simp only [hij,ite_false,zero_add]
    exact div_nonneg (G.off_nonneg i j hij) hq.le

theorem transition_sum (G : Generator I) {q : ℝ} (i : I) :
    ∑ j, G.transition q i j = 1 := by
  simp [transition,Finset.sum_add_distrib,← Finset.sum_div,G.row_zero]

theorem generator_transition (G : Generator I) {q : ℝ} (hq : q ≠ 0)
    (f : I → ℝ) (i : I) :
    q*((∑ j, G.transition q i j*f j)-f i) = (G.Q *ᵥ f) i := by
  simp only [transition,add_mul,Finset.sum_add_distrib,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [add_sub_cancel_left,Finset.mul_sum]
  simp only [Matrix.mulVec,dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp

end Generator

namespace Table
variable {E H : Type*} [Fintype E] [Fintype H] [DecidableEq E] [DecidableEq H]


def clockRate (T : Table E H) : ℝ := max T.a T.b

omit [DecidableEq E] [DecidableEq H] in
theorem clockRate_pos (T : Table E H) : 0 < T.clockRate :=
  T.a_pos.trans_le (le_max_left _ _)

theorem clockRate_cap (T : Table E H) (i : E ⊕ H) :
    -T.clockRate ≤ T.generator.Q i i := by
  cases i <;> simp only [generator,Q,ite_true,clockRate]
  · exact neg_le_neg (le_max_left _ _)
  · exact neg_le_neg (le_max_right _ _)

theorem clock_transition (T : Table E H) :
    (∀ i j, 0 ≤ T.generator.transition T.clockRate i j) ∧
      (∀ i, ∑ j, T.generator.transition T.clockRate i j = 1) :=
  ⟨T.generator.transition_nonneg T.clockRate_pos T.clockRate_cap,
    T.generator.transition_sum⟩

end Table
end
end MindFormal.A617Judgment.Episodes
