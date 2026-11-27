import MindFormal.Tools.A640Standards.MarkError

set_option linter.style.header false

namespace MindFormal.A640Standards.BinaryCoupling
noncomputable section
open FiniteDecision
open scoped BigOperators

def marginal (p : ℝ) (a : Bool) : ℝ := if a then p else 1-p
def independent (p : ℝ) (s : Bool × Bool) : ℝ := marginal p s.1*marginal p s.2
def diagonal (p : ℝ) (s : Bool × Bool) : ℝ := if s.1=s.2 then marginal p s.1 else 0
def joint (p z : ℝ) (s : Bool × Bool) : ℝ :=
  (1-z)*independent p s+z*diagonal p s

theorem probability {p z : ℝ} (hp : p ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) :
    Probability (joint p z) := by
  constructor
  · rintro ⟨a,b⟩
    have h : ∀ a, 0 ≤ marginal p a := by
      intro a
      cases a <;> simp [marginal] <;> linarith [hp.1,hp.2]
    apply add_nonneg
    · exact mul_nonneg (sub_nonneg.mpr hz.2) (mul_nonneg (h a) (h b))
    · apply mul_nonneg hz.1
      unfold diagonal
      split_ifs
      · exact h a
      · rfl
  · simp only [joint,independent,diagonal,Fintype.sum_prod_type,Fintype.sum_bool,marginal]
    norm_num
    ring

theorem marginals (p z : ℝ) (a : Bool) :
    MarkError.push (joint p z) Prod.fst a=marginal p a ∧
      MarkError.push (joint p z) Prod.snd a=marginal p a := by
  cases a <;> constructor <;>
    simp [MarkError.push,joint,independent,diagonal,marginal,Fintype.sum_prod_type] <;> ring

theorem cell_change (p z : ℝ) (a b : Bool) :
    joint p z (a,b)-independent p (a,b)=
      if a=b then z*p*(1-p) else -(z*p*(1-p)) := by
  cases a <;> cases b <;> simp [joint,independent,diagonal,marginal] <;> ring

theorem defect {p z : ℝ} (hp : p ∈ Set.Icc 0 1) (hz : 0 ≤ z) :
    MarkError.tv (joint p z) (independent p)=2*z*p*(1-p) := by
  have h : 0 ≤ z*p*(1-p) := mul_nonneg (mul_nonneg hz hp.1) (sub_nonneg.mpr hp.2)
  simp only [MarkError.tv,Fintype.sum_prod_type,Fintype.sum_bool,cell_change,
    Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,abs_neg,abs_of_nonneg h]
  ring_nf

theorem product_iff {p z : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    (∀ s, joint p z s=independent p s) ↔ z=0 := by
  constructor
  · intro h
    have he := cell_change p z true false
    rw [h,sub_self] at he
    simp only [Bool.true_eq_false,ite_false] at he
    have hp' : 0 < p*(1-p) := mul_pos hp.1 (sub_pos.mpr hp.2)
    have hz' : z*(p*(1-p))=0 := by nlinarith
    exact (mul_eq_zero.mp hz').resolve_right hp'.ne'
  · rintro rfl; simp [joint]

theorem tolerance {p z d : ℝ} (hp : p ∈ Set.Ioo 0 1) (hz : 0 ≤ z) :
    MarkError.tv (joint p z) (independent p) ≤ d ↔ z ≤ d/(2*p*(1-p)) := by
  rw [defect ⟨hp.1.le,hp.2.le⟩ hz,le_div_iff₀
    (mul_pos (mul_pos (by norm_num) hp.1) (sub_pos.mpr hp.2))]
  ring_nf

theorem fair_defect {z : ℝ} (hz : 0 ≤ z) :
    MarkError.tv (joint (1/2) z) (independent (1/2))=z/2 := by
  rw [defect (by norm_num) hz]; ring

end
end MindFormal.A640Standards.BinaryCoupling
