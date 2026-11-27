import MindFormal.Example.A695LogicPaper.InferenceBank
import MindFormal.Example.A695LogicPaper.InferenceExpansion

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.Inferences
noncomputable section
open Set A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped BigOperators
namespace Bank
variable {allow : ℝ} (A : Bank allow)

theorem receiver_ne_premise (i : Fin 4) : receiver i ≠ premise i := by
  fin_cases i <;> norm_num [receiver,premise]

theorem learned_entry (i : Fin 4) :
    |A.C.G (receiver i) (premise i)-amplitude A.C.P A.C.D.U*link i| < 1/1000000 := by
  have hh := A.gap (receiver i) (premise i)
  rw [A.rate] at hh
  have he : bindingRow generator occupancy (amplitude A.C.P A.C.D.U) 1
      (receiver i) (premise i)=amplitude A.C.P A.C.D.U*link i := by
    rw [← learned_link i]
    unfold bindingRow
    ring
  rwa [he] at hh

theorem acquired_ordering :
    A.C.G (receiver 0) (premise 0)>amplitude A.C.P A.C.D.U*cut 0 ∧
    amplitude A.C.P A.C.D.U*cut 0>A.C.G (receiver 1) (premise 1) ∧
    A.C.G (receiver 1) (premise 1)>amplitude A.C.P A.C.D.U*cut 1 ∧
    amplitude A.C.P A.C.D.U*cut 1>A.C.G (receiver 2) (premise 2) ∧
    A.C.G (receiver 2) (premise 2)>amplitude A.C.P A.C.D.U*cut 2 ∧
    amplitude A.C.P A.C.D.U*cut 2>A.C.G (receiver 3) (premise 3) := by
  have h0 := abs_lt.mp (A.learned_entry 0)
  have h1 := abs_lt.mp (A.learned_entry 1)
  have h2 := abs_lt.mp (A.learned_entry 2)
  have h3 := abs_lt.mp (A.learned_entry 3)
  have ha := A.amplitude_bounds.1
  norm_num [link,cut] at *
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem leading_identity (i : Fin 4) (j : Fin 3) :
    (amplitude A.C.P A.C.D.U*link i)/800*
      (A.C.P.activity.ν*A.duration j)^2=A.alpha*(link i/cut j) := by
  rw [A.duration_scale,div_pow,Real.sq_sqrt (cut_pos j).le]
  unfold alpha
  ring

theorem bank_quadratic_error (i : Fin 4) (j : Fin 3) :
    |A.C.G (receiver i) (premise i)/800*(A.C.P.activity.ν*A.duration j)^2-
      A.alpha*(link i/cut j)| < A.v^2/10000000 := by
  rw [← leading_identity A i j]
  rw [← sub_mul,← sub_div,abs_mul,abs_div,
    abs_of_nonneg (sq_nonneg (A.C.P.activity.ν*A.duration j))]
  have hcut : (1/5:ℝ) ≤ cut j := by fin_cases j <;> norm_num [cut]
  have hs := Real.sq_sqrt (cut_pos j).le
  have ht : (A.C.P.activity.ν*A.duration j)^2 ≤ 5*A.v^2 := by
    rw [A.duration_scale,div_pow,hs]
    apply (div_le_iff₀ (cut_pos j)).mpr
    nlinarith [sq_nonneg A.v]
  have hscale : 0 < (A.C.P.activity.ν*A.duration j)^2 :=
    pow_pos (mul_pos A.C.P.activity.ν_pos (A.duration_pos j)) 2
  have hh := mul_lt_mul_of_pos_right (learned_entry A i) hscale
  norm_num at *
  nlinarith [sq_pos_of_pos A.v_pos]

/-- The signed gap is obtained from the computed ratio and a numerical
error enclosure. No desired awareness sign is a hypothesis. -/
theorem ratio_sides (i : Fin 4) (j : Fin 3) {x : ℝ}
    (hx : |x-A.alpha*(link i/cut j)| ≤ A.alpha/200) :
    if decide (i.val ≤ j.val) then A.alpha+A.alpha/100 ≤ x
    else x+A.alpha/100 ≤ A.alpha := by
  have ha := A.alpha_pos
  have hm := ratio_margin i j
  have hs := ratio_sign i j
  simp only [decide_eq_true_eq]
  by_cases hij : i.val ≤ j.val
  · rw [ite_eq_left hij]
    have hr : 1 < link i/cut j := hs.mpr hij
    rw [abs_of_pos (sub_pos.mpr hr)] at hm
    have hh := mul_le_mul_of_nonneg_left hm ha.le
    have hhx := (abs_le.mp hx).1
    nlinarith
  · rw [ite_eq_right hij]
    have hr : link i/cut j ≤ 1 := le_of_not_gt (fun h ↦ hij (hs.mp h))
    rw [abs_of_nonpos (sub_nonpos.mpr hr)] at hm
    have hh := mul_le_mul_of_nonneg_left hm ha.le
    have hhx := (abs_le.mp hx).2
    nlinarith

theorem error_budget :
    A.v^2/100000000+2*A.C.P.activity.g+A.v^2/10000000+
      A.v^2/10000000000 ≤ A.alpha/200 := by
  unfold alpha
  rw [A.cutoff]
  have hh := mul_le_mul_of_nonneg_right (A.amplitude_bounds).1 (sq_nonneg A.v)
  nlinarith

end Bank
end
end MindFormal.A695LogicPaper.Inferences
