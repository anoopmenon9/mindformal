import MindFormal.Chapters.Ch07.A595Carried.CT1ProbeBanks
import MindFormal.Chapters.Ch07.A595Carried.CT1FrozenExtension

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- Below the complete normalized target threshold, the sparse launch
has an explicit decaying native-I comparison. No arrival verdict is data. -/
theorem subthreshold_solution {M : ℕ} {w : ℝ} (hM : (M : ℝ) ≤ 10) (hw : 0 ≤ w)
    (z : Fin M → ℝ) (hz : ∀ i,0 ≤ z i)
    (hsmall : w*(∑ i,z i) ≤ (1/10)*((17/1000)+(M : ℝ)*w*(∑ i,z i))) :
    SymSystemSolution 1 0 w (17/1000) (1/10) (fun i t ↦ z i*Real.exp (-t)) := by
  have hsum : 0 ≤ ∑ i,z i := Finset.sum_nonneg fun i _ ↦ hz i
  have htarg (t : ℝ) (ht : 0 ≤ t) :
      symTarget M 0 w (17/1000) (1/10) (∑ i,z i*Real.exp (-t))=0 := by
    rw [← Finset.sum_mul]
    have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have he₀ : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    have hb := mul_le_mul_of_nonneg_right he
      (mul_nonneg (by linarith : (0 : ℝ) ≤ 1-(M : ℝ)/10) (mul_nonneg hw hsum))
    unfold symTarget
    apply max_eq_right
    rw [sub_nonpos,div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨fun _ ↦ by fun_prop,fun i t ht ↦ ?_,fun i t ht ↦ ?_⟩
  · have hd := (hasDerivAt_const t (z i)).mul ((hasDerivAt_neg t).exp)
    rw [htarg t ht,zero_sub,one_mul]
    convert hd.hasDerivWithinAt using 1
    ring
  · have hd := (hasDerivAt_const t (z i)).mul ((hasDerivAt_neg t).exp)
    rw [htarg t ht.le,zero_sub,one_mul]
    convert hd using 1
    ring

namespace Embedded

theorem weak_child_decay :
    SymSystemSolution 1 0 (3/50) (17/1000) (1/10)
      (fun i t ↦ (![1/50,1/50,0] : Fin 3 → ℝ) i*Real.exp (-t)) := by
  apply subthreshold_solution (by norm_num) (by norm_num)
  · intro i
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_succ]

theorem strong_single_seed_decay :
    SymSystemSolution 1 0 (1/10) (17/1000) (1/10)
      (fun i t ↦ (![1/50,0,0] : Fin 3 → ℝ) i*Real.exp (-t)) := by
  apply subthreshold_solution (by norm_num) (by norm_num)
  · intro i
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_succ]

end Embedded
end
end MindFormal.A595Carried.CT1
