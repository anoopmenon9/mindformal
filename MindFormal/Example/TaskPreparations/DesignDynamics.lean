import MindFormal.Example.TaskPreparations.Convolution
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The complete feature-combination reference, including its balancing coordinate. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set
open scoped BigOperators

def designTarget (f g t : ℝ) : Fin 10 → ℝ :=
  ![1 / 10, f, g, 3 / 4 * (f + g) * H t, 22 / 100 - 3 / 4 * (f + g) * J t,
    3 / 100, 6 / 100 + 3 / 4 * (f + g) * J t,
    41 / 100 - f - g - 3 / 4 * (f + g) * H t, 0, 0]

def designRaw (f g t : ℝ) : Fin 10 → ℝ :=
  ![11, 100 * f + 1, 100 * g + 1, 1 + 75 * (f + g) * H t,
    23 - 75 * (f + g) * J t, 4, 7 + 75 * (f + g) * J t,
    42 - 100 * (f + g) - 75 * (f + g) * H t, 0, 0]

theorem design_raw (f g t : ℝ) (i : Fin 10) :
    designCoreInput f g i + ∑ j, (designLinks i j : ℝ) * designRef f g t j =
      designRaw f g t i := by
  fin_cases i <;>
    norm_num [designCoreInput, designLinks, designRef, designRaw, Fin.sum_univ_succ] <;> ring

theorem design_deriv (f g t : ℝ) (i : Fin 10) :
    HasDerivAt (fun s ↦ designRef f g s i)
      (designTarget f g t i - designRef f g t i) t := by
  fin_cases i
  · simpa [designRef, designTarget] using hasDerivAt_const t (1 / 10 : ℝ)
  · convert (H_deriv t).const_mul f using 1 <;>
      simp [designRef, designTarget, H] ; ring
  · convert (H_deriv t).const_mul g using 1 <;>
      simp [designRef, designTarget, H] ; ring
  · convert (J_deriv t).const_mul (3 / 4 * (f + g)) using 1 <;>
      simp [designRef, designTarget, H, J] ; ring
  · convert ((H_deriv t).const_mul (22 / 100)).sub
      ((K_deriv t).const_mul (3 / 4 * (f + g))) using 1 <;>
      simp only [designRef, designTarget, one_div, H, J, K,
        Fin.reduceFinMk, Matrix.cons_val] <;>
      (try funext s) <;> (try simp only [Pi.sub_apply]) ; ring
  · convert (H_deriv t).const_mul (3 / 100) using 1 <;>
      simp [designRef, designTarget, H] ; ring
  · convert ((H_deriv t).const_mul (6 / 100)).add
      ((K_deriv t).const_mul (3 / 4 * (f + g))) using 1 <;>
      simp only [designRef, designTarget, one_div, H, J, K,
        Fin.reduceFinMk, Matrix.cons_val] <;>
      (try funext s) <;> (try simp only [Pi.add_apply]) ; ring
  · convert ((((hasDerivAt_id t).neg.exp).const_mul (1 / 5)).add
      ((H_deriv t).const_mul (41 / 100 - f - g))).sub
      ((J_deriv t).const_mul (3 / 4 * (f + g))) using 1 <;>
      simp only [designRef, designTarget, one_div, H, J, Fin.reduceFinMk,
        Matrix.cons_val, Pi.neg_apply, id_eq, mul_neg, mul_one] <;>
      (try funext s) <;> (try simp only [Pi.sub_apply, Pi.add_apply]) ; ring
  · simpa [designRef, designTarget] using hasDerivAt_const t (0 : ℝ)
  · simpa [designRef, designTarget] using hasDerivAt_const t (0 : ℝ)

theorem design_target_nonnegative {f g t : ℝ}
    (hf : f ∈ Icc (0 : ℝ) (1 / 10)) (hg : g ∈ Icc (0 : ℝ) (1 / 10)) (ht : 0 ≤ t) :
    0 ≤ designTarget f g t := by
  have hb := HKJ_bounds ht
  have hh := H_nonneg ht
  have hj := J_nonneg ht
  have hγ : 0 ≤ 3 / 4 * (f + g) := by linarith [hf.1, hg.1]
  have hu : 3 / 4 * (f + g) * H t ≤ 3 / 4 * (f + g) := by
    nlinarith [mul_le_mul_of_nonneg_left hb.2.2.2 hγ]
  have hv : 3 / 4 * (f + g) * J t ≤ 3 / 4 * (f + g) := by
    nlinarith [mul_le_mul_of_nonneg_left (hb.2.2.1.trans hb.2.2.2) hγ]
  intro i
  fin_cases i <;> norm_num [designTarget] <;>
    nlinarith [mul_nonneg hγ hh, mul_nonneg hγ hj, hf.1, hf.2, hg.1, hg.2]

theorem design_reference_branch {f g t : ℝ}
    (hf : f ∈ Icc (0 : ℝ) (1 / 10)) (hg : g ∈ Icc (0 : ℝ) (1 / 10)) (ht : 0 ≤ t)
    (i : Fin 10) :
    (designCoreInput f g i = 0 ∧ ∀ j, (designLinks i j : ℝ) = 0) ∨
      1 ≤ designCoreInput f g i + ∑ j, (designLinks i j : ℝ) * designRef f g t j := by
  by_cases hi : i.val < 8
  · right
    rw [design_raw]
    have he : designRaw f g t i = 100 * designTarget f g t i + 1 := by
      fin_cases i <;> simp_all [designRaw, designTarget] <;> ring
    rw [he]
    have hn : 0 ≤ designTarget f g t i := design_target_nonnegative hf hg ht i
    linarith
  · left
    fin_cases i <;> simp_all [designCoreInput, designLinks]

theorem design_reference_target {f g t : ℝ}
    (hf : f ∈ Icc (0 : ℝ) (1 / 10)) (hg : g ∈ Icc (0 : ℝ) (1 / 10)) (ht : 0 ≤ t)
    (i : Fin 10) :
    referenceTarget (designCoreInput f g) (fun i j ↦ (designLinks i j : ℝ))
      (designRef f g t) i = designTarget f g t i := by
  unfold referenceTarget
  rw [design_raw]
  have hn : 0 ≤ designTarget f g t i := design_target_nonnegative hf hg ht i
  by_cases hi : i.val < 8
  · have he : designRaw f g t i / 100 - 1 / 100 = designTarget f g t i := by
      fin_cases i <;> simp_all [designRaw, designTarget] <;> ring
    rw [he, max_eq_left hn]
  · fin_cases i <;> simp_all [designRaw, designTarget]

theorem design_reference_continuous (f g : ℝ) :
    Continuous (designRef f g) ∧ Continuous (designTarget f g) := by
  unfold designRef designTarget H J K
  constructor <;> fun_prop

theorem design_reference_start (f g : ℝ) (i : Fin 10) :
    designRef f g 0 i = (designStart i : ℝ) := by
  fin_cases i <;> norm_num [designRef, designStart, H, J, K]

end
end MindFormal.TaskPreparations
