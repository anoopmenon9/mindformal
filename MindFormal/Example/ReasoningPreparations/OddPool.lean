import MindFormal.Example.TaskPreparations.PoolTube
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.ReasoningPreparations
noncomputable section
open Set MindFormal.TaskPreparations
open scoped BigOperators NNReal

/-! Complete coefficient estimates for the fifteen-content odd-number bank.
The older ten-content bound does not cover this bank. -/
theorem odd_raw_error {N : ℕ} (hN : N ≤ 15) (U u q x r : Fin N → ℝ)
    (v : Fin N → Values) (W W₀ : Fin N → Fin N → ℝ)
    (hu : ∀ i, u i ∈ Icc (0 : ℝ) 100)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ))
    (hx : ∀ i, |x i| ≤ 2) (hr : ∀ i, |r i| ≤ 2)
    (hin : ∀ i, |u i - U i| ≤ 2 * tiny)
    (hW : ∀ i j, |W i j - W₀ i j| ≤ 10000 * tiny) (i : Fin N) :
    |(drive (u i) (q i) (v i) + tiny*r i + ∑ j, W i j*x j) -
      (U i + ∑ j, W₀ i j*x j)| ≤ 400000*tiny := by
  have htiny := tiny_pos
  have hd := drive_bounds (hu i).1 (hq i) (v i)
  have hd' : |drive (u i) (q i) (v i)-u i| ≤ 201*tiny := by
    rw [abs_of_nonneg (sub_nonneg.mpr hd.1)]
    nlinarith [(hu i).2]
  have hs := sum_bound (fun j ↦ (W i j-W₀ i j)*x j)
    (A := 20000*tiny) (fun j ↦ by
      rw [abs_mul]
      nlinarith [mul_le_mul (hW i j) (hx j) (abs_nonneg _)
        (show 0 ≤ 10000*tiny by positivity)])
  have hn : (N : ℝ) ≤ 15 := by exact_mod_cast hN
  have hs' : |∑ j, (W i j-W₀ i j)*x j| ≤ 300000*tiny := by
    have := mul_le_mul_of_nonneg_right hn (show 0 ≤ 20000*tiny by positivity)
    linarith
  have hrr : |tiny*r i| ≤ 2*tiny := by
    rw [abs_mul, abs_of_pos htiny]
    nlinarith [mul_le_mul_of_nonneg_left (hr i) htiny.le]
  have he : (drive (u i) (q i) (v i) + tiny*r i + ∑ j, W i j*x j) -
      (U i + ∑ j, W₀ i j*x j) =
      (drive (u i) (q i) (v i)-u i) + (u i-U i) + tiny*r i +
        ∑ j, (W i j-W₀ i j)*x j := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    ring
  rw [he]
  have h := (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add hd' (hin i))) hrr)) hs')
  linarith

/-- Exact fraction perturbation at the complete pool 100. The native pool
is bounded below by 99, derived from the same raw error, not assumed. -/
theorem odd_target_error {N : ℕ} (hN : N ≤ 15) (a b : Fin N → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hsum : ∑ i, b i = 90)
    (herr : ∀ i, |a i - b i| ≤ 400000 * tiny) (i : Fin N) :
    |normalizedTarget 10 (1/100) (fun j ↦ max (a j) 0) i -
      max (b i/100-1/100) 0| ≤ 500000*tiny := by
  have htiny := tiny_pos
  let A : Fin N → ℝ := fun j ↦ max (a j) 0
  let P := pool 10 A
  have hdiff (j : Fin N) : |A j-b j| ≤ 400000*tiny := by
    have h := abs_max_sub_max_le_abs (a j) (b j) 0
    rw [max_eq_left (hb j)] at h
    exact h.trans (herr j)
  have hp' := sum_bound (fun j ↦ A j-b j) hdiff
  have hn : (N : ℝ) ≤ 15 := by exact_mod_cast hN
  have hp : |P-100| ≤ 6000000*tiny := by
    have he : P-100 = ∑ j, (A j-b j) := by
      simp only [Finset.sum_sub_distrib, hsum, P, pool]
      ring
    rw [he]
    have := mul_le_mul_of_nonneg_right hn (show 0 ≤ 400000*tiny by positivity)
    linarith
  have ht : 6000000*tiny < 1 := by norm_num [tiny]
  have hP : 99 < P := by linarith [(abs_le.mp hp).1]
  have hbi : b i ≤ 90 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ ↦ hb j) (Finset.mem_univ i)
  have hfrac : A i/P-b i/100 = ((A i-b i)*100+b i*(100-P))/(P*100) := by
    field_simp
    ring
  have hnum : |(A i-b i)*100+b i*(100-P)| ≤ 580000000*tiny := by
    have ha : |(A i-b i)*100| ≤ 40000000*tiny := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<100)]
      nlinarith [hdiff i]
    have hh : |b i*(100-P)| ≤ 540000000*tiny := by
      rw [abs_mul, abs_of_nonneg (hb i), abs_sub_comm]
      nlinarith [mul_le_mul hbi hp (abs_nonneg (P-100)) (by norm_num : (0:ℝ)≤90)]
    exact (abs_add_le _ _).trans (by linarith)
  have hf : |A i/P-b i/100| ≤ 500000*tiny := by
    rw [hfrac, abs_div, abs_of_pos (show 0 < P*100 by nlinarith)]
    apply (div_le_iff₀ (show 0 < P*100 by nlinarith)).mpr
    nlinarith
  change |max (A i/P-1/100) 0-max (b i/100-1/100) 0| ≤ _
  exact (abs_max_sub_max_le_abs _ _ _).trans (by simpa only [sub_sub_sub_cancel_right] using hf)

theorem odd_target_in_tube {N : ℕ} (hN : N ≤ 15) (U u q x X r : Fin N → ℝ)
    (v : Fin N → Values) (W W₀ : Fin N → Fin N → ℝ)
    (hu : ∀ i, u i ∈ Icc (0 : ℝ) 100)
    (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ))
    (hx : ∀ i, |x i| ≤ 2) (hr : ∀ i, |r i| ≤ 2)
    (hin : ∀ i, |u i - U i| ≤ 2 * tiny)
    (hW : ∀ i j, |W i j - W₀ i j| ≤ 10000 * tiny)
    (hU : ∑ i, U i = 90) (hcolumns : ∀ j, ∑ i, W₀ i j = 0)
    (hrows : ∀ i, ∑ j, |W₀ i j| ≤ 350)
    (htube : ‖x - X‖ ≤ 1 / 10000)
    (hbranch : ∀ i, (U i = 0 ∧ ∀ j, W₀ i j = 0) ∨
      1 ≤ U i + ∑ j, W₀ i j * X j) (i : Fin N) :
    |normalizedTarget 10 (1 / 100)
      (fun j ↦ max (drive (u j) (q j) (v j) + tiny * r j + ∑ k, W j k * x k) 0) i -
      referenceTarget U W₀ X i| ≤ 500000 * tiny + (7 / 2) * ‖x - X‖ := by
  have hb := reference_tube_nonnegative U W₀ hrows x X htube hbranch
  have he := odd_target_error hN
    (fun j ↦ drive (u j) (q j) (v j) + tiny * r j + ∑ k, W j k * x k)
    (fun j ↦ U j + ∑ k, W₀ j k * x k) hb (balanced_raw_sum U W₀ hU hcolumns x)
    (odd_raw_error hN U u q x r v W W₀ hu hq hx hr hin hW) i
  have hl := referenceTarget_lipschitz U W₀ hrows x X i
  exact (abs_sub_le _ (referenceTarget U W₀ x i) _).trans (add_le_add he hl)

end
end MindFormal.ReasoningPreparations
