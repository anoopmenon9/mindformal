import MindFormal.Example.TaskPreparations.Bounds
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! MT18.1's complete pool cancellation and its charged native perturbation.
The primary rows are included in every sum, even when their reference input is zero. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set
open scoped BigOperators

/-- Cancellation is a column identity for every activity vector. -/
theorem balanced_raw_sum {N : ℕ} (U : Fin N → ℝ) (W : Fin N → Fin N → ℝ)
    (hU : ∑ i, U i = 90) (hW : ∀ j, ∑ i, W i j = 0) (x : Fin N → ℝ) :
    ∑ i, (U i + ∑ j, W i j*x j) = 90 := by
  rw [Finset.sum_add_distrib, hU, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hW, zero_mul]
  simp

theorem balanced_pool {N : ℕ} (U : Fin N → ℝ) (W : Fin N → Fin N → ℝ)
    (hU : ∑ i, U i = 90) (hW : ∀ j, ∑ i, W i j = 0) (x : Fin N → ℝ)
    (hbranch : ∀ i, 0 ≤ U i + ∑ j, W i j * x j) :
    pool 10 (fun i ↦ max (U i + ∑ j, W i j*x j) 0) = 100 := by
  simp_rw [max_eq_left (hbranch _)]
  unfold pool
  rw [balanced_raw_sum U W hU hW x]
  norm_num

/-- The balanced reference target as a function of all activity coordinates. -/
def referenceTarget {N : ℕ} (U : Fin N → ℝ) (W : Fin N → Fin N → ℝ)
    (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  max ((U i+∑ j, W i j*x j)/100-1/100) 0

/-- MT18.1's row-sum constant 3.5, including clipping. This uses the
balanced reference denominator, rather than the much coarser floor 10. -/
theorem referenceTarget_lipschitz {N : ℕ} (U : Fin N → ℝ)
    (W : Fin N → Fin N → ℝ) (hW : ∀ i, ∑ j, |W i j| ≤ 350)
    (x y : Fin N → ℝ) (i : Fin N) :
    |referenceTarget U W x i-referenceTarget U W y i| ≤ (7/2)*‖x-y‖ := by
  have hb : |∑ j, W i j*(x j-y j)| ≤ 350*‖x-y‖ := by
    calc
      _ ≤ ∑ j, |W i j*(x j-y j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |W i j| *‖x-y‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x-y) j) (abs_nonneg _)
      _ = (∑ j, |W i j|)*‖x-y‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ 350*‖x-y‖ := mul_le_mul_of_nonneg_right (hW i) (norm_nonneg _)
  have he : ((U i+∑ j, W i j*x j)/100-1/100) -
      ((U i+∑ j, W i j*y j)/100-1/100) =
      (∑ j, W i j*(x j-y j))/100 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  unfold referenceTarget
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [he, abs_div, abs_of_pos (by norm_num : (0:ℝ)<100)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<100)).mpr
  nlinarith

/-- Moving drive, residues, primary input and every learned link contribute. -/
theorem raw_error {N : ℕ} (hN : N ≤ 10) (U u q x r : Fin N → ℝ)
    (v : Fin N → Values) (W W₀ : Fin N → Fin N → ℝ)
    (hu : ∀ i, u i ∈ Icc (0 : ℝ) 100)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ))
    (hx : ∀ i, |x i| ≤ 2) (hr : ∀ i, |r i| ≤ 2)
    (hin : ∀ i, |u i - U i| ≤ 2 * tiny)
    (hW : ∀ i j, |W i j - W₀ i j| ≤ 200000 * tiny) (i : Fin N) :
    |(drive (u i) (q i) (v i) + tiny*r i + ∑ j, W i j*x j) -
      (U i + ∑ j, W₀ i j*x j)| ≤ 4100000*tiny := by
  have htiny := tiny_pos
  have hd := drive_bounds (hu i).1 (hq i) (v i)
  have hd' : |drive (u i) (q i) (v i)-u i| ≤ 201*tiny := by
    rw [abs_of_nonneg (sub_nonneg.mpr hd.1)]
    nlinarith [(hu i).2]
  have hs := sum_bound (fun j ↦ (W i j-W₀ i j)*x j)
    (A := 400000*tiny) (fun j ↦ by
      rw [abs_mul]
      nlinarith [mul_le_mul (hW i j) (hx j) (abs_nonneg _)
        (show 0 ≤ 200000*tiny by positivity)])
  have hn : (N : ℝ) ≤ 10 := by exact_mod_cast hN
  have hs' : |∑ j, (W i j-W₀ i j)*x j| ≤ 4000000*tiny := by
    have := mul_le_mul_of_nonneg_right hn (show 0 ≤ 400000*tiny by positivity)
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
theorem target_error {N : ℕ} (hN : N ≤ 10) (a b : Fin N → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hsum : ∑ i, b i = 90)
    (herr : ∀ i, |a i - b i| ≤ 4100000 * tiny) (i : Fin N) :
    |normalizedTarget 10 (1/100) (fun j ↦ max (a j) 0) i -
      max (b i/100-1/100) 0| ≤ 500000*tiny := by
  have htiny := tiny_pos
  let A : Fin N → ℝ := fun j ↦ max (a j) 0
  let P := pool 10 A
  have hdiff (j : Fin N) : |A j-b j| ≤ 4100000*tiny := by
    have h := abs_max_sub_max_le_abs (a j) (b j) 0
    rw [max_eq_left (hb j)] at h
    exact h.trans (herr j)
  have hp' := sum_bound (fun j ↦ A j-b j) hdiff
  have hn : (N : ℝ) ≤ 10 := by exact_mod_cast hN
  have hp : |P-100| ≤ 41000000*tiny := by
    have he : P-100 = ∑ j, (A j-b j) := by
      simp only [Finset.sum_sub_distrib, hsum, P, pool]
      ring
    rw [he]
    have := mul_le_mul_of_nonneg_right hn (show 0 ≤ 4100000*tiny by positivity)
    linarith
  have ht : 41000000*tiny < 1 := by norm_num [tiny]
  have hP : 99 < P := by linarith [(abs_le.mp hp).1]
  have hbi : b i ≤ 90 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ ↦ hb j) (Finset.mem_univ i)
  have hfrac : A i/P-b i/100 = ((A i-b i)*100+b i*(100-P))/(P*100) := by
    field_simp
    ring
  have hnum : |(A i-b i)*100+b i*(100-P)| ≤ 4100000000*tiny := by
    have ha : |(A i-b i)*100| ≤ 410000000*tiny := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<100)]
      nlinarith [hdiff i]
    have hh : |b i*(100-P)| ≤ 3690000000*tiny := by
      rw [abs_mul, abs_of_nonneg (hb i), abs_sub_comm]
      nlinarith [mul_le_mul hbi hp (abs_nonneg (P-100)) (by norm_num : (0:ℝ)≤90)]
    exact (abs_add_le _ _).trans (by linarith)
  have hf : |A i/P-b i/100| ≤ 500000*tiny := by
    rw [hfrac, abs_div, abs_of_pos (show 0 < P*100 by nlinarith)]
    apply (div_le_iff₀ (show 0 < P*100 by nlinarith)).mpr
    nlinarith
  change |max (A i/P-1/100) 0-max (b i/100-1/100) 0| ≤ _
  exact (abs_max_sub_max_le_abs _ _ _).trans (by simpa only [sub_sub_sub_cancel_right] using hf)

end
end MindFormal.TaskPreparations
