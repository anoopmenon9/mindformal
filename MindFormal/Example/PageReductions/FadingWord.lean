import MindFormal.Example.PageReductions.Cascade
set_option linter.style.header false

/-! PAGE1 A3–A4: explicit filters of any finite word. Indices are ages,
so age zero is the most recent slot and age n-1 the earliest. -/
namespace MindFormal.PageReductions.Fading
noncomputable section
open Set MeasureTheory Page
open scoped BigOperators

def wordSignal (n : ℕ) (h : ℝ) (d : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ j, (stepJump (((n:ℝ)-1-j.val)*h) (d j) t-
    stepJump (((n:ℝ)-j.val)*h) (d j) t)

theorem word_integrable (n : ℕ) (h : ℝ) (d : Fin n → ℝ) (a b : ℝ) :
    IntervalIntegrable (wordSignal n h d) volume a b := by
  have hi := (IntervalIntegrable.sum Finset.univ fun (j : Fin n) _ ↦
      (stepJump_integrable (((n:ℝ)-1-j.val)*h) (d j) a b).sub
        (stepJump_integrable (((n:ℝ)-j.val)*h) (d j) a b))
  convert hi using 1
  ext s
  simp only [wordSignal, Finset.sum_apply]

theorem convolution_sub {ν t : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 t) (hg : IntervalIntegrable g volume 0 t) :
    expConv ν 0 (fun s ↦ f s-g s) t = expConv ν 0 f t-expConv ν 0 g t := by
  simp only [expConv_eq, mul_zero, zero_add]
  rw [show (fun s ↦ Real.exp (-ν*(t-s))*(f s-g s)) =
      (fun s ↦ Real.exp (-ν*(t-s))*f s-Real.exp (-ν*(t-s))*g s) by
        funext s; ring,
    intervalIntegral.integral_sub (f := fun s ↦ Real.exp (-ν*(t-s))*f s)
      (g := fun s ↦ Real.exp (-ν*(t-s))*g s) (hf.continuousOn_mul (by fun_prop))
      (hg.continuousOn_mul (by fun_prop))]
  ring

theorem convolution_sum {K : Type*} [Fintype K] (ν t : ℝ) (f : K → ℝ → ℝ)
    (hf : ∀ k, IntervalIntegrable (f k) volume 0 t) :
    expConv ν 0 (fun s ↦ ∑ k, f k s) t = ∑ k, expConv ν 0 (f k) t := by
  simp only [expConv_eq, mul_zero, zero_add]
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (by
    intro k _; exact (hf k).continuousOn_mul (by fun_prop)), Finset.mul_sum]

theorem step_filter_le {ν a t v : ℝ} (hν : 0 < ν) (ha : 0 ≤ a) (hat : a ≤ t) :
    expConv ν 0 (stepJump a v) t = v*(1-Real.exp (-ν*(t-a))) := by
  rw [expConv_stepJump hν ha (ha.trans hat)]
  by_cases h : a < t
  · exact ite_eq_left h
  · have he : a = t := le_antisymm hat (not_lt.mp h)
    simp [he]

/-- The exact end-of-word solution of I in the explicitly held reference. -/
theorem activity_word {ν h : ℝ} (hν : 0 < ν) (hh : 0 ≤ h)
    (n : ℕ) (d : Fin n → ℝ) :
    expConv ν 0 (wordSignal n h d) (n*h) =
      (1-Real.exp (-ν*h))*∑ j, d j*(Real.exp (-ν*h))^j.val := by
  unfold wordSignal
  rw [convolution_sum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hj : (j.val:ℝ)+1 ≤ n := by exact_mod_cast j.isLt
    have hj0 : (0:ℝ) ≤ j.val := Nat.cast_nonneg _
    have hstart : 0 ≤ ((n:ℝ)-1-j.val)*h := mul_nonneg (by linarith) hh
    have hend : 0 ≤ ((n:ℝ)-j.val)*h := mul_nonneg (by linarith) hh
    rw [convolution_sub (stepJump_integrable _ _ _ _) (stepJump_integrable _ _ _ _),
      step_filter_le hν hstart (by nlinarith), step_filter_le hν hend (by nlinarith)]
    have he : Real.exp (-ν*((n:ℝ)*h-((n:ℝ)-1-j.val)*h)) =
        Real.exp (-ν*h)*(Real.exp (-ν*h))^j.val := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    have he' : Real.exp (-ν*((n:ℝ)*h-((n:ℝ)-j.val)*h)) =
        (Real.exp (-ν*h))^j.val := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [he, he']
    ring
  · intro j
    exact (stepJump_integrable _ _ _ _).sub (stepJump_integrable _ _ _ _)

def traceWeight (ν rate h : ℝ) (a : ℕ) : ℝ :=
  (ν/(ν-rate))*((1-Real.exp (-rate*h))*(Real.exp (-rate*h))^a-
    (rate/ν)*(1-Real.exp (-ν*h))*(Real.exp (-ν*h))^a)

/-- A4's exact coefficients follow by D4 convolution of the proved
activity solution. No noise-free reference is identified with an actual mean. -/
theorem trace_word {ν rate h : ℝ} (hν : 0 < ν) (hr : 0 < rate) (hh : 0 ≤ h)
    (hne : ν ≠ rate) (n : ℕ) (d : Fin n → ℝ) :
    expConv rate 0 (expConv ν 0 (wordSignal n h d)) (n*h) =
      ∑ j, d j*traceWeight ν rate h j.val := by
  rw [convolution_cascade (mul_nonneg (Nat.cast_nonneg _) hh) hne (word_integrable _ _ _ _ _),
    activity_word hr hh, activity_word hν hh]
  rw [div_eq_mul_inv]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  unfold traceWeight
  field_simp

/-- A3's membership floor uses a fixed read bar for the declared word length. -/
theorem activity_membership {ν h a : ℝ} (hν : 0 < ν) (hh : 0 < h) (ha : 0 < a)
    {n : ℕ} (word : Fin n → Bool) :
    (expConv ν 0 (wordSignal n h (fun j ↦ if word j then a else 0)) (n*h) = 0 ↔
      ∀ j, word j = false) ∧
    (∀ j, word j = true → a*(1-Real.exp (-ν*h))*(Real.exp (-ν*h))^(n-1) ≤
      expConv ν 0 (wordSignal n h (fun j ↦ if word j then a else 0)) (n*h)) := by
  have hq : 0 < Real.exp (-ν*h) := Real.exp_pos _
  have hq1 : Real.exp (-ν*h) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  rw [activity_word hν hh.le]
  have hcoef : 0 < 1-Real.exp (-ν*h) := sub_pos.mpr hq1
  have hnn (j : Fin n) : 0 ≤ (if word j then a else 0)*(Real.exp (-ν*h))^j.val := by
    split_ifs <;> positivity
  have hlow (j : Fin n) (hj : word j = true) :
      a*(Real.exp (-ν*h))^j.val ≤
        ∑ k, (if word k then a else 0)*(Real.exp (-ν*h))^k.val := by
    have hh := Finset.single_le_sum (fun k _ ↦ hnn k) (Finset.mem_univ j)
    simpa only [hj, ite_true] using hh
  constructor
  · constructor
    · intro hz j
      cases hj : word j with
      | false => rfl
      | true =>
        have hp : 0 < a*(Real.exp (-ν*h))^j.val := by positivity
        have hh := mul_le_mul_of_nonneg_left (hlow j hj) hcoef.le
        nlinarith
    · intro hz
      simp [hz]
  · intro j hj
    have hp := pow_le_pow_of_le_one hq.le hq1.le (show j.val ≤ n-1 by omega)
    have hh := (mul_le_mul_of_nonneg_left hp ha.le).trans (hlow j hj)
    nlinarith [mul_le_mul_of_nonneg_left hh hcoef.le]

end
end MindFormal.PageReductions.Fading
