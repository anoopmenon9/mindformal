import MindFormal.Example.TaskPreparations.Convolution
set_option linter.style.header false

/-! The fast III estimate uses its nonnegative own damping. Raw continuous
noise is retained, with no derivative or finite-variation assumption on it. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory

theorem learner_damping_upper (e ξ a f : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (he : Continuous e) (hξ : Continuous ξ) (he0 : e 0 = 0) (hξ0 : ξ 0 = 0)
    (hi : IntervalIntegrable (fun s ↦ -a s * e s + f s) volume 0 t)
    (ha : ∀ s ∈ Icc (0 : ℝ) t, a s ∈ Icc (0 : ℝ) 8)
    (hf : ∀ s ∈ Icc (0 : ℝ) t, |f s| ≤ 1000 * tiny)
    (hnoise : ∀ s ∈ Icc (0 : ℝ) t, |ξ s| ≤ tiny)
    (hinc : ∀ s ∈ Icc (0 : ℝ) t,
      e t - e s = (∫ u in s..t, -a u * e u + f u) + (ξ t - ξ s)) :
    e t - ξ t ≤ 1008 * tiny * t := by
  have heps := tiny_pos
  have hh := barrier_upper_le (b := 0) ht (fun s ↦ e s - ξ s)
    (fun s ↦ -a s * e s + f s) (fun _ ↦ 1008 * tiny) (fun _ ↦ 0)
    (he.sub hξ).continuousOn hi intervalIntegrable_const (fun _ _ ↦ by positivity)
    (fun _ _ ↦ by simp)
    (fun s hs _ ↦ by simpa using (by linarith [hinc s hs] :
      e t - ξ t - (e s - ξ s) ≤ ∫ u in s..t, -a u * e u + f u))
    (fun s hs hpos ↦ by
      have hn := abs_le.mp (hnoise s hs)
      have hfn := abs_le.mp (hf s hs)
      have has := ha s hs
      have hmul := mul_le_mul_of_nonneg_left (show -e s ≤ tiny by linarith) has.1
      have hsize := mul_le_mul_of_nonneg_right has.2 heps.le
      nlinarith)
    (by simp [he0, hξ0])
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_zero, add_zero] at hh
  nlinarith

theorem learner_damping_error (e ξ a f : ℝ → ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 2)
    (he : Continuous e) (hξ : Continuous ξ) (he0 : e 0 = 0) (hξ0 : ξ 0 = 0)
    (hi : IntervalIntegrable (fun s ↦ -a s * e s + f s) volume 0 t)
    (ha : ∀ s ∈ Icc (0 : ℝ) t, a s ∈ Icc (0 : ℝ) 8)
    (hf : ∀ s ∈ Icc (0 : ℝ) t, |f s| ≤ 1000 * tiny)
    (hnoise : ∀ s ∈ Icc (0 : ℝ) t, |ξ s| ≤ tiny)
    (hinc : ∀ s ∈ Icc (0 : ℝ) t,
      e t - e s = (∫ u in s..t, -a u * e u + f u) + (ξ t - ξ s)) :
    |e t| < 10000 * tiny := by
  have hu := learner_damping_upper e ξ a f ht.1 he hξ he0 hξ0 hi ha hf hnoise hinc
  have heq : (fun s ↦ -a s * (-e s) + -f s) = fun s ↦ -(-a s * e s + f s) := by
    funext s; ring
  have hl := learner_damping_upper (fun s ↦ -e s) (fun s ↦ -ξ s) a (fun s ↦ -f s)
    ht.1 he.neg hξ.neg (by simp [he0]) (by simp [hξ0]) (by rw [heq]; exact hi.neg) ha
    (fun s hs ↦ by simpa using hf s hs) (fun s hs ↦ by simpa using hnoise s hs)
    (fun s hs ↦ by rw [heq, intervalIntegral.integral_neg]; linarith [hinc s hs])
  have hn := abs_le.mp (hnoise t ⟨ht.1, le_rfl⟩)
  have heps := tiny_pos
  have hsize := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 1008 * tiny by positivity)
  apply abs_lt.mpr
  constructor <;> linarith

end
end MindFormal.TaskPreparations
