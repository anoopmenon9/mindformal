import MindFormal.Example.TaskPreparations.Convolution
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The signal, report and background coordinates solve the complete
balanced reference equations for every draw in the signal/blank intervals. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set
open scoped BigOperators

def detectionTarget (strength μ t : ℝ) : Fin 6 → ℝ :=
  ![μ, 15 / 100 - strength * μ * H t, 5 / 100 + strength * μ * H t,
    66 / 100 - μ, 0, 0]

def detectionRaw (strength μ t : ℝ) : Fin 6 → ℝ :=
  ![100 * μ + 1, 16 - 100 * strength * μ * H t, 6 + 100 * strength * μ * H t,
    67 - 100 * μ, 0, 0]

theorem detection_raw (strength : ℚ) (μ t : ℝ) (i : Fin 6) :
    detectionCoreInput μ i + ∑ j, (detectionLinks strength i j : ℝ) * detectionRef strength μ t j =
      detectionRaw strength μ t i := by
  fin_cases i <;>
    norm_num [detectionCoreInput, detectionLinks, detectionRef, detectionRaw,
      Fin.sum_univ_succ] <;> ring

theorem detection_deriv (strength μ t : ℝ) (i : Fin 6) :
    HasDerivAt (fun s ↦ detectionRef strength μ s i)
      (detectionTarget strength μ t i - detectionRef strength μ t i) t := by
  fin_cases i
  · convert (H_deriv t).const_mul μ using 1 <;>
      simp [detectionRef, detectionTarget, H] ; ring
  · convert ((H_deriv t).const_mul (15 / 100)).sub
      ((J_deriv t).const_mul (strength * μ)) using 1 <;>
      simp only [detectionRef, detectionTarget, H, J, one_div, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_one, Matrix.cons_val_zero] <;>
      (try funext s) <;> (try simp only [Pi.sub_apply]) ; ring
  · convert ((H_deriv t).const_mul (5 / 100)).add ((J_deriv t).const_mul (strength * μ)) using 1 <;>
      simp only [detectionRef, detectionTarget, H, J, one_div,
        Fin.reduceFinMk, Matrix.cons_val] <;>
      (try funext s) <;> (try simp only [Pi.add_apply]) ; ring
  · convert (((hasDerivAt_id t).neg.exp).const_mul (1 / 2)).add
      ((H_deriv t).const_mul (66 / 100 - μ)) using 1 <;>
      simp only [detectionRef, detectionTarget, H, one_div, Fin.reduceFinMk,
        Matrix.cons_val, Pi.neg_apply, id_eq, mul_neg, mul_one] <;>
      (try funext s) <;> (try simp only [Pi.add_apply]) ; ring
  · simpa [detectionRef, detectionTarget] using hasDerivAt_const t (0 : ℝ)
  · simpa [detectionRef, detectionTarget] using hasDerivAt_const t (0 : ℝ)

theorem detection_target_nonnegative {strength μ t : ℝ}
    (hs : 0 ≤ strength) (hμ : μ ∈ Icc (0 : ℝ) (11 / 100)) (ht : 0 ≤ t)
    (hγ : strength * μ ≤ 11 / 100) : 0 ≤ detectionTarget strength μ t := by
  have hb := HKJ_bounds ht
  have hh := H_nonneg ht
  have hg := mul_nonneg hs hμ.1
  have hu : strength * μ * H t ≤ strength * μ := by
    nlinarith [mul_le_mul_of_nonneg_left hb.2.2.2 hg]
  intro i
  fin_cases i <;> norm_num [detectionTarget] <;>
    nlinarith [mul_nonneg hg hh, hμ.1, hμ.2]

theorem detection_reference_branch (strength : ℚ) {μ t : ℝ}
    (hs : 0 ≤ (strength : ℝ)) (hμ : μ ∈ Icc (0 : ℝ) (11 / 100)) (ht : 0 ≤ t)
    (hγ : (strength : ℝ) * μ ≤ 11 / 100) (i : Fin 6) :
    (detectionCoreInput μ i = 0 ∧ ∀ j, (detectionLinks strength i j : ℝ) = 0) ∨
      1 ≤ detectionCoreInput μ i +
        ∑ j, (detectionLinks strength i j : ℝ) * detectionRef strength μ t j := by
  by_cases hi : i.val < 4
  · right
    rw [detection_raw]
    have he : detectionRaw strength μ t i = 100 * detectionTarget strength μ t i + 1 := by
      fin_cases i <;> simp_all [detectionRaw, detectionTarget] <;> ring
    rw [he]
    have hn : 0 ≤ detectionTarget strength μ t i := detection_target_nonnegative hs hμ ht hγ i
    linarith
  · left
    fin_cases i <;> simp_all [detectionCoreInput, detectionLinks]

theorem detection_reference_target (strength : ℚ) {μ t : ℝ}
    (hs : 0 ≤ (strength : ℝ)) (hμ : μ ∈ Icc (0 : ℝ) (11 / 100)) (ht : 0 ≤ t)
    (hγ : (strength : ℝ) * μ ≤ 11 / 100) (i : Fin 6) :
    referenceTarget (detectionCoreInput μ) (fun i j ↦ (detectionLinks strength i j : ℝ))
      (detectionRef strength μ t) i = detectionTarget strength μ t i := by
  unfold referenceTarget
  rw [detection_raw]
  have hn : 0 ≤ detectionTarget strength μ t i := detection_target_nonnegative hs hμ ht hγ i
  by_cases hi : i.val < 4
  · have he : detectionRaw strength μ t i / 100 - 1 / 100 = detectionTarget strength μ t i := by
      fin_cases i <;> simp_all [detectionRaw, detectionTarget] <;> ring
    rw [he, max_eq_left hn]
  · fin_cases i <;> simp_all [detectionRaw, detectionTarget]

theorem detection_reference_continuous (strength μ : ℝ) :
    Continuous (detectionRef strength μ) ∧ Continuous (detectionTarget strength μ) := by
  unfold detectionRef detectionTarget H J
  constructor <;> fun_prop

theorem detection_reference_start (strength μ : ℝ) (i : Fin 6) :
    detectionRef strength μ 0 i = (detectionStart i : ℝ) := by
  fin_cases i <;> norm_num [detectionRef, detectionStart, H, J]

end
end MindFormal.TaskPreparations
