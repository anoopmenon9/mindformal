import MindFormal.Example.TaskPreparations.Pool
set_option linter.style.header false

/-! The positive branch is verified in the source's small tube. This keeps
the balanced denominator 100 available without assuming it for the native pool. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set
open scoped BigOperators

theorem reference_raw_lipschitz {N : ℕ} (U : Fin N → ℝ)
    (W : Fin N → Fin N → ℝ) (hW : ∀ i, ∑ j, |W i j| ≤ 350)
    (x y : Fin N → ℝ) (i : Fin N) :
    |(U i + ∑ j, W i j * x j) - (U i + ∑ j, W i j * y j)| ≤ 350 * ‖x - y‖ := by
  have he : (U i + ∑ j, W i j * x j) - (U i + ∑ j, W i j * y j) =
      ∑ j, W i j * (x j - y j) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [he]
  calc
    _ ≤ ∑ j, |W i j * (x j - y j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |W i j| * ‖x - y‖ := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) j) (abs_nonneg _)
    _ = (∑ j, |W i j|) * ‖x - y‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ 350 * ‖x - y‖ := mul_le_mul_of_nonneg_right (hW i) (norm_nonneg _)

theorem reference_tube_nonnegative {N : ℕ} (U : Fin N → ℝ)
    (W : Fin N → Fin N → ℝ) (hW : ∀ i, ∑ j, |W i j| ≤ 350)
    (x X : Fin N → ℝ) (htube : ‖x - X‖ ≤ 1 / 10000)
    (hbranch : ∀ i, (U i = 0 ∧ ∀ j, W i j = 0) ∨
      1 ≤ U i + ∑ j, W i j * X j) :
    ∀ i, 0 ≤ U i + ∑ j, W i j * x j := by
  intro i
  rcases hbranch i with ⟨hu, hw⟩ | hb
  · simp [hu, hw]
  · have he := reference_raw_lipschitz U W hW x X i
    have ha := (abs_le.mp he).1
    linarith

/-- The full normalized target, with moving W, all value kinds, residues,
focus and returned input, has the source's small forcing plus 3.5 activity error. -/
theorem target_in_tube {N : ℕ} (hN : N ≤ 10) (U u q x X r : Fin N → ℝ)
    (v : Fin N → Values) (W W₀ : Fin N → Fin N → ℝ)
    (hu : ∀ i, u i ∈ Icc (0 : ℝ) 100)
    (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ))
    (hx : ∀ i, |x i| ≤ 2) (hr : ∀ i, |r i| ≤ 2)
    (hin : ∀ i, |u i - U i| ≤ 2 * tiny)
    (hW : ∀ i j, |W i j - W₀ i j| ≤ 200000 * tiny)
    (hU : ∑ i, U i = 90) (hcolumns : ∀ j, ∑ i, W₀ i j = 0)
    (hrows : ∀ i, ∑ j, |W₀ i j| ≤ 350)
    (htube : ‖x - X‖ ≤ 1 / 10000)
    (hbranch : ∀ i, (U i = 0 ∧ ∀ j, W₀ i j = 0) ∨
      1 ≤ U i + ∑ j, W₀ i j * X j) (i : Fin N) :
    |normalizedTarget 10 (1 / 100)
      (fun j ↦ max (drive (u j) (q j) (v j) + tiny * r j + ∑ k, W j k * x k) 0) i -
      referenceTarget U W₀ X i| ≤ 500000 * tiny + (7 / 2) * ‖x - X‖ := by
  have hb := reference_tube_nonnegative U W₀ hrows x X htube hbranch
  have he := target_error hN
    (fun j ↦ drive (u j) (q j) (v j) + tiny * r j + ∑ k, W j k * x k)
    (fun j ↦ U j + ∑ k, W₀ j k * x k) hb (balanced_raw_sum U W₀ hU hcolumns x)
    (raw_error hN U u q x r v W W₀ hu hq hx hr hin hW) i
  have hl := referenceTarget_lipschitz U W₀ hrows x X i
  exact (abs_sub_le _ (referenceTarget U W₀ x i) _).trans (add_le_add he hl)

end
end MindFormal.TaskPreparations
