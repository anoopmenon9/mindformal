import MindFormal.Equations.Basic
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
02.20 (RP8), 03.12 step 03.12a (E3): I's normalized target is Lipschitz in the transformed inputs
with constant 1/σ in the ℓ¹ sense. For nonnegative transformed inputs J, J' and pool floor σ > 0,
each partial derivative of a pool share has absolute value at most 1/σ; exactly,
J_i/P − J'_i/P' = [δ_i(σ + S) − J_i(S − S')]/(PP') with δ = J − J', S the rest of the pool, and both
coefficients lie in [0, 1/σ]; the clipping is 1-Lipschitz.
-/

namespace MindFormal
noncomputable section

variable {C : Type*} [Fintype C]

/-- 02.20 (RP8): |T_i(J) − T_i(J')| ≤ (1/σ)·Σ_ℓ |J_ℓ − J'_ℓ| for nonnegative transformed inputs. -/
theorem normalizedTarget_lipschitz {σ g : ℝ} (hσ : 0 < σ) (J J' : C → ℝ) (hJ : ∀ l, 0 ≤ J l)
    (hJ' : ∀ l, 0 ≤ J' l) (i : C) :
    |normalizedTarget σ g J i - normalizedTarget σ g J' i| ≤ (1 / σ) * ∑ l, |J l - J' l| := by
  classical
  unfold normalizedTarget
  refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
  have hsplit (K : C → ℝ) : pool σ K = σ + K i + ∑ l ∈ Finset.univ.erase i, K l := by
    unfold pool
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  set S := ∑ l ∈ Finset.univ.erase i, J l with hS
  set S' := ∑ l ∈ Finset.univ.erase i, J' l with hS'
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ ↦ hJ l
  have hS0' : 0 ≤ S' := Finset.sum_nonneg fun l _ ↦ hJ' l
  have hP : pool σ J = σ + J i + S := hsplit J
  have hP' : pool σ J' = σ + J' i + S' := hsplit J'
  have hJi := hJ i
  have hJi' := hJ' i
  have hPp : 0 < σ + J i + S := by linarith
  have hPp' : 0 < σ + J' i + S' := by linarith
  have hkey : J i / pool σ J - g - (J' i / pool σ J' - g) =
      (J i - J' i) * ((σ + S) / ((σ + J i + S) * (σ + J' i + S'))) -
        (S - S') * (J i / ((σ + J i + S) * (σ + J' i + S'))) := by
    rw [hP, hP']
    field_simp
    ring
  rw [hkey]
  have hc1 : 0 ≤ (σ + S) / ((σ + J i + S) * (σ + J' i + S')) := by positivity
  have hc1' : (σ + S) / ((σ + J i + S) * (σ + J' i + S')) ≤ 1 / σ := by
    rw [div_le_div_iff₀ (by positivity) hσ]
    nlinarith [mul_nonneg hJi hS0', mul_nonneg hS0 hS0', mul_nonneg hJi hJi',
      mul_nonneg hS0 hJi', mul_nonneg hJi hS0, mul_nonneg (mul_nonneg hJi hJi') hS0]
  have hc2 : 0 ≤ J i / ((σ + J i + S) * (σ + J' i + S')) := by positivity
  have hc2' : J i / ((σ + J i + S) * (σ + J' i + S')) ≤ 1 / σ := by
    rw [div_le_div_iff₀ (by positivity) hσ]
    nlinarith [mul_nonneg hJi hS0', mul_nonneg hS0 hS0', mul_nonneg hJi hJi',
      mul_nonneg hS0 hJi', mul_nonneg hJi hS0, mul_nonneg (mul_nonneg hJi hJi') hS0,
      mul_nonneg (mul_nonneg hJi hJi) hS0', mul_nonneg (mul_nonneg hJi hJi) hJi']
  have hSdiff : |S - S'| ≤ ∑ l ∈ Finset.univ.erase i, |J l - J' l| := by
    rw [hS, hS', ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have htot : ∑ l, |J l - J' l| = |J i - J' i| + ∑ l ∈ Finset.univ.erase i, |J l - J' l| :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  rw [htot]
  calc |(J i - J' i) * ((σ + S) / ((σ + J i + S) * (σ + J' i + S'))) -
        (S - S') * (J i / ((σ + J i + S) * (σ + J' i + S')))|
      ≤ |J i - J' i| * ((σ + S) / ((σ + J i + S) * (σ + J' i + S'))) +
        |S - S'| * (J i / ((σ + J i + S) * (σ + J' i + S'))) := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hc1, abs_of_nonneg hc2]
    _ ≤ |J i - J' i| * (1 / σ) + (∑ l ∈ Finset.univ.erase i, |J l - J' l|) * (1 / σ) := by
        gcongr
    _ = (1 / σ) * (|J i - J' i| + ∑ l ∈ Finset.univ.erase i, |J l - J' l|) := by ring

end
end MindFormal
