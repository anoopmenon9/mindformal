import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

set_option linter.style.header false
set_option linter.style.longLine false

/-! Right-endpoint Riemann sums of a continuous Banach-valued function on a
compact interval converge to its interval integral. -/
namespace MindFormal.A705SupportPrograms
noncomputable section
open Set MeasureTheory Filter Topology

/-- The `n`-step right-endpoint Riemann sum on `[0, T]`. -/
def riemannSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) (T : ℝ) (n : ℕ) : E :=
  ∑ k ∈ Finset.range n, (T / n) • g ((k + 1) * T / n)

theorem riemann_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : ℝ → E} {T : ℝ} (hT : 0 ≤ T) (hg : ContinuousOn g (Icc 0 T)) :
    Tendsto (riemannSum g T) atTop (𝓝 (∫ s in (0 : ℝ)..T, g s)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε' : 0 < ε / (2 * (T + 1)) := by positivity
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) _ hε'
  obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.succ_pos N).trans_le hn
  have hmesh : T / n < δ := by
    have h1 : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
    rw [div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hδ] at hN
    nlinarith
  have hstep : 0 ≤ T / n := div_nonneg hT hn0.le
  let a : ℕ → ℝ := fun k ↦ k * T / n
  have ha (k : ℕ) : a (k + 1) - a k = T / n := by
    simp only [a]; push_cast; ring
  have haI (k : ℕ) (hk : k ≤ n) : a k ∈ Icc 0 T := by
    refine ⟨by positivity, ?_⟩
    have : (k : ℝ) ≤ n := by exact_mod_cast hk
    simp only [a]
    rw [div_le_iff₀ hn0]
    nlinarith
  have hsub (k : ℕ) (hk : k < n) : uIcc (a k) (a (k + 1)) ⊆ Icc 0 T := by
    rw [uIcc_of_le (by linarith [ha k])]
    exact Icc_subset_Icc (haI k hk.le).1 (haI (k + 1) hk).2
  have hint (k : ℕ) (hk : k < n) : IntervalIntegrable g volume (a k) (a (k + 1)) :=
    (hg.mono (hsub k hk)).intervalIntegrable
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals hint
  have ha0 : a 0 = 0 := by simp [a]
  have han : a n = T := by simp only [a]; field_simp
  rw [ha0, han] at hsplit
  rw [← hsplit, dist_eq_norm, riemannSum, ← Finset.sum_sub_distrib]
  have hpiece (k : ℕ) (hk : k ∈ Finset.range n) :
      ‖(T / n) • g ((k + 1) * T / n) - ∫ s in a k..a (k + 1), g s‖ ≤ ε / (2 * (T + 1)) * (T / n) := by
    have hk' := Finset.mem_range.mp hk
    have hc : (T / n) • g ((k + 1) * T / n) = ∫ _ in a k..a (k + 1), g (a (k + 1)) := by
      rw [intervalIntegral.integral_const, ha]
      congr 2
      simp only [a]; push_cast; ring
    rw [hc, ← intervalIntegral.integral_sub intervalIntegrable_const (hint k hk')]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := a k) (b := a (k + 1))
      (C := ε / (2 * (T + 1))) (f := fun s ↦ g (a (k + 1)) - g s) (fun s hs ↦ by
        rw [uIoc_of_le (by linarith [ha k])] at hs
        have hsI : s ∈ Icc 0 T := hsub k hk' (by rw [uIcc_of_le (by linarith [ha k])]; exact ⟨hs.1.le, hs.2⟩)
        have hd : dist (a (k + 1)) s < δ := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.2])]
          linarith [hs.1, ha k]
        rw [← dist_eq_norm]
        exact (hu _ (haI (k + 1) hk') _ hsI hd).le)
    rw [ha, abs_of_nonneg hstep] at hb
    exact hb
  calc _ ≤ ∑ k ∈ Finset.range n, ‖(T / n) • g ((k + 1) * T / n) - ∫ s in a k..a (k + 1), g s‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range n, ε / (2 * (T + 1)) * (T / n) := Finset.sum_le_sum hpiece
    _ = ε / (2 * (T + 1)) * T := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

end
end MindFormal.A705SupportPrograms
