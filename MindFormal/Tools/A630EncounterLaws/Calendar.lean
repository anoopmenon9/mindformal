import MindFormal.Tools.A630EncounterLaws.Kernels

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory Page A617Market

/-- A tail bound, obtained by iterating the actual affine recurrence.
The initial discrepancy decays geometrically; a uniform tail forcing
is divided by the contraction gap. -/
theorem recurrence_tail (e δ : ℕ → ℝ) {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t)
    (step : ∀ n, e (n+1) ≤ q*e n+δ n) (N : ℕ)
    (tail : ∀ n, N ≤ n → δ n ≤ t*(1-q)) (n : ℕ) :
    e (N+n) ≤ q^n*e N+t := by
  induction n with
  | zero => simp only [Nat.add_zero,pow_zero,one_mul]; linarith
  | succ n ih =>
    have hb := (step (N+n)).trans (add_le_add
      (mul_le_mul_of_nonneg_left ih hq) (tail (N+n) (by omega)))
    calc
      _ ≤ q*(q^n*e N+t)+t*(1-q) := by simpa only [Nat.add_assoc] using hb
      _ = q^(n+1)*e N+t := by rw [pow_succ]; ring

/-- Vanishing kernel errors give convergence, without a summability
hold on the errors. This includes full refresh q=0. -/
theorem recurrence_tendsto (e δ : ℕ → ℝ) {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (nonnegative : ∀ n, 0 ≤ e n) (step : ∀ n, e (n+1) ≤ q*e n+δ n)
    (vanishing : Tendsto δ atTop (nhds 0)) : Tendsto e atTop (nhds 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hgap : 0 < (ε/2)*(1-q) := by positivity
  obtain ⟨N,hN⟩ := (eventually_atTop.mp (vanishing.eventually
    (gt_mem_nhds hgap)))
  have hg : Tendsto (fun n : ℕ ↦ q^n*e N) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const (e N)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hg.eventually (gt_mem_nhds (by linarith : (0:ℝ)<ε/2)))
  refine ⟨N+M,fun n hn ↦ ?_⟩
  have hnN : N ≤ n := by omega
  have hb := recurrence_tail e δ hq (by linarith : 0 ≤ ε/2) step N
    (fun k hk ↦ (hN k hk).le) (n-N)
  rw [Nat.add_sub_of_le hnN] at hb
  have hm := hM (n-N) (by omega)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (nonnegative n)]
  linarith

variable {X : Type*} [MeasurableSpace X]

/-- Full changing-calendar state convergence under the printed limiting
minorization and invariant probability, with uniformly vanishing row errors. -/
theorem calendar_tendsto (K : ℕ → Kernel X X) [∀ n, IsMarkovKernel (K n)]
    (P : Kernel X X) [IsMarkovKernel P] (ν π initial : Measure X)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure π] [IsProbabilityMeasure initial]
    {χ : ℝ} (hc : 0 < χ) (hc1 : χ ≤ 1)
    (minor : ∀ x, ENNReal.ofReal χ • ν ≤ P x) (inv : P ∘ₘ π = π)
    (ε : ℕ → ℝ) (rows : ∀ n x, totalVariation (K n x) (P x) ≤ ε n)
    (vanishing : Tendsto ε atTop (nhds 0)) :
    Tendsto (fun n ↦ totalVariation (evolving K initial n) π) atTop (nhds 0) := by
  have step (n : ℕ) : totalVariation (evolving K initial (n+1)) π ≤
      (1-χ)*totalVariation (evolving K initial n) π+ε n := by
    let := evolving_probability K initial n
    exact calendar_step (K n) P ν π (evolving K initial n) hc hc1 minor inv (rows n)
  have nonnegative (n : ℕ) : 0 ≤ totalVariation (evolving K initial n) π := by
    let := evolving_probability K initial n
    exact totalVariation_nonnegative _ _
  exact recurrence_tendsto _ ε (sub_nonneg.mpr hc1) (by linarith) nonnegative step vanishing


end
end MindFormal.A630EncounterLaws
