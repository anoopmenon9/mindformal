import MindFormal.Chapters.Ch12.ConditionalNewsChain.Propagation
set_option linter.style.header false

/-! The complete evaluated held-chain response and maximum-norm estimate. -/
namespace MindFormal.ConditionalNewsChain
noncomputable section
open Set
open scoped BigOperators
open Judgment.Chain

theorem pulse_zero_coefficient {m : ℕ} (hm : 0 < m) (a j : Fin m) (hj : j.val = 0) :
    coefficient j (centredPulse a) = 0 := by
  have hz : j = ⟨0, hm⟩ := Fin.ext hj
  subst j
  change (∑ i, phi ⟨0, hm⟩ i * centredPulse a i) = 0
  simp_rw [phi_zero hm]
  rw [← Finset.mul_sum, pulse_sum hm a, mul_zero]

theorem pulseIntegral_formula {m : ℕ} (P : HeldParameters m) (U L d : ℝ)
    (a i : Fin m) :
    pulseIntegral P U L d a i = P.ν * U / P.poolStar *
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val ≠ 0),
        phi j i * phi j a *
          ((1 - Real.exp (-decayRate P.ν P.χ j * L)) / decayRate P.ν P.χ j) *
            Real.exp (-decayRate P.ν P.χ j * d) := by
  classical
  rw [← reconstruct P.dimension_pos (pulseIntegral P U L d a) i]
  calc
    _ = ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val ≠ 0),
        coefficient j (pulseIntegral P U L d a) * phi j i := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j _ hj
      have hz : j.val = 0 := by simpa only [Finset.mem_filter, Finset.mem_univ,
        true_and, not_not] using hj
      rw [pulseIntegral_coefficient, pulse_zero_coefficient P.dimension_pos a j hz]
      ring
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [pulseIntegral_coefficient,
        pulse_coefficient P.dimension_pos a j (Finset.mem_filter.mp hj).2]
      ring

/-- All hypotheses describe the held, innovation-free comparison. They do
not assert a spectral formula, invariant total, fixed pool or acquired chain. -/
structure HeldChain {m : ℕ} (P : HeldParameters m) (U L d : ℝ) (a : Fin m)
    (x y : ℝ → Fin m → ℝ) : Prop where
  pulse_positive : 0 < U
  exposure_positive : 0 < L
  baseline_above_cutoff : P.g * P.poolStar < P.c
  drives_above_cutoff : ∀ i, P.g * P.poolStar < exposureInput P U a i
  exposure : HeldPhase P L (exposureInput P U a) x
  delay : HeldPhase P d (fun _ ↦ P.c) y
  start : ∀ i, x 0 i = P.S / (m : ℝ)
  handoff : y 0 = x L

def profileBound {m : ℕ} (P : HeldParameters m) (U L d : ℝ) : ℝ :=
  U / (P.poolStar * (1 - P.χ)) *
    (1 - Real.exp (-P.ν * (1 - P.χ) * L)) * Real.exp (-P.ν * (1 - P.χ) * d)

structure ChainResponse {m : ℕ} (P : HeldParameters m) (U L d : ℝ) (a : Fin m)
    (x y : ℝ → Fin m → ℝ) : Prop where
  exposure_total : ∀ t ∈ Icc 0 L, ∑ i, x t i = P.S
  delay_total : ∀ t ∈ Icc 0 d, ∑ i, y t i = P.S
  exposure_pool : ∀ t ∈ Icc 0 L, P.completePool (exposureInput P U a) (x t) = P.poolStar
  delay_pool : ∀ t ∈ Icc 0 d, P.completePool (fun _ ↦ P.c) (y t) = P.poolStar
  rates_positive : ∀ j : Fin m, 0 < decayRate P.ν P.χ j
  cosine_modes : ∀ j : Fin m, j.val ≠ 0 → ∀ i,
    phi j i = Real.sqrt (2 / (m : ℝ)) *
      Real.cos ((j : ℝ) * (((2 * (i : ℝ) + 1) / (2 * (m : ℝ))) * Real.pi))
  evaluated : ∀ i, y d i - P.S / (m : ℝ) = P.ν * U / P.poolStar *
    ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val ≠ 0),
      phi j i * phi j a *
        ((1 - Real.exp (-decayRate P.ν P.χ j * L)) / decayRate P.ν P.χ j) *
          Real.exp (-decayRate P.ν P.χ j * d)
  maximum_norm : ‖fun i ↦ y d i - P.S / (m : ℝ)‖ ≤ profileBound P U L d

theorem chain_response {m : ℕ} (P : HeldParameters m) (U L d : ℝ) (a : Fin m)
    (x y : ℝ → Fin m → ℝ) (F : HeldChain P U L d a x y) :
    ChainResponse P U L d a x y := by
  refine ⟨F.exposure.total_invariant, F.delay.total_invariant,
    F.exposure.fixed_complete_pool, F.delay.fixed_complete_pool,
    decayRate_pos P.rate_pos (div_nonneg P.link_pos.le P.poolStar_pos.le) P.stable,
    ?_, evaluated_response P U L d a x y F.exposure F.delay F.start F.handoff, ?_⟩
  · intro j hj i
    simp only [phi, modeScale, ite_eq_right hj, cosine]
  · have he : (fun i ↦ y d i - P.S / (m : ℝ)) = pulseIntegral P U L d a := by
      ext i
      rw [evaluated_response P U L d a x y F.exposure F.delay F.start F.handoff,
        pulseIntegral_formula]
    rw [he]
    exact pulseIntegral_norm P F.pulse_positive.le F.exposure.duration F.delay.duration a

end
end MindFormal.ConditionalNewsChain
