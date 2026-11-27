import MindFormal.Chapters.Ch07Concepts.CoholdingControl
set_option linter.style.header false

namespace MindFormal.ConceptPreparation
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators
open AccessibleOutcome CoholdingExample

variable {N : ℕ}

/-- CT1 C6's elementary activity-energy integrand bound. The full
normalized target is bounded directly, without evaluating C5's quadrature. -/
theorem activityControl_deriv_bound (P : Parameters) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (H : ℝ≥0) (a U : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i) (hU : ∀ i, 0 ≤ U i)
    (i : Fin N) :
    ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) (H : ℝ)),
      |deriv (activityControl P t₀ a U i) t| ≤ a i / t₀ + (P.ν : ℝ) * (1 + a i) := by
  have hI : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) (H : ℝ)),
      t ∈ Ioc (0 : ℝ) (H : ℝ) := ae_restrict_mem measurableSet_Ioc
  filter_upwards [activityControl_deriv_ae P t₀ H a U i, hI] with t ht htime
  rw [ht]
  have hr : |deriv (ramp t₀) t| ≤ 1 / t₀ := by
    simpa only [Real.norm_eq_abs, coe_nnnorm, abs_inv, abs_of_pos ht₀, one_div] using
      norm_deriv_le_of_lipschitz (x₀ := t) (ramp_lipschitz t₀)
  calc
    _ ≤ |a i * deriv (ramp t₀) t| + |rampForcing P t₀ a U t (.inr (.inl i))| := abs_sub _ _
    _ ≤ a i * (1 / t₀) + (P.ν : ℝ) * (1 + a i) := by
      rw [abs_mul, abs_of_nonneg (ha i)]
      exact add_le_add (mul_le_mul_of_nonneg_left hr (ha i))
        (rampForcing_activity_bound P ht₀ a U ha hU i htime.1.le)
    _ = _ := by ring

theorem activityControl_energy_bound (P : Parameters) {t₀ e : ℝ}
    (ht₀ : 0 < t₀) (H : ℝ≥0) (a U : Fin N → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hU : ∀ i, 0 ≤ U i) (i : Fin N) :
    (∫ t in Ioc (0 : ℝ) (H : ℝ), (deriv (activityControl P t₀ a U i) t) ^ 2 / e ^ 2) ≤
      (H : ℝ) * (a i / t₀ + (P.ν : ℝ) * (1 + a i)) ^ 2 / e ^ 2 := by
  have hν : 0 ≤ (P.ν : ℝ) := by exact_mod_cast P.ν_pos.le
  have hM : 0 ≤ a i / t₀ + (P.ν : ℝ) * (1 + a i) :=
    add_nonneg (div_nonneg (ha i) ht₀.le) (mul_nonneg hν (by linarith [ha i]))
  have hi := (memLp_two_iff_integrable_sq
    (activityControl_memLp P t₀ H a U i).aestronglyMeasurable).mp
      (activityControl_memLp P t₀ H a U i)
  have hmono : (∫ t in Ioc (0 : ℝ) (H : ℝ),
      (deriv (activityControl P t₀ a U i) t) ^ 2 / e ^ 2) ≤
      ∫ t in Ioc (0 : ℝ) (H : ℝ),
        (a i / t₀ + (P.ν : ℝ) * (1 + a i)) ^ 2 / e ^ 2 := by
    apply integral_mono_ae (hi.div_const _) (integrable_const _)
    filter_upwards [activityControl_deriv_bound P ht₀ H a U ha hU i] with t ht
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hM).mpr ht
  calc
    _ ≤ _ := hmono
    _ = _ := by simp [Real.volume_real_Ioc, H.coe_nonneg, mul_div_assoc]

/-- The printed sum over activity coordinates is bounded with its
actual amplitude. Relation/value sources remain in the C6 product price. -/
theorem total_activity_energy_bound (P : Parameters) {t₀ e : ℝ}
    (ht₀ : 0 < t₀) (H : ℝ≥0) (a U : Fin N → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hU : ∀ i, 0 ≤ U i) :
    (∑ i, ∫ t in Ioc (0 : ℝ) (H : ℝ),
      (deriv (activityControl P t₀ a U i) t) ^ 2 / e ^ 2) ≤
      ∑ i, (H : ℝ) * (a i / t₀ + (P.ν : ℝ) * (1 + a i)) ^ 2 / e ^ 2 :=
  Finset.sum_le_sum fun i _ ↦ activityControl_energy_bound P ht₀ H a U ha hU i

end
end MindFormal.ConceptPreparation
