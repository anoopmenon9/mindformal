import MindFormal.Chapters.Ch07Concepts.CoholdingReference
set_option linter.style.header false

/-! CT1's raw activity control is derived from the explicit ramp and full
drift. Absolute continuity and time-L² membership are conclusions. Relation
and value controls vanish, but their original Brownian sources do not. -/

namespace MindFormal.ConceptPreparation
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators
open AccessibleOutcome CoholdingExample

variable {N : ℕ}

def activityControl (P : Parameters) (t₀ : ℝ) (a U : Fin N → ℝ)
    (i : Fin N) (t : ℝ) : ℝ :=
  a i * ramp t₀ t - ∫ s in (0 : ℝ)..t, rampForcing P t₀ a U s (.inr (.inl i))

def rawControl (P : Parameters) (t₀ : ℝ) (a U : Fin N → ℝ) : Sources N → ℝ → ℝ
  | .inl _ => fun _ ↦ 0
  | .inr (.inl i) => activityControl P t₀ a U i
  | .inr (.inr _) => fun _ ↦ 0

theorem activityControl_zero (P : Parameters) (t₀ : ℝ) (a U : Fin N → ℝ) (i : Fin N) :
    activityControl P t₀ a U i 0 = 0 := by
  simp [activityControl, ramp_zero]

theorem rawControl_zero (P : Parameters) (t₀ : ℝ) (a U : Fin N → ℝ) (j : Sources N) :
    rawControl P t₀ a U j 0 = 0 := by
  rcases j with ij | (i | iba)
  · rfl
  · exact activityControl_zero P t₀ a U i
  · rfl

theorem activityControl_ac (P : Parameters) (t₀ H : ℝ) (a U : Fin N → ℝ) (i : Fin N) :
    AbsolutelyContinuousOnInterval (activityControl P t₀ a U i) 0 H := by
  have hF := (continuous_apply (.inr (.inl i))).comp (rampForcing_continuous P t₀ a U)
  exact ((ramp_ac t₀ H).const_mul (a i)).sub
    ((hF.intervalIntegrable 0 H).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)

theorem rawControl_ac (P : Parameters) (t₀ H : ℝ) (a U : Fin N → ℝ) (j : Sources N) :
    AbsolutelyContinuousOnInterval (rawControl P t₀ a U j) 0 H := by
  rcases j with ij | (i | iba)
  · exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  · exact activityControl_ac P t₀ H a U i
  · exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval

/-- The actual normalized target bounds the full activity forcing.
The source's simple finite energy bill therefore uses no unknown weight
quadrature, stochastic cap, value residual or supplied drift bound. -/
theorem rampForcing_activity_bound (P : Parameters) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (a U : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i) (hU : ∀ i, 0 ≤ U i)
    (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    |rampForcing P t₀ a U t (.inr (.inl i))| ≤ (P.ν : ℝ) * (1 + a i) := by
  rw [rampForcing_eq P ht₀ a U ha hU ht 1]
  let d := coefficients N P 1
  let Tg := normalizedTarget d.activity.σ d.activity.g
    (assembledInputs d U 0 (rampState P t₀ a U t)) i
  have hT := assembledTarget_bounds d U 0 (rampState P t₀ a U t) i
  have hT0 : 0 ≤ Tg := hT.1
  have hT1 : Tg < 1 := by linarith [d.activity.g_pos]
  have hx0 : 0 ≤ a i * ramp t₀ t := mul_nonneg (ha i) (ramp_bounds ht₀ ht).1
  have hx1 : a i * ramp t₀ t ≤ a i := by
    simpa using mul_le_mul_of_nonneg_left (ramp_bounds ht₀ ht).2 (ha i)
  have hν : 0 < (P.ν : ℝ) := by exact_mod_cast P.ν_pos
  change |(P.ν : ℝ) * (Tg - a i * ramp t₀ t)| ≤ _
  rw [abs_mul, abs_of_pos hν]
  apply mul_le_mul_of_nonneg_left _ hν.le
  have hb := abs_sub Tg (a i * ramp t₀ t)
  rw [abs_of_nonneg hT0, abs_of_nonneg hx0] at hb
  linarith

/-- The derivative identity is established on the full horizon except
the usual null set of ramp corners. There is no smooth-ramp assumption. -/
theorem activityControl_deriv_ae (P : Parameters) (t₀ : ℝ) (H : ℝ≥0)
    (a U : Fin N → ℝ) (i : Fin N) :
    deriv (activityControl P t₀ a U i) =ᵐ[volume.restrict (Ioc (0 : ℝ) (H : ℝ))]
      fun t ↦ a i * deriv (ramp t₀) t - rampForcing P t₀ a U t (.inr (.inl i)) := by
  have hd : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) (H : ℝ)),
      DifferentiableAt ℝ (ramp t₀) t := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards [(ramp_ac t₀ H).ae_differentiableAt] with t ht hI
    apply ht
    rw [uIcc_of_le H.coe_nonneg]
    exact ⟨hI.1.le, hI.2⟩
  filter_upwards [hd] with t ht
  have hF := (continuous_apply (.inr (.inl i))).comp (rampForcing_continuous P t₀ a U)
  exact (((ht.hasDerivAt.const_mul (a i)).sub
    (hF.integral_hasStrictDerivAt 0 t).hasDerivAt).deriv)

/-- The activity derivative belongs to time-L² by its Lipschitz ramp
bound and the compact continuous full forcing. This proves, rather than
assumes, the finite-energy hold required by the translated price. -/
theorem activityControl_memLp (P : Parameters) (t₀ : ℝ) (H : ℝ≥0)
    (a U : Fin N → ℝ) (i : Fin N) :
    MemLp (deriv (activityControl P t₀ a U i)) 2
      (volume.restrict (Ioc (0 : ℝ) (H : ℝ))) := by
  let μ := volume.restrict (Ioc (0 : ℝ) (H : ℝ))
  have hR : MemLp (deriv (ramp t₀)) 2 μ := by
    apply memLp_of_bounded (a := -‖t₀⁻¹‖) (b := ‖t₀⁻¹‖) _
      ((measurable_deriv (ramp t₀)).aestronglyMeasurable) 2
    exact Filter.Eventually.of_forall fun t ↦
      abs_le.mp (by simpa only [Real.norm_eq_abs, coe_nnnorm] using
        (norm_deriv_le_of_lipschitz (x₀ := t) (ramp_lipschitz t₀)))
  have hF := (continuous_apply (.inr (.inl i))).comp (rampForcing_continuous P t₀ a U)
  have hcompact : IsCompact (Icc (0 : ℝ) (H : ℝ)) := isCompact_Icc
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hF.continuousOn
  have hFLp : MemLp (fun t ↦ rampForcing P t₀ a U t (.inr (.inl i))) 2 μ := by
    apply memLp_of_bounded (a := -M) (b := M) _ hF.aestronglyMeasurable 2
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards [] with t ht
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hM t ⟨ht.1.le, ht.2⟩)
  exact (memLp_congr_ae (activityControl_deriv_ae P t₀ H a U i)).mpr
    ((hR.const_mul (a i)).sub hFLp)

theorem rawControl_memLp (P : Parameters) (t₀ : ℝ) (H : ℝ≥0)
    (a U : Fin N → ℝ) (j : Sources N) :
    MemLp (deriv (rawControl P t₀ a U j)) 2
      (volume.restrict (Ioc (0 : ℝ) (H : ℝ))) := by
  have hz : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
    funext t
    exact deriv_const t 0
  rcases j with ij | (i | iba)
  · simpa only [rawControl, hz] using
      (memLp_const (0 : ℝ) : MemLp (fun _ : ℝ ↦ (0 : ℝ)) 2
        (volume.restrict (Ioc (0 : ℝ) (H : ℝ))))
  · exact activityControl_memLp P t₀ H a U i
  · simpa only [rawControl, hz] using
      (memLp_const (0 : ℝ) : MemLp (fun _ : ℝ ↦ (0 : ℝ)) 2
        (volume.restrict (Ioc (0 : ℝ) (H : ℝ))))

end
end MindFormal.ConceptPreparation
