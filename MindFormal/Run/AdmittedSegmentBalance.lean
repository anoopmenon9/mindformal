import MindFormal.Run.AdmittedCurrentSegment
import MindFormal.Run.ResidualBalance
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]

omit [Fintype A] [Nonempty A] in
/-- Every centered coordinate of the constructed fresh continuous-source
law has its actual Brownian increment law. Private coordinates are included. -/
theorem admitted_fresh_increment_law (E : AdmittedGroup Ω A N n T Λ J)
    (j : J ⊕ E.world.Private) (s t : ℝ≥0) :
    HasLaw (fun w : J ⊕ E.world.Private → C(ℝ≥0, ℝ) ↦ w j t - w j s)
      (gaussianReal 0 (nndist t.val s.val)) E.freshLaw := by
  have hf : Measurable (fun w : J ⊕ E.world.Private → C(ℝ≥0, ℝ) ↦ w j t - w j s) :=
    ((ContinuousMap.measurable_eval t).comp (measurable_pi_apply j)).sub
      ((ContinuousMap.measurable_eval s).comp (measurable_pi_apply j))
  have he : (fun ω ↦ E.world.sources ω j t - E.world.sources ω j s) =ᵐ[E.ground.μ]
      fun ω ↦ (Sum.elim E.ground.brownian E.world.privateSource) j t ω -
        (Sum.elim E.ground.brownian E.world.privateSource) j s ω := by
    filter_upwards [E.world.sourceLaw.continuousSources_eq] with ω hω
    exact congrArg₂ (· - ·) (hω j t) (hω j s)
  exact HasLaw.comp_of_hasLaw_comp hf.aemeasurable
    (hasLaw_map (E.world.sourceLaw.continuousSources_measurable E.completed).aemeasurable)
    HasLaw.id (((E.world.sourceLaw.brownian j).hasLaw_sub t s).congr he)

omit [Fintype A] [Nonempty A] in
/-- The admitted constant loading gives an integrable, centered endpoint
driver, including every relation and value row. No extra mean-zero premise
is left for the fixed-duration segment balance. -/
theorem admitted_segment_driver_mean (E : AdmittedGroup Ω A N n T Λ J) (H : ℝ≥0)
    (advance : (E.world.Memory × (J ⊕ E.world.Private → C(ℝ≥0, ℝ))) ×
      FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) → E.world.Memory)
    (ha : Measurable advance) (a : A)
    (i : CoordinateIndex (Fin (N a)) (n a) (T a) (Λ a)) :
    let P := E.currentSegment H advance ha
    Integrable (fun w ↦ P.driver w a ⟨H, H.coe_nonneg, le_rfl⟩ i) E.freshLaw ∧
      (∫ w, P.driver w a ⟨H, H.coe_nonneg, le_rfl⟩ i ∂E.freshLaw) = 0 := by
  change Integrable (fun w ↦ ∑ j, (E.constant a).matrix i j *
      (w (.inl j) H - w (.inl j) 0)) E.freshLaw ∧
    (∫ w, ∑ j, (E.constant a).matrix i j *
      (w (.inl j) H - w (.inl j) 0) ∂E.freshLaw) = 0
  have hi (j : J) : Integrable
      (fun w : J ⊕ E.world.Private → C(ℝ≥0, ℝ) ↦ w (.inl j) H - w (.inl j) 0) E.freshLaw :=
    (admitted_fresh_increment_law E (.inl j) 0 H).integrable IsGaussian.integrable_id
  refine ⟨integrable_finsetSum _ (fun j _ ↦ (hi j).const_mul _), ?_⟩
  rw [integral_finsetSum _ (fun j _ ↦ (hi j).const_mul _)]
  apply Finset.sum_eq_zero
  intro j _
  rw [integral_const_mul, (admitted_fresh_increment_law E (.inl j) 0 H).integral_eq,
    integral_id_gaussianReal, mul_zero]

/-- All-coordinate integrated balances on the admitted current-state
segment. Only invariant occupation and finite moments remain as regime holds;
the fresh-noise expectation is proved. The unresolved original-world and
original-encounter identification is not assumed by this theorem. -/
theorem admitted_segment_integrated_balance (E : AdmittedGroup Ω A N n T Λ J) (H : ℝ≥0)
    (advance : (E.world.Memory × (J ⊕ E.world.Private → C(ℝ≥0, ℝ))) ×
      FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) → E.world.Memory)
    (ha : Measurable advance)
    (π : Measure (E.currentSegment H advance ha).State) [IsProbabilityMeasure π]
    (hπ : (E.currentSegment H advance ha).Invariant E.freshLaw π) (a : A)
    (i : CoordinateIndex (Fin (N a)) (n a) (T a) (Λ a))
    (h0 : Integrable (fun p : (E.currentSegment H advance ha).State ×
      (J ⊕ E.world.Private → C(ℝ≥0, ℝ)) ↦ (p.1.1 a).1.val i) (π.prod E.freshLaw))
    (hD : Integrable ((E.currentSegment H advance ha).accumulatedDrift a i) (π.prod E.freshLaw)) :
    (∫ p, (E.currentSegment H advance ha).accumulatedDrift a i p ∂(π.prod E.freshLaw)) = 0 := by
  have hd := admitted_segment_driver_mean E H advance ha a i
  apply (E.currentSegment H advance ha).integrated_balance E.freshLaw π hπ a i h0 hD
  · exact measurePreserving_snd.integrable_comp_of_integrable hd.1
  · exact (integral_fun_snd (μ := π) (ν := E.freshLaw)
      (fun w ↦ (E.currentSegment H advance ha).driver w a ⟨H, H.coe_nonneg, le_rfl⟩ i)).trans
        (by rw [hd.2, smul_zero])

end
end MindFormal
