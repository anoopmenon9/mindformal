import MindFormal.Chapters.Ch12.Stationary
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

/-! OC1.4. This entry explicitly assumes integrable centered innovations in
an existing stationary augmented regime. Unlike a general stationarity-existence
claim, no new bounded-writer premise is needed for that conditional assertion. -/
namespace MindFormal.Judgment.LeadConfidence
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- All four mean-balance families on the original moving run. The data in
these expectations include the actual input, native pulse, full bank and every
value rate. Stationarity and the listed integrability are the source's holds. -/
theorem moving_writer_balances (E : StateExperiment Ω N n T Λ J)
    (t : ℝ≥0) (ht : 0 < t)
    (h0 : ∀ c, Integrable (fun ω ↦ (E.supportHistory ω).state 0 c) E.ground.μ)
    (hT : ∀ i, Integrable (fun ω ↦ (E.supportHistory ω).target i 0) E.ground.μ)
    (hD : ∀ c, Integrable (fun p : Ω × ℝ ↦ assembledDrift (E.supportHistory p.1).data
      ((E.supportHistory p.1).input p.2) ((E.supportHistory p.1).pulse p.2)
      ((E.supportHistory p.1).state p.2) c) (E.ground.μ.prod (volume.restrict (Ioc 0 t))))
    (hR : ∀ i, Integrable (fun ω ↦ (E.supportHistory ω).realPush t i) E.ground.μ)
    (hM : ∀ c, OwnInnovationMeanZero E t c)
    (hS : ∀ c, IdentDistrib (fun ω ↦ (E.supportHistory ω).state t c)
      (fun ω ↦ (E.supportHistory ω).state 0 c) E.ground.μ E.ground.μ)
    (hSD : ∀ c s, s ∈ Ioc (0:ℝ) t → IdentDistrib
      (fun ω ↦ assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input s)
        ((E.supportHistory ω).pulse s) ((E.supportHistory ω).state s) c)
      (fun ω ↦ assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input 0)
        ((E.supportHistory ω).pulse 0) ((E.supportHistory ω).state 0) c)
      E.ground.μ E.ground.μ) :
    (∀ i l, (∫ ω, (E.supportHistory ω).r 0 i l ∂E.ground.μ) =
      ∫ ω, (E.supportHistory ω).x 0 i ∂E.ground.μ) ∧
    (∀ i, (∫ ω, (E.supportHistory ω).x 0 i ∂E.ground.μ) =
      (∫ ω, (E.supportHistory ω).target i 0 ∂E.ground.μ) +
      ((∫ ω, (E.supportHistory ω).realPush t i ∂E.ground.μ) / t) / E.mind.activity.ν) ∧
    (∀ i j, (∫ ω, currentGain (E.supportHistory ω).data ((E.supportHistory ω).input 0)
      ((E.supportHistory ω).state 0) * structuralBracket (E.supportHistory ω).data
      ((E.supportHistory ω).input 0) ((E.supportHistory ω).pulse 0)
      ((E.supportHistory ω).state 0) i j ∂E.ground.μ) = 0) ∧
    (∀ i b a, (∫ ω, (E.supportHistory ω).p 0 i * E.mind.η b *
      E.mind.response (assembledResidual (E.supportHistory ω).data
        ((E.supportHistory ω).input 0) ((E.supportHistory ω).state 0) a) b ∂E.ground.μ) = 0) := by
  have := E.ground.probability
  have balance (c) := stationary_drift_balance_own E t ht c (h0 c) (hD c)
    (by rcases c with ij | (i | (iba | il)) <;> dsimp only
        · exact integrable_const 0
        · exact hR i
        · exact integrable_const 0
        · exact integrable_const 0) (hM c) (hS c) (hSD c)
  have hx (i) : Integrable (fun ω ↦ (E.supportHistory ω).x 0 i) E.ground.μ := h0 (.inr (.inl i))
  have hr (i l) : Integrable (fun ω ↦ (E.supportHistory ω).r 0 i l) E.ground.μ :=
    h0 (.inr (.inr (.inr (i,l))))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i l
    have h := balance (.inr (.inr (.inr (i,l))))
    change (∫ ω, E.mind.rate l * ((E.supportHistory ω).x 0 i-
      (E.supportHistory ω).r 0 i l) ∂E.ground.μ) + (∫ _ω, (0:ℝ) ∂E.ground.μ)/t = 0 at h
    rw [integral_const_mul, integral_sub (hx i) (hr i l), integral_zero, zero_div, add_zero] at h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (E.admission.rate_positive l).ne')).symm
  · intro i
    have h := balance (.inr (.inl i))
    change (∫ ω, E.mind.activity.ν*((E.supportHistory ω).target i 0-
      (E.supportHistory ω).x 0 i) ∂E.ground.μ) +
      (∫ ω, (E.supportHistory ω).realPush t i ∂E.ground.μ)/t = 0 at h
    rw [integral_const_mul, integral_sub (hT i) (hx i)] at h
    apply mul_right_cancel₀ E.mind.activity.ν_pos.ne'
    rw [add_mul, div_mul_cancel₀ _ E.mind.activity.ν_pos.ne']
    nlinarith [h]
  · intro i j
    have h := balance (.inl (i,j))
    simpa only [relation_drift_eq, integral_zero, zero_div, add_zero] using h
  · intro i b a
    have h := balance (.inr (.inr (.inl (i,b,a))))
    change (∫ ω, (E.supportHistory ω).p 0 i * E.mind.η b *
      E.mind.response (assembledResidual (E.supportHistory ω).data
        ((E.supportHistory ω).input 0) ((E.supportHistory ω).state 0) a) b ∂E.ground.μ) +
      (∫ _ω, (0:ℝ) ∂E.ground.μ)/t = 0 at h
    simpa only [integral_zero, zero_div, add_zero] using h

end
end MindFormal.Judgment.LeadConfidence
