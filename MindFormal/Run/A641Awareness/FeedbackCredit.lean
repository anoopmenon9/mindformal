import MindFormal.Run.A641Awareness.ValueCredit

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory Set
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)

omit [Finite J] in
theorem value_response_integrable : ∀ᵐ ω ∂μ, ∀ H : ℝ≥0, ∀ a i b v,
    IntervalIntegrable (valueResponse E a ω i b v) volume 0 H := by
  filter_upwards [coordinate_dynamics E,E.equations.coverage] with ω he hc H a i b v
  obtain ⟨k,hk⟩ := hc H
  have hi := ((he k a H hk (.inr (.inr (.inl (i,b,v))))).1).div_const ((E.observed.member a).η b)
  have hη := ((E.admitted a).learning_positive b).ne'
  convert hi using 1
  funext t
  dsimp only [writer,valueResponse,assembledDrift,EquationInstance.drift,Sum.elim]
  field_simp

omit [Finite J] in
/-- Returned delivery teaches only through the sender's actual nonlinear
surprise, own trace presence, separate learning rate and original value
innovation. This inequality retains all forecasts, horizons and modes. -/
theorem credit_lower
    (lower : ∀ a i b v,(E.normal.range a).lower (.inr (.inr (.inl (i,b,v))))=none)
    (upper : ∀ a i b v,(E.normal.range a).upper (.inr (.inr (.inl (i,b,v))))=none) :
    ∀ᵐ ω ∂μ, ∀ H : ℝ≥0, ∃ k : ℕ, H ≤ (E.equations.window k).time ω ∧
      ∀ a i b v (p r : ℝ), 0 ≤ p → 0 ≤ r →
      (∀ t ∈ Icc (0 : ℝ) H,
        p ≤ (E.observed.member a).presence (mindTrace (state E.observed a ω t) i) ∧
        r ≤ (E.observed.member a).response
          (assembledResidual (E.observed.member a).drift
            (E.observed.input t.toNNReal ω a) (state E.observed a ω t) v) b) →
      (E.observed.member a).η b * ((H : ℝ)*(p*r)) +
        innovation E k a (.inr (.inr (.inl (i,b,v)))) ω H ≤
      mindValue (E.observed.path a H ω) i b v - mindValue (E.observed.path a 0 ω) i b v := by
  filter_upwards [value_credit E lower upper,value_response_integrable E] with ω he hi H
  obtain ⟨k,hk,he⟩ := he H
  refine ⟨k,hk,?_⟩
  intro a i b v p r hp hr hsupport
  have hbound : (H : ℝ)*(p*r) ≤ ∫ t in (0 : ℝ)..(H : ℝ),valueResponse E a ω i b v t := by
    have hm : (∫ _t in (0 : ℝ)..(H : ℝ),(p*r)) ≤
        ∫ t in (0 : ℝ)..(H : ℝ),valueResponse E a ω i b v t := by
      apply intervalIntegral.integral_mono_on H.coe_nonneg intervalIntegrable_const (hi H a i b v)
      intro t ht
      have hs := hsupport t ht
      exact mul_le_mul hs.1 hs.2 hr (hp.trans hs.1)
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using hm
  rw [he a i b v]
  linarith [mul_le_mul_of_nonneg_left hbound ((E.admitted a).learning_positive b).le]

end
end MindFormal.A641Awareness
