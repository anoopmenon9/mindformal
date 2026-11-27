import MindFormal.Chapters.Ch05.OwnNoiseToolkit.NativeValueIdentity
import MindFormal.Tools.OwnNoiseToolkit.SignedDose
set_option linter.style.header false

/-! The source's exposure and innovation clock, rather than a calendar-only
retention law. Conditional identity response is confined to its stated
subclass; the complete arbitrary-response vector law is retained as well. -/
namespace MindFormal.ValueRetention
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
open ItoFiltration OwnNoiseToolkit StateExperiment

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The realized endpoint factor times the constructed original Itô integral.
This is an identity on paths, not an expectation with a future factor removed. -/
theorem valueIto_retained_parts (E : StateExperiment Ω N n T Λ J)
    (i : Fin N) (m : Fin n) (a : T) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ E.horizon,
      Real.exp (-exposure (E.supportHistory ω) i m a t) * valueIto E i m a t ω =
        valueNoise (E.supportHistory ω) i m a 0 t -
          ∫ s in (0 : ℝ)..(t : ℝ),
            doseKernel (loss (E.supportHistory ω) i m a) t s *
              loss (E.supportHistory ω) i m a s * valueNoise (E.supportHistory ω) i m a 0 s := by
  filter_upwards [valueIto_parts E i m a] with ω hp t ht
  let G := E.supportHistory ω
  have hinv : Real.exp (-exposure G i m a t) * factor G i m a t = 1 := by
    unfold factor
    rw [← Real.exp_add]
    simp
  rw [hp t ht, mul_sub, ← mul_assoc, hinv, one_mul]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp [doseKernel, factor, exposure]
  rw [Real.exp_add]
  ring

/-- Signed finite-retention noise bill. All internally generated returns
contribute to the loss variation J, and the original noise contributes b. -/
theorem value_native_noise_bound (E : StateExperiment Ω N n T Λ J)
    (i : Fin N) (m : Fin n) (a : T) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ E.horizon, ∀ b K : ℝ,
      (∀ s ∈ Icc (0 : ℝ) t, |valueNoise (E.supportHistory ω) i m a 0 s| ≤ b) →
      (∫ s in (0 : ℝ)..(t : ℝ), |loss (E.supportHistory ω) i m a s|) ≤ K →
      |Real.exp (-exposure (E.supportHistory ω) i m a t) * valueIto E i m a t ω| ≤
        b * (1 + K * Real.exp K) := by
  filter_upwards [valueIto_retained_parts E i m a] with ω hp t ht b K hb hK
  rw [hp t ht]
  exact signed_noise_bound t.coe_nonneg
    ((loss_continuous (E.supportHistory ω) i m a).intervalIntegrable 0 t)
    (by unfold valueNoise; fun_prop) hb hK

/-- The exact balance on every later phase of the same original finite
run. The stochastic term is the increment of the original forward integral. -/
theorem value_native_phase (E : StateExperiment Ω N n T Λ J)
    (hresponse : ∀ z, E.mind.response z = z) (i : Fin N) (m : Fin n) (a : T) :
    ∀ᵐ ω ∂E.ground.μ, ∀ s t : ℝ≥0, s ≤ t → t ≤ E.horizon →
      factor (E.supportHistory ω) i m a t * ownValue E ω i m a t =
        factor (E.supportHistory ω) i m a s * ownValue E ω i m a s +
          (∫ u in (s : ℝ)..(t : ℝ), factor (E.supportHistory ω) i m a u *
            forcing (E.supportHistory ω) i m a u) +
          (valueIto E i m a t ω - valueIto E i m a s ω) := by
  filter_upwards [value_native_solution E hresponse i m a] with ω hv s t hst ht
  let G := E.supportHistory ω
  have hi (r : ℝ≥0) : IntervalIntegrable
      (fun u ↦ factor G i m a u * forcing G i m a u) volume 0 r :=
    (forcing_integrable G hresponse i m a r.coe_nonneg).continuousOn_mul
      ((Real.continuous_exp.comp_continuousOn
        ((loss_continuous G i m a).intervalIntegrable 0 r
          |>.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn))
  have he := intervalIntegral.integral_interval_sub_left (hi t) (hi s)
  have hf (r : ℝ≥0) (hr : r ≤ E.horizon) :
      factor G i m a r * ownValue E ω i m a r = ownValue E ω i m a 0 +
        (∫ u in (0 : ℝ)..(r : ℝ), factor G i m a u * forcing G i m a u) +
        valueIto E i m a r ω := by
    rw [hv r hr, ← mul_assoc]
    have hinv : factor G i m a r * Real.exp (-exposure G i m a r) = 1 := by
      unfold factor
      rw [← Real.exp_add]
      simp
    rw [hinv, one_mul]
  rw [hf t ht, hf s (hst.trans ht)]
  linarith

/-- Constant-presence exposure, a stated held comparison only. Its proof
uses the native D4 derivative, so the endpoint correction is not discarded. -/
theorem own_constant_exposure (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (i : Fin N) (m : Fin n) (a : T) {t p : ℝ} (ht : 0 ≤ t)
    (hp : ∀ s ∈ Icc 0 t, (E.supportHistory ω).p s i = p) :
    exposure (E.supportHistory ω) i m a t = E.mind.η m / E.mind.τ a * p^2 * t := by
  rw [own_exposure_endpoint E ω i m a ht, hp t ⟨ht,le_rfl⟩, hp 0 ⟨le_rfl,ht⟩]
  have hi : (∫ s in (0 : ℝ)..t, (E.supportHistory ω).p s i ^ 2) = t*p^2 := by
    calc
      _ = ∫ _s in (0 : ℝ)..t, p^2 := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ht] at hs
        dsimp only
        rw [hp s hs]
      _ = _ := by simp
  rw [hi]
  change E.mind.η m / E.mind.τ a * (t*p^2) -
    E.mind.η m / 2 * (p^2-p^2) = _
  ring

/-- The explicit zero-delivery retention comparison as a function of the
squared-presence dose. It is not an asserted whole-mind stationary solution. -/
def quietRetention (initial η τ dose : ℝ) : ℝ := initial * Real.exp (-η / τ * dose)

/-- The comparison is identified with the actual path under exactly its
named holds: constant presence, zero received delivery and other forecast,
and zero accumulated original value innovation on the compared interval. -/
theorem own_quiet_retention (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (hresponse : ∀ z, E.mind.response z = z) (i : Fin N) (m : Fin n) (a : T)
    {t p : ℝ} (ht : 0 ≤ t)
    (hp : ∀ s ∈ Icc 0 t, (E.supportHistory ω).p s i = p)
    (hdelivery : ∀ s ∈ Icc 0 t,
      (E.supportHistory ω).data.reward ((E.supportHistory ω).input s) m = 0)
    (hother : ∀ s ∈ Icc 0 t, otherForecast (E.supportHistory ω) i m a s = 0)
    (hnoise : ∀ s ∈ Icc 0 t, valueNoise (E.supportHistory ω) i m a 0 s = 0) :
    ownValue E ω i m a t = quietRetention (ownValue E ω i m a 0)
      (E.mind.η m) (E.mind.τ a) (p^2*t) := by
  let G := E.supportHistory ω
  have hF (s : ℝ) (hs : s ∈ Icc 0 t) : forcing G i m a s = 0 := by
    change E.mind.η m * G.p s i *
      (G.data.reward (G.input s) m + otherForecast G i m a s) = 0
    rw [hdelivery s hs, hother s hs]
    ring
  have hI : (∫ s in (0 : ℝ)..t, factor G i m a s * forcing G i m a s) = 0 := by
    calc
      _ = ∫ _s in (0 : ℝ)..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ht] at hs
        dsimp only
        rw [hF s hs, mul_zero]
      _ = 0 := by simp
  have hN : (∫ s in (0 : ℝ)..t,
      valueNoise G i m a 0 s * (loss G i m a s * factor G i m a s)) = 0 := by
    calc
      _ = ∫ _s in (0 : ℝ)..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ht] at hs
        dsimp only
        rw [hnoise s hs, zero_mul]
      _ = 0 := by simp
  have he := value_forward_parts G hresponse i m a ht
  rw [hI, hN, hnoise t ⟨ht,le_rfl⟩, mul_zero, sub_zero, add_zero, add_zero,
    own_constant_exposure E ω i m a ht hp] at he
  change mindValue (G.state t) i m a = quietRetention (mindValue (G.state 0) i m a)
    (E.mind.η m) (E.mind.τ a) (p^2*t)
  rw [he]
  unfold quietRetention
  have hex : -(E.mind.η m / E.mind.τ a * p^2*t) =
      -E.mind.η m / E.mind.τ a * (p^2*t) := by ring
  rw [hex, mul_comm]

/-- Equal calendar endpoints can have strictly different held retentions
when their accumulated squared presence differs. -/
theorem quietRetention_strict {initial η τ q₁ q₂ : ℝ}
    (hi : 0 < initial) (hη : 0 < η) (hτ : 0 < τ) (hq : q₁ < q₂) :
    quietRetention initial η τ q₂ < quietRetention initial η τ q₁ := by
  unfold quietRetention
  apply mul_lt_mul_of_pos_left _ hi
  apply Real.exp_lt_exp.mpr
  exact mul_lt_mul_of_neg_left hq (div_neg_of_neg_of_pos (neg_neg_of_pos hη) hτ)

/-- A literal fixed-calendar witness in the source's stated held comparison.
Only the exposure is changed; this asserts no acquired laboratory history. -/
theorem quietRetention_same_time :
    quietRetention 1 1 1 ((2 : ℝ)^2 * 1) < quietRetention 1 1 1 ((1 : ℝ)^2 * 1) := by
  apply quietRetention_strict <;> norm_num

/-- Full source exposure-clock scope of 05.28.2. The arbitrary-response
law and the sharper identity-response subclass have distinct premises. -/
structure ExposureIdentity (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] : Prop where
  vector_response : VectorIdentity Ω N n T Λ J
  signed_clock : ∀ (E : StateExperiment Ω N n T Λ J) (ω : Ω) i m a (t : ℝ), 0 ≤ t →
    exposure (E.supportHistory ω) i m a t = E.mind.η m / E.mind.τ a *
      (∫ s in (0 : ℝ)..t, (E.supportHistory ω).p s i ^ 2) -
      E.mind.η m / 2 * ((E.supportHistory ω).p t i ^ 2 - (E.supportHistory ω).p 0 i ^ 2)
  complete_drift : ∀ (E : StateExperiment Ω N n T Λ J), (∀ z, E.mind.response z = z) →
    ∀ ω i m a s, assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input s)
      ((E.supportHistory ω).pulse s) ((E.supportHistory ω).state s) (.inr (.inr (.inl (i,m,a)))) =
        forcing (E.supportHistory ω) i m a s - loss (E.supportHistory ω) i m a s *
          ownValue E ω i m a s
  adapted_integral : ∀ (E : StateExperiment Ω N n T Λ J) i m a,
    StronglyAdapted E.ground.filtration (valueIto E i m a)
  continuous_integral : ∀ (E : StateExperiment Ω N n T Λ J) i m a,
    ∀ᵐ ω ∂E.ground.μ, Continuous (fun t ↦ valueIto E i m a t ω)
  original_localized_integral : ∀ (E : StateExperiment Ω N n T Λ J) i m a,
    haveI := E.ground.probability
    ∀ᵐ ω ∂E.ground.μ, ∀ᶠ k : ℕ in atTop, ∀ t ≤ E.horizon,
      itoVecCont E.ground.brownian E.horizon
        ((nativeLoss E i m a).nativeAllWeightedRow (valueFunctional i m a) (k+2)
          (by exact_mod_cast (show (1 : ℕ) ≤ k+2 by omega))) t ω = valueIto E i m a t ω
  native_retention : ∀ (E : StateExperiment Ω N n T Λ J), (∀ z, E.mind.response z = z) →
    ∀ i m a, ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ E.horizon,
      ownValue E ω i m a t = Real.exp (-exposure (E.supportHistory ω) i m a t) *
        (ownValue E ω i m a 0 +
          (∫ s in (0 : ℝ)..(t : ℝ), factor (E.supportHistory ω) i m a s *
            forcing (E.supportHistory ω) i m a s) + valueIto E i m a t ω)
  phase_balance : ∀ (E : StateExperiment Ω N n T Λ J), (∀ z, E.mind.response z = z) →
    ∀ i m a, ∀ᵐ ω ∂E.ground.μ, ∀ s t : ℝ≥0, s ≤ t → t ≤ E.horizon →
      factor (E.supportHistory ω) i m a t * ownValue E ω i m a t =
        factor (E.supportHistory ω) i m a s * ownValue E ω i m a s +
          (∫ u in (s : ℝ)..(t : ℝ), factor (E.supportHistory ω) i m a u *
            forcing (E.supportHistory ω) i m a u) +
          (valueIto E i m a t ω - valueIto E i m a s ω)
  innovation_bill : ∀ (E : StateExperiment Ω N n T Λ J) i m a,
    ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ E.horizon, ∀ b K : ℝ,
      (∀ s ∈ Icc (0 : ℝ) t, |valueNoise (E.supportHistory ω) i m a 0 s| ≤ b) →
      (∫ s in (0 : ℝ)..(t : ℝ), |loss (E.supportHistory ω) i m a s|) ≤ K →
      |Real.exp (-exposure (E.supportHistory ω) i m a t) * valueIto E i m a t ω| ≤
        b * (1 + K * Real.exp K)
  constant_exposure : ∀ (E : StateExperiment Ω N n T Λ J) (ω : Ω) i m a (t p : ℝ), 0 ≤ t →
    (∀ s ∈ Icc 0 t, (E.supportHistory ω).p s i = p) →
    exposure (E.supportHistory ω) i m a t = E.mind.η m / E.mind.τ a * p^2 * t
  native_quiet_comparison : ∀ (E : StateExperiment Ω N n T Λ J) (ω : Ω),
    (∀ z, E.mind.response z = z) → ∀ i m a (t p : ℝ), 0 ≤ t →
    (∀ s ∈ Icc 0 t, (E.supportHistory ω).p s i = p) →
    (∀ s ∈ Icc 0 t, (E.supportHistory ω).data.reward ((E.supportHistory ω).input s) m = 0) →
    (∀ s ∈ Icc 0 t, otherForecast (E.supportHistory ω) i m a s = 0) →
    (∀ s ∈ Icc 0 t, valueNoise (E.supportHistory ω) i m a 0 s = 0) →
    ownValue E ω i m a t = quietRetention (ownValue E ω i m a 0)
      (E.mind.η m) (E.mind.τ a) (p^2*t)
  strict_dose_comparison : ∀ initial η τ q₁ q₂ : ℝ,
    0 < initial → 0 < η → 0 < τ → q₁ < q₂ →
      quietRetention initial η τ q₂ < quietRetention initial η τ q₁
  calendar_witness : quietRetention 1 1 1 ((2 : ℝ)^2 * 1) <
    quietRetention 1 1 1 ((1 : ℝ)^2 * 1)

theorem exposureIdentity (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] : ExposureIdentity Ω N n T Λ J where
  vector_response := vectorIdentity Ω N n T Λ J
  signed_clock := fun E ω i m a _ ht ↦ own_exposure_endpoint E ω i m a ht
  complete_drift := fun E hr ω i m a s ↦ identity_drift (E.supportHistory ω) hr i m a s
  adapted_integral := fun E i m a ↦ (nativeLoss E i m a).integral_adapted (valueFunctional i m a)
  continuous_integral := fun E i m a ↦
    (nativeLoss E i m a).integral_continuous (valueFunctional i m a)
  original_localized_integral := fun E i m a ↦
    (nativeLoss E i m a).integral_localized (valueFunctional i m a)
  native_retention := value_native_solution
  phase_balance := value_native_phase
  innovation_bill := value_native_noise_bound
  constant_exposure := fun E ω i m a _ _ ht hp ↦ own_constant_exposure E ω i m a ht hp
  native_quiet_comparison := fun E ω hr i m a _ _ ht hp hd ho hn ↦
    own_quiet_retention E ω hr i m a ht hp hd ho hn
  strict_dose_comparison := fun _ _ _ _ _ ↦ quietRetention_strict
  calendar_witness := quietRetention_same_time

end
end MindFormal.ValueRetention
