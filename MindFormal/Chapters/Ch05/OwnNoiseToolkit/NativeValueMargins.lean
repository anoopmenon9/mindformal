import MindFormal.Chapters.Ch05.OwnNoiseToolkit.NativeValuePhases
import MindFormal.Tools.OwnNoiseToolkit.SignedMargins
set_option linter.style.header false

/-! F1.5--6 on actual acquired histories. Presence, complete delivery plus
other - content forecast, and original innovation bounds are history premises;
the learned value and its propagation are conclusions. -/
namespace MindFormal.ValueRetention
noncomputable section
open MeasureTheory Set
open OwnNoiseToolkit
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

def acquisitionCap (η τ p χ : ℝ) : ℝ := η * p * (p / τ + χ)

/-- F1.5, with both lower and upper forcing certificates. All competitors'
forecast terms remain in the delivery premise; no final value is supplied. -/
theorem own_acquisition_bounds (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (hresponse : ∀ z, E.mind.response z = z) (i : Fin N) (m : Fin n) (a : T)
    {t₀ t pLo pHi χ KLo KHi b : ℝ} (h₀ : 0 ≤ t₀) (ht : 0 ≤ t)
    (hpLo : 0 < pLo) (hKLo : 0 < KLo)
    (hstart : ownValue E ω i m a t₀ = 0)
    (hp : ∀ s ∈ Icc 0 t, pLo ≤ (E.supportHistory ω).p (t₀ + s) i ∧
      (E.supportHistory ω).p (t₀ + s) i ≤ pHi)
    (hrate : ∀ s ∈ Icc 0 t, |presenceRate (E.supportHistory ω) i (t₀ + s)| ≤ χ)
    (hdelivery : ∀ s ∈ Icc 0 t,
      KLo ≤ (E.supportHistory ω).data.reward ((E.supportHistory ω).input (t₀ + s)) m +
        otherForecast (E.supportHistory ω) i m a (t₀ + s) ∧
      (E.supportHistory ω).data.reward ((E.supportHistory ω).input (t₀ + s)) m +
        otherForecast (E.supportHistory ω) i m a (t₀ + s) ≤ KHi)
    (hnoise : ∀ s ∈ Icc 0 t, |phaseNoise (E.supportHistory ω) i m a t₀ s| ≤ b) :
    acquiredLower (E.mind.η m * pLo * KLo)
        (acquisitionCap (E.mind.η m) (E.mind.τ a) pHi χ) t b ≤
      ownValue E ω i m a (t₀ + t) ∧
    ownValue E ω i m a (t₀ + t) ≤
      acquiredUpper (E.mind.η m * pHi * KHi)
        (acquisitionCap (E.mind.η m) (E.mind.τ a) pHi χ) t b := by
  let G := E.supportHistory ω
  have hη : 0 < E.mind.η m := E.admission.learning_positive m
  have hτ : 0 < E.mind.τ a := E.admission.horizon_positive a
  have hpHi : 0 < pHi := hpLo.trans_le ((hp 0 ⟨le_rfl, ht⟩).1.trans (hp 0 ⟨le_rfl, ht⟩).2)
  have hχ : 0 ≤ χ := (abs_nonneg _).trans (hrate 0 ⟨le_rfl, ht⟩)
  have hcap : 0 < acquisitionCap (E.mind.η m) (E.mind.τ a) pHi χ := by
    unfold acquisitionCap
    positivity
  have hμ : ∀ s ∈ Icc 0 t, |phaseLoss G i m a t₀ s| ≤
      acquisitionCap (E.mind.η m) (E.mind.τ a) pHi χ := by
    intro s hs
    have hp0 : 0 ≤ G.p (t₀ + s) i := hpLo.le.trans (hp s hs).1
    have hinner : |G.p (t₀ + s) i / E.mind.τ a - presenceRate G i (t₀ + s)| ≤
        pHi / E.mind.τ a + χ := by
      calc
        _ ≤ |G.p (t₀ + s) i / E.mind.τ a| + |presenceRate G i (t₀ + s)| := abs_sub _ _
        _ ≤ _ := by
          rw [abs_of_nonneg (div_nonneg hp0 hτ.le)]
          exact add_le_add (div_le_div_of_nonneg_right (hp s hs).2 hτ.le) (hrate s hs)
    change |E.mind.η m * G.p (t₀ + s) i * (G.p (t₀ + s) i / E.mind.τ a - presenceRate G i
      (t₀ + s))| ≤ _
    rw [abs_mul, abs_mul, abs_of_pos hη, abs_of_nonneg hp0]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hp s hs).2 hη.le) hinner
      (abs_nonneg _) (mul_nonneg hη.le hpHi.le)
  have hF : ∀ s ∈ Icc 0 t,
      E.mind.η m * pLo * KLo ≤ phaseForcing G i m a t₀ s ∧
        phaseForcing G i m a t₀ s ≤ E.mind.η m * pHi * KHi := by
    intro s hs
    have hp0 : 0 ≤ G.p (t₀ + s) i := hpLo.le.trans (hp s hs).1
    constructor
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (hp s hs).1 hη.le)
        (hdelivery s hs).1 hKLo.le (mul_nonneg hη.le hp0)
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (hp s hs).2 hη.le)
        (hdelivery s hs).2 (hKLo.le.trans (hdelivery s hs).1) (mul_nonneg hη.le hpHi.le)
  have he := value_kernel_between G hresponse i m a h₀ ht
  change mindValue (G.state t₀) i m a = 0 at hstart
  rw [hstart, mul_zero, zero_add] at he
  exact acquisition_bounds ht hcap (by positivity)
    (phase_loss_integrable G i m a t₀ t)
    (phase_forcing_integrable G hresponse i m a h₀ ht)
    (by unfold phaseNoise valueNoise; fun_prop) hμ hF hnoise he

/-- F1.5 with exactly its one-sided delivery premise. An upper delivery
certificate is required only for the separate upper acquisition conclusion. -/
theorem own_acquisition_lower (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (hresponse : ∀ z, E.mind.response z = z) (i : Fin N) (m : Fin n) (a : T)
    {t₀ t pLo pHi χ KLo b : ℝ} (h₀ : 0 ≤ t₀) (ht : 0 ≤ t)
    (hpLo : 0 < pLo) (hKLo : 0 < KLo)
    (hstart : ownValue E ω i m a t₀ = 0)
    (hp : ∀ s ∈ Icc 0 t, pLo ≤ (E.supportHistory ω).p (t₀ + s) i ∧
      (E.supportHistory ω).p (t₀ + s) i ≤ pHi)
    (hrate : ∀ s ∈ Icc 0 t, |presenceRate (E.supportHistory ω) i (t₀ + s)| ≤ χ)
    (hdelivery : ∀ s ∈ Icc 0 t,
      KLo ≤ (E.supportHistory ω).data.reward ((E.supportHistory ω).input (t₀ + s)) m +
        otherForecast (E.supportHistory ω) i m a (t₀ + s))
    (hnoise : ∀ s ∈ Icc 0 t, |phaseNoise (E.supportHistory ω) i m a t₀ s| ≤ b) :
    acquiredLower (E.mind.η m * pLo * KLo)
      (acquisitionCap (E.mind.η m) (E.mind.τ a) pHi χ) t b ≤ ownValue E ω i m a (t₀ + t) := by
  let G := E.supportHistory ω
  have hη : 0 < E.mind.η m := E.admission.learning_positive m
  have hτ : 0 < E.mind.τ a := E.admission.horizon_positive a
  have hpHi : 0 < pHi := hpLo.trans_le ((hp 0 ⟨le_rfl, ht⟩).1.trans (hp 0 ⟨le_rfl, ht⟩).2)
  have hχ : 0 ≤ χ := (abs_nonneg _).trans (hrate 0 ⟨le_rfl, ht⟩)
  have hcap : 0 < acquisitionCap (E.mind.η m) (E.mind.τ a) pHi χ := by
    unfold acquisitionCap
    positivity
  have hμ : ∀ s ∈ Icc 0 t, |phaseLoss G i m a t₀ s| ≤
      acquisitionCap (E.mind.η m) (E.mind.τ a) pHi χ := by
    intro s hs
    have hp0 : 0 ≤ G.p (t₀ + s) i := hpLo.le.trans (hp s hs).1
    have hinner : |G.p (t₀ + s) i / E.mind.τ a - presenceRate G i (t₀ + s)| ≤
        pHi / E.mind.τ a + χ := by
      calc
        _ ≤ |G.p (t₀ + s) i / E.mind.τ a| + |presenceRate G i (t₀ + s)| := abs_sub _ _
        _ ≤ _ := by
          rw [abs_of_nonneg (div_nonneg hp0 hτ.le)]
          exact add_le_add (div_le_div_of_nonneg_right (hp s hs).2 hτ.le) (hrate s hs)
    change |E.mind.η m * G.p (t₀ + s) i * (G.p (t₀ + s) i / E.mind.τ a - presenceRate G i
      (t₀ + s))| ≤ _
    rw [abs_mul, abs_mul, abs_of_pos hη, abs_of_nonneg hp0]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hp s hs).2 hη.le) hinner
      (abs_nonneg _) (mul_nonneg hη.le hpHi.le)
  have hF : ∀ s ∈ Icc 0 t,
      E.mind.η m * pLo * KLo ≤ phaseForcing G i m a t₀ s := by
    intro s hs
    have hp0 : 0 ≤ G.p (t₀ + s) i := hpLo.le.trans (hp s hs).1
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hp s hs).1 hη.le)
      (hdelivery s hs) hKLo.le (mul_nonneg hη.le hp0)
  have he := value_kernel_between G hresponse i m a h₀ ht
  change mindValue (G.state t₀) i m a = 0 at hstart
  rw [hstart, mul_zero, zero_add] at he
  exact acquisition_lower ht hcap (by positivity)
    (phase_loss_integrable G i m a t₀ t)
    (phase_forcing_integrable G hresponse i m a h₀ ht)
    (by unfold phaseNoise valueNoise; fun_prop) hμ hF hnoise he

/-- The source's generous exposure bill, retaining the endpoint correction. -/
def retentionCap (η τ Q p : ℝ) : ℝ := η * (Q / τ + p^2 / 2)

/-- D4 bounds the realized retention factor and every propagation kernel
on the same later phase. Nonnegative loss is never assumed. -/
theorem own_retention_kernel_bounds (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (i : Fin N) (m : Fin n) (a : T) {t₀ t p Q : ℝ} (h₀ : 0 ≤ t₀) (ht : 0 ≤ t)
    (hp : ∀ s ∈ Icc 0 t, (E.supportHistory ω).p (t₀ + s) i ≤ p)
    (hQ : (∫ s in (0 : ℝ)..t, (E.supportHistory ω).p (t₀ + s) i ^ 2) ≤ Q) :
    let G := E.supportHistory ω
    (∫ s in (0 : ℝ)..t, phaseLoss G i m a t₀ s) ≤
        retentionCap (E.mind.η m) (E.mind.τ a) Q p ∧
      ∀ s ∈ Icc 0 t, doseKernel (phaseLoss G i m a t₀) t s ≤
        Real.exp (retentionCap (E.mind.η m) (E.mind.τ a) Q p) := by
  let G := E.supportHistory ω
  have hη : 0 < E.mind.η m := E.admission.learning_positive m
  have hτ : 0 < E.mind.τ a := E.admission.horizon_positive a
  have hp0 (s : ℝ) : 0 ≤ G.p (t₀ + s) i :=
    E.admission.presence_nonnegative _ ((G.realPath (t₀ + s)).property.2 i)
  have hpsq (s : ℝ) (hs : s ∈ Icc 0 t) : G.p (t₀ + s) i ^ 2 ≤ p^2 := by
    have := hp s hs
    have := hp0 s
    nlinarith
  have hQ0 : 0 ≤ Q := (intervalIntegral.integral_nonneg ht
    (fun s _ ↦ sq_nonneg (G.p (t₀ + s) i))).trans hQ
  have hcap : retentionCap (E.mind.η m) (E.mind.τ a) Q p =
      E.mind.η m / E.mind.τ a * Q + E.mind.η m / 2 * p^2 := by
    unfold retentionCap
    ring
  have hητ := div_nonneg hη.le hτ.le
  have hη₂ : 0 ≤ E.mind.η m / 2 := by positivity
  have hend := own_phase_exposure E ω i m a h₀ ht
  have hQmul := mul_le_mul_of_nonneg_left hQ hητ
  have hstart := mul_le_mul_of_nonneg_left (hpsq 0 ⟨le_rfl, ht⟩) hη₂
  constructor
  · rw [hend, hcap]
    have he := mul_nonneg hη₂ (sq_nonneg (G.p (t₀ + t) i))
    have he0 : G.p (t₀ + 0) i = G.p t₀ i := by rw [add_zero]
    rw [he0] at hstart
    nlinarith
  · intro s hs
    have hsEnd := own_phase_exposure E ω i m a h₀ hs.1
    have hc : Continuous (fun r : ℝ ↦ G.p (t₀ + r) i ^ 2) :=
      ((presence_continuous G i).comp (by fun_prop)).pow 2
    have hi : (∫ r in (0 : ℝ)..t, G.p (t₀ + r) i ^ 2) - (∫ r in (0 : ℝ)..s, G.p (t₀ + r) i ^ 2) =
        ∫ r in s..t, G.p (t₀ + r) i ^ 2 :=
      intervalIntegral.integral_interval_sub_left
        (hc.intervalIntegrable (μ := volume) 0 t)
        (hc.intervalIntegrable (μ := volume) 0 s)
    have hn : 0 ≤ ∫ r in s..t, G.p (t₀ + r) i ^ 2 :=
      intervalIntegral.integral_nonneg hs.2 (fun r _ ↦ sq_nonneg _)
    have hex : -(∫ r in (0 : ℝ)..t, phaseLoss G i m a t₀ r) + (∫ r in (0 : ℝ)..s, phaseLoss
      G i m a t₀ r) =
        -(E.mind.η m / E.mind.τ a) * (∫ r in s..t, G.p (t₀ + r) i ^ 2) + E.mind.η m / 2 *
          (G.p (t₀ + t) i ^ 2 - G.p (t₀ + s) i ^ 2) := by
      rw [hend, hsEnd, ← hi]
      ring
    unfold doseKernel
    rw [hex]
    apply Real.exp_le_exp.mpr
    rw [hcap]
    have htail := mul_nonneg hητ hn
    have hsq := mul_nonneg hη₂ (sq_nonneg (G.p (t₀ + s) i))
    have hlast := mul_le_mul_of_nonneg_left (hpsq t ⟨ht, le_rfl⟩) hη₂
    have hQpos := mul_nonneg hητ hQ0
    nlinarith

/-- F1.6 after any acquisition phase, throughout the original finite
history. Every return, retelling and rating contributes to these integrals. -/
theorem own_retention_lower (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (hresponse : ∀ z, E.mind.response z = z) (i : Fin N) (m : Fin n) (a : T)
    {t₀ t p Q L Jv b V : ℝ} (h₀ : 0 ≤ t₀) (ht : 0 ≤ t) (hV : 0 < V)
    (hstart : V ≤ ownValue E ω i m a t₀)
    (hp : ∀ s ∈ Icc 0 t, (E.supportHistory ω).p (t₀ + s) i ≤ p)
    (hQ : (∫ s in (0 : ℝ)..t, (E.supportHistory ω).p (t₀ + s) i ^ 2) ≤ Q)
    (hL : E.mind.η m * (∫ s in (0 : ℝ)..t, (E.supportHistory ω).p (t₀ + s) i *
      |(E.supportHistory ω).data.reward ((E.supportHistory ω).input (t₀ + s)) m +
        otherForecast (E.supportHistory ω) i m a (t₀ + s)|) ≤ L)
    (hJ : (∫ s in (0 : ℝ)..t, |phaseLoss (E.supportHistory ω) i m a t₀ s|) ≤ Jv)
    (hnoise : ∀ s ∈ Icc 0 t, |phaseNoise (E.supportHistory ω) i m a t₀ s| ≤ b) :
    retainedLower V (retentionCap (E.mind.η m) (E.mind.τ a) Q p) L Jv b ≤
      ownValue E ω i m a (t₀ + t) := by
  let G := E.supportHistory ω
  have hη : 0 < E.mind.η m := E.admission.learning_positive m
  have hforcing : (∫ s in (0 : ℝ)..t, |phaseForcing G i m a t₀ s|) ≤ L := by
    calc
      _ = E.mind.η m * (∫ s in (0 : ℝ)..t, G.p (t₀ + s) i *
          |G.data.reward (G.input (t₀ + s)) m + otherForecast G i m a (t₀ + s)|) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro s _
        have hp0 : 0 ≤ G.p (t₀ + s) i :=
          E.admission.presence_nonnegative _ ((G.realPath (t₀ + s)).property.2 i)
        change |E.mind.η m * G.p (t₀ + s) i * _| = _
        rw [abs_mul, abs_mul, abs_of_pos hη, abs_of_nonneg hp0, mul_assoc]
      _ ≤ L := hL
  have hkernel := own_retention_kernel_bounds E ω i m a h₀ ht hp hQ
  exact retention_lower ht hV.le hstart (phase_loss_integrable G i m a t₀ t)
    (phase_forcing_integrable G hresponse i m a h₀ ht)
    (by unfold phaseNoise valueNoise; fun_prop) hkernel.1 hkernel.2 hforcing hJ hnoise
    (value_kernel_between G hresponse i m a h₀ ht)

end
end MindFormal.ValueRetention
