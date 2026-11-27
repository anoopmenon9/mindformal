import MindFormal.Chapters.Ch05.OwnNoiseToolkit.NativeValueMargins
set_option linter.style.header false

/-! F1.7 is an explicitly held comparison, with its exact native - path
identification under the named holds. It is not a stationary whole mind. -/
namespace MindFormal.ValueRetention
noncomputable section
open MeasureTheory Filter Topology Set OwnNoiseToolkit
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

def heldValue (initial η τ p K t : ℝ) : ℝ :=
  τ * K / p + (initial - τ * K / p) * Real.exp (-η * p^2 * t / τ)

/-- Constant presence, zero other forecast, constant primary delivery,
and zero original phase innovation give exactly the source's held solution. -/
theorem own_held_value (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (hresponse : ∀ z, E.mind.response z = z) (i : Fin N) (m : Fin n) (a : T)
    {t₀ t p K : ℝ} (h₀ : 0 ≤ t₀) (ht : 0 ≤ t) (hp0 : 0 < p)
    (hp : ∀ s ∈ Icc 0 t, (E.supportHistory ω).p (t₀ + s) i = p)
    (hdelivery : ∀ s ∈ Icc 0 t,
      (E.supportHistory ω).data.reward ((E.supportHistory ω).input (t₀ + s)) m = K)
    (hother : ∀ s ∈ Icc 0 t, otherForecast (E.supportHistory ω) i m a (t₀ + s) = 0)
    (hnoise : ∀ s ∈ Icc 0 t, phaseNoise (E.supportHistory ω) i m a t₀ s = 0) :
    ownValue E ω i m a (t₀ + t) = heldValue (ownValue E ω i m a t₀)
      (E.mind.η m) (E.mind.τ a) p K t := by
  let G := E.supportHistory ω
  let α := E.mind.η m / E.mind.τ a * p^2
  have hη : 0 < E.mind.η m := E.admission.learning_positive m
  have hτ : 0 < E.mind.τ a := E.admission.horizon_positive a
  have hα : 0 < α := mul_pos (div_pos hη hτ) (sq_pos_of_pos hp0)
  have hU (r : ℝ) (hr : r ∈ Icc 0 t) :
      (∫ s in (0 : ℝ)..r, phaseLoss G i m a t₀ s) = α * r := by
    have he := own_phase_exposure E ω i m a h₀ hr.1
    change (∫ s in (0 : ℝ)..r, phaseLoss G i m a t₀ s) =
      E.mind.η m / E.mind.τ a * (∫ s in (0 : ℝ)..r, G.p (t₀ + s) i ^ 2) -
        E.mind.η m / 2 * (G.p (t₀ + r) i ^ 2 - G.p t₀ i ^ 2) at he
    have hi : (∫ s in (0 : ℝ)..r, G.p (t₀ + s) i ^ 2) = r * p^2 := by
      calc
        _ = ∫ _s in (0 : ℝ)..r, p^2 := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [uIcc_of_le hr.1] at hs
          dsimp only
          rw [hp s ⟨hs.1, hs.2.trans hr.2⟩]
        _ = _ := by simp
    rw [hi, hp r hr, show G.p t₀ i = p by simpa only [add_zero] using hp 0 ⟨le_rfl, ht⟩] at he
    change (∫ s in (0 : ℝ)..r, phaseLoss G i m a t₀ s) = _ at he
    rw [he]
    dsimp [α]
    ring
  have hkernel (s : ℝ) (hs : s ∈ Icc 0 t) :
      doseKernel (phaseLoss G i m a t₀) t s = Real.exp (-α * (t - s)) := by
    unfold doseKernel
    rw [hU t ⟨ht, le_rfl⟩, hU s hs]
    congr 1
    ring
  have hforcing (s : ℝ) (hs : s ∈ Icc 0 t) :
      phaseForcing G i m a t₀ s = E.mind.η m * p * K := by
    change E.mind.η m * G.p (t₀ + s) i * (G.data.reward (G.input (t₀ + s)) m +
      otherForecast G i m a (t₀ + s)) = _
    rw [hp s hs, hdelivery s hs, hother s hs, add_zero]
  have hI : (∫ s in (0 : ℝ)..t,
      doseKernel (phaseLoss G i m a t₀) t s * phaseForcing G i m a t₀ s) =
      (E.mind.η m * p * K) / α * (1 - Real.exp (-α * t)) := by
    rw [← integral_decay α (E.mind.η m * p * K) t hα]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    dsimp only
    rw [hkernel s hs, hforcing s hs]
  have hN : (∫ s in (0 : ℝ)..t,
      doseKernel (phaseLoss G i m a t₀) t s * phaseLoss G i m a t₀ s * phaseNoise G i m a
        t₀ s) = 0 := by
    calc
      _ = ∫ _s in (0 : ℝ)..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ht] at hs
        dsimp only
        rw [hnoise s hs, mul_zero]
      _ = 0 := by simp
  have he := value_kernel_between G hresponse i m a h₀ ht
  rw [hI, hnoise t ⟨ht, le_rfl⟩, hN, sub_self, add_zero] at he
  unfold doseRetention at he
  rw [hU t ⟨ht, le_rfl⟩] at he
  change mindValue (G.state (t₀ + t)) i m a =
    heldValue (mindValue (G.state t₀) i m a) (E.mind.η m) (E.mind.τ a) p K t
  rw [he]
  have hratio : (E.mind.η m * p * K) / α = E.mind.τ a * K / p := by
    dsimp [α]
    field_simp [hη.ne', hτ.ne', hp0.ne']
  have hex : -(α * t) = -E.mind.η m * p^2 * t / E.mind.τ a := by dsimp [α]; ring
  have hex' : -α * t = -E.mind.η m * p^2 * t / E.mind.τ a := by dsimp [α]; ring
  rw [hratio, hex, hex']
  unfold heldValue
  ring

/-- Higher constant delivery strictly raises the held value after positive
time. This comparison holds the other coefficients and starting value. -/
theorem heldValue_delivery_strict {initial η τ p K₁ K₂ t : ℝ}
    (hη : 0 < η) (hτ : 0 < τ) (hp : 0 < p) (ht : 0 < t) (hK : K₁ < K₂) :
    heldValue initial η τ p K₁ t < heldValue initial η τ p K₂ t := by
  have he : Real.exp (-η * p^2 * t / τ) < 1 := Real.exp_lt_one_iff.mpr (by
    have h := neg_neg_of_pos (div_pos (mul_pos (mul_pos hη (sq_pos_of_pos hp)) ht) hτ)
    convert h using 1
    ring)
  have hh : 0 < (τ / p) * (K₂ - K₁) * (1 - Real.exp (-η * p^2 * t / τ)) :=
    mul_pos (mul_pos (div_pos hτ hp) (sub_pos.mpr hK)) (sub_pos.mpr he)
  unfold heldValue
  simp only [div_eq_mul_inv] at hh ⊢
  nlinarith

/-- The deviation from the held equilibrium decays with the squared
presence dose. Changing presence also changes this equilibrium when K ≠ 0. -/
theorem heldValue_deviation (initial η τ p K t : ℝ) :
    |heldValue initial η τ p K t - τ * K / p| =
      |initial - τ * K / p| * Real.exp (-η * p^2 * t / τ) := by
  unfold heldValue
  rw [add_sub_cancel_left, abs_mul, abs_of_pos (Real.exp_pos _)]

theorem heldValue_limit {initial η τ p K : ℝ}
    (hη : 0 < η) (hτ : 0 < τ) (hp : 0 < p) :
    Tendsto (heldValue initial η τ p K) atTop (𝓝 (τ * K / p)) := by
  have hα : 0 < η * p^2 / τ := div_pos (mul_pos hη (sq_pos_of_pos hp)) hτ
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Filter.Tendsto.const_mul_atTop hα tendsto_id)
  have he : (fun t : ℝ ↦ Real.exp (-η * p^2 * t / τ)) =
      fun t ↦ Real.exp (-((η * p^2 / τ) * t)) := by
    funext t
    congr 1
    ring
  have ht' : Tendsto (fun t : ℝ ↦ Real.exp (-η * p^2 * t / τ)) atTop (𝓝 0) := by
    rw [he]
    exact ht
  have h := (tendsto_const_nhds :
    Tendsto (fun _ : ℝ ↦ τ * K / p) atTop (𝓝 (τ * K / p))).add
      (ht'.const_mul (initial - τ * K / p))
  change Tendsto (fun t : ℝ ↦ τ * K / p +
    (initial - τ * K / p) * Real.exp (-η * p^2 * t / τ)) atTop (𝓝 (τ * K / p))
  simpa only [mul_zero, add_zero] using h

end
end MindFormal.ValueRetention
