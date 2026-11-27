import MindFormal.Example.CompanionExchange.Reference
import MindFormal.Run.A695LearningValue.DirectActivity
import MindFormal.Tools.CompanionExchange.Convolution

set_option linter.style.header false

namespace MindFormal.CompanionExchange
noncomputable section
open Set MeasureTheory ReceiptTiming CountableContinuationRepair
open A617Market.Prepared
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Primitive equations, the printed preparation, and the received packet.
There is no successful tube, comparison, clock decision or event in this record. -/
structure ExchangePath (ε K : ℝ) where
  sharp : SharpPath 4 2 Unit Unit
  data : sharp.data = (ReceiptTiming.mind ε).drift
  initial : sharp.state 0 = entering.val
  delivery : ℝ → Fin 2 → ℝ
  delivery_bounds : ∀ t d, 0 ≤ delivery t d ∧ delivery t d ≤ 1
  delivery_fixed : ∀ t ∈ Ioc 0 (10 : ℝ),
    delivery t = A617Market.Acquired.comparisonDelivery K t
  input : ∀ t ∈ Icc 0 (10 : ℝ),
    sharp.input t = factoredInput ε (delivery t) (singleCue a)
  noise : C(ℝ, MindState Content 2 Unit Unit)
  noise_id : ∀ t ∈ Icc 0 (11 : ℝ), noise t = sharp.driver t.toNNReal

def ExchangePath.state {ε K : ℝ} (R : ExchangePath ε K) := R.sharp.state
def ExchangePath.pulse {ε K : ℝ} (R : ExchangePath ε K) := R.sharp.pulse
def ExchangePath.drift {ε K : ℝ} (R : ExchangePath ε K) (t : ℝ) :=
  assembledDrift R.sharp.data (R.sharp.input t) (R.pulse t) (R.state t)

theorem ExchangePath.state_continuous {ε K : ℝ} (R : ExchangePath ε K) :
    Continuous R.state := R.sharp.state.continuous

theorem ExchangePath.state_zero {ε K : ℝ} (R : ExchangePath ε K) :
    R.state 0 = entering.val := R.initial

theorem ExchangePath.state_physical {ε K : ℝ} (R : ExchangePath ε K) (t : ℝ) :
    PhysicalMindState (R.state t) := R.sharp.physical t

theorem ExchangePath.noise_continuous {ε K : ℝ} (R : ExchangePath ε K) :
    Continuous R.noise := R.noise.continuous

theorem ExchangePath.noise_zero {ε K : ℝ} (R : ExchangePath ε K) : R.noise 0 = 0 := by
  rw [R.noise_id 0 (by norm_num), Real.toNNReal_zero, R.sharp.driver_zero]

theorem ExchangePath.pulse_bounds {ε K : ℝ} (R : ExchangePath ε K) (t : ℝ) (i : Content) :
    0 ≤ R.pulse t i ∧ R.pulse t i ≤ 1 := by
  have h := R.sharp.pulse_mem t i
  rcases h with h | h <;> simp_all [ExchangePath.pulse]

theorem ExchangePath.coordinate_integrable {ε K : ℝ} (R : ExchangePath ε K)
    (c : Coord) {t : ℝ} (ht : t ∈ Icc 0 (11 : ℝ)) :
    IntervalIntegrable (fun s ↦ R.drift s c) volume 0 t :=
  R.sharp.drift_integrable c le_rfl ht.1

theorem ExchangePath.coordinate_equation {ε K : ℝ} (R : ExchangePath ε K)
    (c : Coord) (hc : mindFloor c = false) {t : ℝ} (ht : t ∈ Icc 0 (11 : ℝ)) :
    R.state t c = entering.val c + (∫ s in (0 : ℝ)..t, R.drift s c) + R.noise t c := by
  have h := R.sharp.increment c hc le_rfl ht.1
  rw [Real.toNNReal_zero, R.sharp.driver_zero, Pi.zero_apply, sub_zero,
    ← R.noise_id t ht, R.initial] at h
  change R.state t c - entering.val c =
    (∫ s in (0 : ℝ)..t, R.drift s c) + R.noise t c at h
  linarith

theorem ExchangePath.drift_factored {ε K : ℝ} (R : ExchangePath ε K) (hε : 0 < ε)
    {t : ℝ} (ht : t ∈ Icc 0 (10 : ℝ)) :
    R.drift t = factoredDrift (ε, R.delivery t, singleCue a, R.pulse t, R.state t) := by
  unfold ExchangePath.drift
  rw [R.data, R.input t ht]
  exact factored_actual hε _ _ _ _ (R.state_physical t)

theorem ExchangePath.input_bounds {ε K : ℝ} (R : ExchangePath ε K)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (t : ℝ) :
    (∀ i, 0 ≤ factoredInput ε (R.delivery t) (singleCue a) i ∧
      factoredInput ε (R.delivery t) (singleCue a) i ≤ 1) ∧
    (∀ i, |factoredInput ε (R.delivery t) (singleCue a) i - singleCue a i| ≤ ε) := by
  have hd := R.delivery_bounds t
  constructor
  · intro i
    fin_cases i <;> norm_num [factoredInput, singleCue, a]
    · exact ⟨mul_nonneg hε (hd 0).1,
        (mul_le_mul_of_nonneg_left (hd 0).2 hε).trans (by simpa using hε1)⟩
    · exact ⟨mul_nonneg hε (hd 1).1,
        (mul_le_mul_of_nonneg_left (hd 1).2 hε).trans (by simpa using hε1)⟩
  · intro i
    fin_cases i <;> norm_num [factoredInput, singleCue, a]
    · exact hε
    · exact hε
    · rw [abs_of_nonneg hε, abs_of_nonneg (hd 0).1]
      nlinarith [(hd 0).2]
    · rw [abs_of_nonneg hε, abs_of_nonneg (hd 1).1]
      nlinarith [(hd 1).2]

theorem ExchangePath.target_factored {ε K : ℝ} (R : ExchangePath ε K)
    (hε : 0 < ε)
    {t : ℝ} (ht : t ∈ Icc 0 (10 : ℝ)) (i : Content) :
    R.sharp.target i t = normalizedTarget 1 (1/10)
      (assembledInputs (factoredData ε (R.delivery t))
        (factoredInput ε (R.delivery t) (singleCue a)) (R.pulse t) (R.state t)) i := by
  have hh := congrFun (R.drift_factored hε ht) (.inr (.inl i))
  have hν : R.sharp.data.activity.ν = 1 := by
    rw [R.data]
    norm_num [ReceiptTiming.mind, EquationInstance.drift, RationalMind.toInstance,
      ReceiptTiming.data]
  change R.sharp.data.activity.ν * (R.sharp.target i t - mindActivity (R.state t) i) =
    (factoredData ε (R.delivery t)).activity.ν *
      (normalizedTarget (factoredData ε (R.delivery t)).activity.σ
        (factoredData ε (R.delivery t)).activity.g (assembledInputs _ _ _ _) i -
          mindActivity (R.state t) i) at hh
  norm_num only [hν, factoredData, ReceiptTiming.mind, EquationInstance.drift,
    RationalMind.toInstance, ReceiptTiming.data, Rat.cast_one, Rat.cast_div,
    Rat.cast_ofNat, one_mul] at hh
  change R.sharp.target i t - mindActivity (R.state t) i =
    normalizedTarget 1 (1/10) (assembledInputs (factoredData ε (R.delivery t))
      (factoredInput ε (R.delivery t) (singleCue a)) (R.pulse t) (R.state t)) i -
        mindActivity (R.state t) i at hh
  linarith

end
end MindFormal.CompanionExchange
