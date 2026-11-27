import MindFormal.Chapters.Ch05.OwnNoiseToolkit.NativeValueHistory
import MindFormal.Chapters.Ch02.OwnNoiseToolkit.IntegratedClosure
set_option linter.style.header false

namespace MindFormal.ValueRetention
noncomputable section
open MeasureTheory Set OwnNoiseToolkit MatchedSaving
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Numerical training bounds. Innovation is charged by the original
all-coordinate bracket event, rather than assumed in these data. -/
structure TrainingData where
  start : ℝ
  duration : ℝ
  pLo : ℝ
  pHi : ℝ
  rate : ℝ
  KLo : ℝ
  KHi : ℝ
  start_nonneg : 0 ≤ start
  duration_nonneg : 0 ≤ duration
  presence_pos : 0 < pLo
  delivery_pos : 0 < KLo

def TrainingData.finish (A : TrainingData) : ℝ := A.start + A.duration

structure TrainingTests (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (i : Fin N) (m : Fin n) (a : T) (A : TrainingData) : Prop where
  initial_zero : ownValue E ω i m a A.start = 0
  presence : ∀ s ∈ Icc 0 A.duration,
    A.pLo ≤ (E.supportHistory ω).p (A.start + s) i ∧
      (E.supportHistory ω).p (A.start + s) i ≤ A.pHi
  derivative : ∀ s ∈ Icc 0 A.duration,
    |presenceRate (E.supportHistory ω) i (A.start + s)| ≤ A.rate
  delivery : ∀ s ∈ Icc 0 A.duration,
    A.KLo ≤ (E.supportHistory ω).data.reward ((E.supportHistory ω).input (A.start + s)) m +
      otherForecast (E.supportHistory ω) i m a (A.start + s) ∧
    (E.supportHistory ω).data.reward ((E.supportHistory ω).input (A.start + s)) m +
      otherForecast (E.supportHistory ω) i m a (A.start + s) ≤ A.KHi

def TrainingData.lower (A : TrainingData) (η τ b : ℝ) : ℝ :=
  acquiredLower (η * A.pLo * A.KLo) (acquisitionCap η τ A.pHi A.rate) A.duration b

def TrainingData.upper (A : TrainingData) (η τ b : ℝ) : ℝ :=
  acquiredUpper (η * A.pHi * A.KHi) (acquisitionCap η τ A.pHi A.rate) A.duration b

def TrainingTests.history {E : StateExperiment Ω N n T Λ J} {ω : Ω}
    {i : Fin N} {m : Fin n} {a : T} {A : TrainingData} (h : TrainingTests E ω i m a A)
    (b : ℝ) (hξ : ∀ s ∈ Icc 0 A.duration,
      |phaseNoise (E.supportHistory ω) i m a A.start s| ≤ b) : TrainingHistory E ω i m a where
  start := A.start
  duration := A.duration
  pLo := A.pLo
  pHi := A.pHi
  rate := A.rate
  KLo := A.KLo
  KHi := A.KHi
  noise := b
  start_nonneg := A.start_nonneg
  duration_nonneg := A.duration_nonneg
  presence_pos := A.presence_pos
  delivery_pos := A.delivery_pos
  initial_zero := h.initial_zero
  presence := h.presence
  derivative := h.derivative
  delivery := h.delivery
  innovation := hξ

/-- Numerical bills for the entire interval after training, including any
transition before the eventual query. Its entering value is derived. -/
structure RetentionData where
  duration : ℝ
  presenceCap : ℝ
  dose : ℝ
  delivery : ℝ
  variation : ℝ
  duration_nonneg : 0 ≤ duration

structure RetentionTests (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (i : Fin N) (m : Fin n) (a : T) (start : ℝ) (R : RetentionData) : Prop where
  presence : ∀ s ∈ Icc 0 R.duration, (E.supportHistory ω).p (start + s) i ≤ R.presenceCap
  squared_presence : (∫ s in (0 : ℝ)..R.duration,
    (E.supportHistory ω).p (start + s) i ^ 2) ≤ R.dose
  delivery_bill : E.mind.η m * (∫ s in (0 : ℝ)..R.duration,
    (E.supportHistory ω).p (start + s) i *
      |(E.supportHistory ω).data.reward ((E.supportHistory ω).input (start + s)) m +
        otherForecast (E.supportHistory ω) i m a (start + s)|) ≤ R.delivery
  variation_bill : (∫ s in (0 : ℝ)..R.duration,
    |phaseLoss (E.supportHistory ω) i m a start s|) ≤ R.variation

def RetentionTests.history {E : StateExperiment Ω N n T Λ J} {ω : Ω}
    {i : Fin N} {m : Fin n} {a : T} {start : ℝ} {R : RetentionData}
    (h : RetentionTests E ω i m a start R) (b : ℝ)
    (hξ : ∀ s ∈ Icc 0 R.duration,
      |phaseNoise (E.supportHistory ω) i m a start s| ≤ b) :
    RetentionHistory E ω i m a start where
  duration := R.duration
  presenceCap := R.presenceCap
  dose := R.dose
  delivery := R.delivery
  variation := R.variation
  noise := b
  duration_nonneg := R.duration_nonneg
  presence := h.presence
  squared_presence := h.squared_presence
  delivery_bill := h.delivery_bill
  variation_bill := h.variation_bill
  innovation := hξ

variable {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0} {B : IntegratedBox E H}

def BoxPath (B : IntegratedBox E H) (ω : Ω) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) H, InIntegratedBox B.X B.Xr B.W B.V ((E.supportHistory ω).state t)

def NoisePath (B : IntegratedBox E H) (ω : Ω) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) H, ∀ c, |(E.supportHistory ω).driver t.toNNReal c| ≤ B.allowance c

/-- Both endpoints use the same original coordinate; a later phase does
not receive a fresh independent Brownian path. -/
theorem phase_noise_bill {ω : Ω} (hn : NoisePath B ω) (i : Fin N) (m : Fin n) (a : T)
    {start duration : ℝ} (h0 : 0 ≤ start) (hd : 0 ≤ duration)
    (hH : start + duration ≤ H) :
    ∀ s ∈ Icc 0 duration, |phaseNoise (E.supportHistory ω) i m a start s| ≤
      2 * B.allowance (.inr (.inr (.inl (i,m,a)))) := by
  intro s hs
  have ht : start + s ∈ Icc (0 : ℝ) H := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have ha : start ∈ Icc (0 : ℝ) H := ⟨h0, by linarith⟩
  exact (abs_sub _ _).trans (by
    have h1 := hn (start + s) ht (.inr (.inr (.inl (i,m,a))))
    have h2 := hn start ha (.inr (.inr (.inl (i,m,a))))
    change _ ≤ _
    linarith)

/-- The indicated received training and retention histories. These tests
do not include a learned value, activity lead, category or native winner. -/
structure LearnedHistory (B : IntegratedBox E H) (i : Fin N) (m : Fin n) (a : T) where
  training : Ω → TrainingData
  retention : Ω → RetentionData
  training_tests : ∀ ω ∈ B.stream, TrainingTests E ω i m a (training ω)
  retention_tests : ∀ ω ∈ B.stream,
    RetentionTests E ω i m a (training ω).finish (retention ω)
  within : ∀ ω ∈ B.stream, (training ω).finish + (retention ω).duration ≤ H
  acquired_positive : ∀ ω ∈ B.stream,
    0 < (training ω).lower (E.mind.η m) (E.mind.τ a)
      (2 * B.allowance (.inr (.inr (.inl (i,m,a)))))

namespace LearnedHistory
variable {i : Fin N} {m : Fin n} {a : T} (L : LearnedHistory B i m a)

def start (ω : Ω) : ℝ := (L.training ω).finish + (L.retention ω).duration
def noise (_L : LearnedHistory B i m a) : ℝ :=
  2 * B.allowance (.inr (.inr (.inl (i,m,a))))
def acquired (ω : Ω) : ℝ := (L.training ω).lower (E.mind.η m) (E.mind.τ a) L.noise
def acquiredUpper (ω : Ω) : ℝ := (L.training ω).upper (E.mind.η m) (E.mind.τ a) L.noise
def retained (ω : Ω) : ℝ := retainedLower (L.acquired ω)
  (retentionCap (E.mind.η m) (E.mind.τ a) (L.retention ω).dose (L.retention ω).presenceCap)
  (L.retention ω).delivery (L.retention ω).variation L.noise
def lower (ω : Ω) (t : ℝ) : ℝ := L.retained ω - B.Kv * (t - L.start ω) - L.noise
def upper (ω : Ω) (t : ℝ) : ℝ :=
  L.acquiredUpper ω + B.Kv * (t - (L.training ω).finish) + L.noise

theorem start_nonneg (ω : Ω) : 0 ≤ L.start ω :=
  add_nonneg (add_nonneg (L.training ω).start_nonneg
    (L.training ω).duration_nonneg) (L.retention ω).duration_nonneg

/-- Zero-start acquisition feeds the later phase, and its original noise
allowances are supplied by the full finite-bracket event. -/
theorem endpoints (hresponse : ∀ z, E.mind.response z = z) {ω : Ω}
    (hω : ω ∈ B.stream) (hn : NoisePath B ω) :
    L.acquired ω ≤ ownValue E ω i m a (L.training ω).finish ∧
      ownValue E ω i m a (L.training ω).finish ≤ L.acquiredUpper ω ∧
      L.retained ω ≤ ownValue E ω i m a (L.start ω) := by
  have hf0 := add_nonneg (L.training ω).start_nonneg (L.training ω).duration_nonneg
  have htrainH : (L.training ω).finish ≤ H :=
    (le_add_of_nonneg_right (L.retention ω).duration_nonneg).trans (L.within ω hω)
  let A := (L.training_tests ω hω).history L.noise
    (phase_noise_bill hn i m a (L.training ω).start_nonneg
      (L.training ω).duration_nonneg htrainH)
  let R := (L.retention_tests ω hω).history L.noise
    (phase_noise_bill hn i m a hf0 (L.retention ω).duration_nonneg (L.within ω hω))
  exact own_acquired_retained E ω hresponse i m a A R (L.acquired_positive ω hω)

/-- A complete III drift bill propagates the learned interval through the
rating phase. No final event activity or confidence is a premise. -/
theorem value_bounds (hresponse : ∀ z, E.mind.response z = z) {ω : Ω}
    (hgood : E.own.data.toPhysicalNoiseData.Good ω) (hω : ω ∈ B.stream)
    (hb : BoxPath B ω) (hn : NoisePath B ω) {t : ℝ}
    (ht : t ∈ Icc (L.start ω) H) :
    L.lower ω t ≤ ownValue E ω i m a t ∧ ownValue E ω i m a t ≤ L.upper ω t := by
  have hep := L.endpoints hresponse hω hn
  let G := E.supportHistory ω
  have change_bound (r : ℝ) (hr : 0 ≤ r) (hrt : r ≤ t) :
      |ownValue E ω i m a t - ownValue E ω i m a r| ≤ B.Kv * (t - r) + L.noise := by
    have hv := G.coord_bound_from (.inr (.inr (.inl (i,m,a)))) rfl hr hrt
      (K := B.Kv) (fun s hs ↦ B.value_cap (G.realPath s)
        (hb s ⟨hr.trans hs.1.le,hs.2.le.trans ht.2⟩) _ _ (G.input_nonneg s)
        (B.input_mem hgood hω ⟨hr.trans hs.1.le,hs.2.le.trans ht.2⟩) (G.pulse_mem s) i m a)
    have hξ := phase_noise_bill hn i m a hr (sub_nonneg.mpr hrt)
      (show r + (t - r) ≤ H by linarith [ht.2]) (t - r) ⟨sub_nonneg.mpr hrt,le_rfl⟩
    unfold phaseNoise valueNoise at hξ
    rw [add_sub_cancel] at hξ
    exact hv.trans (add_le_add le_rfl hξ)
  have hr := change_bound (L.start ω) (L.start_nonneg ω) ht.1
  have hf := change_bound (L.training ω).finish
    (add_nonneg (L.training ω).start_nonneg (L.training ω).duration_nonneg)
    ((le_add_of_nonneg_right (L.retention ω).duration_nonneg).trans ht.1)
  constructor
  · unfold lower
    linarith [(abs_le.mp hr).1,hep.2.2]
  · unfold upper
    linarith [(abs_le.mp hf).2,hep.2.1]

end LearnedHistory
end
end MindFormal.ValueRetention
