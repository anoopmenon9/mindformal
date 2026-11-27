import MindFormal.Chapters.Ch08.ValueTransfer
import MindFormal.Chapters.Ch08.ValueWriter
import MindFormal.Chapters.Ch04.ValueWrites
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Complete prediction and the three finite calibrated signal windows of VI4.
The application supplies local coefficient bounds, not an actual signal sign.
The existing StateLearning corridor supplies the one event on the mind's own noise. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators Topology

namespace SignalWindows

/-- VI4.1: complete effective prediction, including D4's presence velocity. -/
def prediction {N n : ℕ} {T Λ : Type*} [Fintype Λ]
    (d : MindDriftData (Fin N) n T Λ) (s : MindState (Fin N) n T Λ)
    (a : T) (b : Fin n) : ℝ :=
  ∑ j, (d.presence (mindTrace s j) / d.τ a - assembledPresenceRate d s j) *
    mindValue s j b a

theorem residual_eq {N n : ℕ} {T Λ : Type*} [Fintype Λ]
    (d : MindDriftData (Fin N) n T Λ) (u : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (a : T) (b : Fin n) :
    assembledResidual d u s a b = d.reward u b - prediction d s a b := by
  simp only [assembledResidual, prediction, sub_mul, Finset.sum_sub_distrib]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The declared phasic firing calibration, in surprise units before gain. -/
def firing (C : StateLearning Ω N n T Λ J) (a : T) (b : Fin n)
    (calibration : Ω → ℝ → ℝ) (R0 g : ℝ) (z : Ω) (t : ℝ) : ℝ :=
  R0 + g * (assembledResidual C.run.data.toPhysicalNoiseData.data
    ((C.run.data.toPhysicalNoiseData.globalData z).input t)
    ((C.run.data.toPhysicalNoiseData.globalData z).state t) a b + calibration z t)

/-- The complete read error is LQ times the computed full-state corridor error,
plus delivery mismatch and calibration error. Local bounds are tested at every
physical state in the corridor, and the actual input is the returned native input. -/
theorem error (C : StateLearning Ω N n T Λ J) (hC : C.Contained)
    (hu : C.control.εu = 0) (a : T) (b : Fin n) (window : Ω → Set ℝ)
    (within : ∀ z, window z ⊆ Icc 0 (C.horizon : ℝ))
    {LQ dK dread : ℝ} (hLQ : 0 ≤ LQ)
    (local_bound : ∀ z ∈ C.run.good, ∀ t ∈ window z,
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s - C.run.refState z t‖ ≤ C.run.control.error →
      |prediction C.run.data.toPhysicalNoiseData.data s a b -
        prediction C.run.data.toPhysicalNoiseData.data (C.run.refState z t) a b| ≤
        LQ * ‖s - C.run.refState z t‖)
    (delivery : ∀ z ∈ C.run.good, ∀ t ∈ window z,
      |C.run.data.toPhysicalNoiseData.data.reward
        ((C.run.data.toPhysicalNoiseData.globalData z).input t) b -
        C.run.data.toPhysicalNoiseData.data.reward ((C.reference z).input t) b| ≤ dK)
    (calibration : Ω → ℝ → ℝ)
    (calibration_bound : ∀ z ∈ C.run.good, ∀ t ∈ window z, |calibration z t| ≤ dread) :
    MeasurableSet C.run.good ∧
    1 - C.run.control.failure ≤ C.run.data.μ.real C.run.good ∧
    (∀ᵐ z ∂C.run.data.μ, z ∈ C.run.good → C.experiment.OnOwnNoise z C.horizon) ∧
    ∀ z ∈ C.run.good, ∀ t ∈ window z,
      |assembledResidual C.run.data.toPhysicalNoiseData.data
        ((C.run.data.toPhysicalNoiseData.globalData z).input t)
        ((C.run.data.toPhysicalNoiseData.globalData z).state t) a b + calibration z t -
        C.run.refSurprise z a b t| ≤ LQ * C.run.control.error + dK + dread := by
  obtain ⟨hm,hp,ho,hx⟩ := C.own_tube hC hu
  refine ⟨hm,hp,ho,fun z hz t ht ↦ ?_⟩
  let G := C.run.data.toPhysicalNoiseData.globalData z
  have hd := (hx z hz t (within z ht)).1
  have hq := (local_bound z hz t ht (G.state t) (G.realPath t).property hd).trans
    (mul_le_mul_of_nonneg_left hd hLQ)
  have hk := delivery z hz t ht
  have hc := calibration_bound z hz t ht
  change |assembledResidual _ _ _ a b + _ - assembledResidual _ _ _ a b| ≤ _
  rw [residual_eq, residual_eq]
  change |(C.run.data.toPhysicalNoiseData.data.reward (G.input t) b -
    prediction C.run.data.toPhysicalNoiseData.data (G.state t) a b) + calibration z t -
    (C.run.data.toPhysicalNoiseData.data.reward ((C.reference z).input t) b -
    prediction C.run.data.toPhysicalNoiseData.data (C.run.refState z t) a b)| ≤ _
  have h := (abs_add_le
    (C.run.data.toPhysicalNoiseData.data.reward (G.input t) b -
      C.run.data.toPhysicalNoiseData.data.reward ((C.reference z).input t) b -
      (prediction C.run.data.toPhysicalNoiseData.data (G.state t) a b -
        prediction C.run.data.toPhysicalNoiseData.data (C.run.refState z t) a b))
    (calibration z t)).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add hk hq)) hc)
  convert h using 1 <;> congr 1 <;> ring

/-- VI4.4 cue window: the complete reference burst exceeds the complete
read error. Positive calibration transfers its strict sign and nonnegative range. -/
theorem positive {C : StateLearning Ω N n T Λ J} {a : T} {b : Fin n}
    {window : Ω → Set ℝ} {calibration : Ω → ℝ → ℝ} {E R0 g : ℝ}
    (herror : ∀ z ∈ C.run.good, ∀ t ∈ window z,
      |assembledResidual C.run.data.toPhysicalNoiseData.data
        ((C.run.data.toPhysicalNoiseData.globalData z).input t)
        ((C.run.data.toPhysicalNoiseData.globalData z).state t) a b + calibration z t -
        C.run.refSurprise z a b t| ≤ E)
    (baseline : 0 ≤ R0) (gain : 0 < g)
    (margin : ∀ z ∈ C.run.good, ∀ t ∈ window z, E < C.run.refSurprise z a b t) :
    ∀ z ∈ C.run.good, ∀ t ∈ window z,
      R0 < R0 + g * (assembledResidual C.run.data.toPhysicalNoiseData.data
        ((C.run.data.toPhysicalNoiseData.globalData z).input t)
        ((C.run.data.toPhysicalNoiseData.globalData z).state t) a b + calibration z t) ∧
      0 ≤ R0 + g * (assembledResidual C.run.data.toPhysicalNoiseData.data
        ((C.run.data.toPhysicalNoiseData.globalData z).input t)
        ((C.run.data.toPhysicalNoiseData.globalData z).state t) a b + calibration z t) := by
  intro z hz t ht
  have hs := (sign_of_margin (herror z hz t ht)).1 (margin z hz t ht)
  have hg := mul_pos gain hs
  constructor <;> linarith

/-- VI4.4 delivered window: small complete surprise transfers to a finite
recording tolerance. The baseline range test also proves a nonnegative firing rate. -/
theorem small {C : StateLearning Ω N n T Λ J} {a : T} {b : Fin n}
    {window : Ω → Set ℝ} {calibration : Ω → ℝ → ℝ} {E R0 g a0 : ℝ}
    (herror : ∀ z ∈ C.run.good, ∀ t ∈ window z,
      |assembledResidual C.run.data.toPhysicalNoiseData.data
        ((C.run.data.toPhysicalNoiseData.globalData z).input t)
        ((C.run.data.toPhysicalNoiseData.globalData z).state t) a b + calibration z t -
        C.run.refSurprise z a b t| ≤ E)
    (gain : 0 < g) (range : g * a0 ≤ R0)
    (margin : ∀ z ∈ C.run.good, ∀ t ∈ window z, |C.run.refSurprise z a b t| + E < a0) :
    ∀ z ∈ C.run.good, ∀ t ∈ window z,
      |(R0 + g * (assembledResidual C.run.data.toPhysicalNoiseData.data
        ((C.run.data.toPhysicalNoiseData.globalData z).input t)
        ((C.run.data.toPhysicalNoiseData.globalData z).state t) a b + calibration z t)) - R0| <
        g * a0 ∧
      0 ≤ R0 + g * (assembledResidual C.run.data.toPhysicalNoiseData.data
        ((C.run.data.toPhysicalNoiseData.globalData z).input t)
        ((C.run.data.toPhysicalNoiseData.globalData z).state t) a b + calibration z t) := by
  intro z hz t ht
  have hs := (abs_le.mp (herror z hz t ht))
  have hm := margin z hz t ht
  have ha : |assembledResidual C.run.data.toPhysicalNoiseData.data
      ((C.run.data.toPhysicalNoiseData.globalData z).input t)
      ((C.run.data.toPhysicalNoiseData.globalData z).state t) a b + calibration z t| < a0 := by
    refine lt_of_le_of_lt ?_ hm
    simpa only [sub_add_cancel] using
      ((abs_add_le (_ - C.run.refSurprise z a b t) (C.run.refSurprise z a b t)).trans
        (add_le_add (herror z hz t ht) le_rfl)).trans_eq (add_comm E _)
  have hmul := mul_lt_mul_of_pos_left ha gain
  have hl := (abs_lt.mp ha).1
  constructor
  · simpa only [add_sub_cancel_left, abs_mul, abs_of_pos gain] using hmul
  · nlinarith

/-- VI4.4 omission window: actual delivery is zero; prediction exceeds the
state/read error. A lower firing-range margin proves a nonnegative dip. -/
theorem negative {C : StateLearning Ω N n T Λ J} {a : T} {b : Fin n}
    {window : Ω → Set ℝ} {calibration : Ω → ℝ → ℝ} {E R0 g : ℝ}
    (herror : ∀ z ∈ C.run.good, ∀ t ∈ window z,
      |assembledResidual C.run.data.toPhysicalNoiseData.data
        ((C.run.data.toPhysicalNoiseData.globalData z).input t)
        ((C.run.data.toPhysicalNoiseData.globalData z).state t) a b + calibration z t -
        C.run.refSurprise z a b t| ≤ E)
    (gain : 0 < g)
    (omission : ∀ z ∈ C.run.good, ∀ t ∈ window z,
      C.run.data.toPhysicalNoiseData.data.reward ((C.reference z).input t) b = 0)
    (margin : ∀ z ∈ C.run.good, ∀ t ∈ window z,
      E < prediction C.run.data.toPhysicalNoiseData.data (C.run.refState z t) a b)
    (range : ∀ z ∈ C.run.good, ∀ t ∈ window z,
      0 ≤ R0 + g * (C.run.refSurprise z a b t - E)) :
    ∀ z ∈ C.run.good, ∀ t ∈ window z,
      R0 + g * (assembledResidual C.run.data.toPhysicalNoiseData.data
        ((C.run.data.toPhysicalNoiseData.globalData z).input t)
        ((C.run.data.toPhysicalNoiseData.globalData z).state t) a b + calibration z t) < R0 ∧
      0 ≤ R0 + g * (assembledResidual C.run.data.toPhysicalNoiseData.data
        ((C.run.data.toPhysicalNoiseData.globalData z).input t)
        ((C.run.data.toPhysicalNoiseData.globalData z).state t) a b + calibration z t) := by
  intro z hz t ht
  have hr : C.run.refSurprise z a b t < -E := by
    change assembledResidual _ _ _ a b < _
    rw [residual_eq]
    change C.run.data.toPhysicalNoiseData.data.reward ((C.reference z).input t) b - _ < _
    rw [omission z hz t ht, zero_sub]
    exact neg_lt_neg (margin z hz t ht)
  have hs := (sign_of_margin (herror z hz t ht)).2 hr
  have hd := (abs_le.mp (herror z hz t ht)).1
  have hg := mul_neg_of_pos_of_neg gain hs
  constructor
  · linarith
  · nlinarith [range z hz t ht]

end SignalWindows
end
end MindFormal
