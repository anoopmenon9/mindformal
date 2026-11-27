import MindFormal.Tools.JudgmentMargins.Calculus
import MindFormal.Tools.PiecewiseComparison
import MindFormal.Equations.ComparisonLoad
import MindFormal.Equations.AdmittedMind
set_option linter.style.header false

/-! J14 is conditional on the valid J13 enclosure. The run projection below
keeps the actual complete state. Its calculus works for every such path,
including countably driven native paths; it imposes no new dynamical hold. -/
namespace MindFormal.JudgmentMargins
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {Ω : Type*} {N n : ℕ} {T Λ J : Type*}

/-- Independently specified J13 comparison data. Every load vector runs over
the complete content catalogue. Only the comparison is piecewise held. -/
structure Comparison (I : EquationInstance N n T Λ J) (H : ℝ≥0) where
  cells : ℕ
  cut : ℕ → ℝ
  ordered : Monotone cut
  first : cut 0 = 0
  last : cut cells = H
  load : ℕ → Fin N → ℝ
  load_nonneg : ∀ k i, 0 ≤ load k i
  loadError : ℕ → Fin N → ℝ
  start : Fin N → ℝ
  startError : Fin N → ℝ
  noiseAllowance : Fin N → ℝ
  noise_nonneg : ∀ i, 0 ≤ noiseAllowance i

namespace Comparison
variable {I : EquationInstance N n T Λ J} {H : ℝ≥0} (C : Comparison I H)

def reference (i : Fin N) (t : ℝ≥0) : ℝ :=
  piecewiseComparison I.activity.ν (C.start i) C.cut
    (fun k ↦ normalizedTarget I.activity.σ I.activity.g (C.load k) i) C.cells t

/-- Full printed bill, including initial uncertainty, complete-pool errors
and the four-excursion reflected-noise allowance. -/
def error (i : Fin N) (t : ℝ≥0) : ℝ :=
  Real.exp (-I.activity.ν * t) * C.startError i +
    (∑ k ∈ Finset.range C.cells,
      comparisonWeight I.activity.ν t (C.cut k) (C.cut (k + 1)) *
        comparisonTargetError I.activity.σ (C.load k) (C.loadError k) i) +
    4 * C.noiseAllowance i

end Comparison

/-- A view of an existing run on its original ground, with a computed
comparison for each preparation. The full state is retained, not a fitted
response map. No existence or enclosure is asserted by this data structure. -/
structure Run (Ω : Type*) (N n : ℕ) (T Λ J : Type*) where
  mind : EquationInstance N n T Λ J
  state : Ω → ℝ≥0 → MindState (Fin N) n T Λ
  horizon : ℝ≥0
  comparison : Ω → Comparison mind horizon

namespace Run
variable (R : Run Ω N n T Λ J)

def activity (ω : Ω) (t : ℝ≥0) (i : Fin N) : ℝ := mindActivity (R.state ω t) i
def reference (ω : Ω) (t : ℝ≥0) (i : Fin N) : ℝ := (R.comparison ω).reference i t
def error (ω : Ω) (t : ℝ≥0) (i : Fin N) : ℝ := (R.comparison ω).error i t
def read (χ : ℝ) (ω : Ω) (t : ℝ≥0) (i : Fin N) : ℝ := R.activity ω t i / χ
def aware (ω : Ω) (t : ℝ≥0) (bar : ℝ) : Set (Fin N) := {i | bar ≤ R.activity ω t i}

/-- The printed valid-enclosure hypothesis, at activity level, before any
contrast, calibration or threshold consequence. `μ` is the original ground
or a declared coupling of those grounds; `ε` is its full run-failure bill. -/
def ValidEnclosure [MeasurableSpace Ω] (μ : Measure Ω) (ε : ℝ) : Prop :=
  ∃ good : Set Ω, MeasurableSet good ∧ 1 - ε ≤ μ.real good ∧
    ∀ ω ∈ good, ∀ t ≤ R.horizon, ∀ i,
      |R.activity ω t i - R.reference ω t i| ≤ R.error ω t i

theorem read_error {χ : ℝ} (hχ : 0 < χ) {ω : Ω} {t : ℝ≥0} {i : Fin N}
    (he : |R.activity ω t i - R.reference ω t i| ≤ R.error ω t i) :
    |R.read χ ω t i - R.reference ω t i / χ| ≤ R.error ω t i / χ := by
  rw [read, ← sub_div, abs_div, abs_of_pos hχ]
  exact div_le_div_of_nonneg_right he hχ.le

theorem calibration_event [MeasurableSpace Ω] (μ : Measure Ω) (δ : ℝ)
    (hvalid : R.ValidEnclosure μ δ) (χ : ℝ) (hχ : 0 < χ)
    (p : Fin N → ℝ) (ε : ℝ) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - δ ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ t ≤ R.horizon, ∀ i,
        (|R.reference ω t i / χ - p i| + R.error ω t i / χ ≤ ε →
          |R.read χ ω t i - p i| ≤ ε) ∧
        (ε < |R.reference ω t i / χ - p i| - R.error ω t i / χ →
          ε < |R.read χ ω t i - p i|) := by
  obtain ⟨good, hm, hp, he⟩ := hvalid
  refine ⟨good, hm, hp, fun ω hω t ht i ↦ ?_⟩
  have herr := R.read_error hχ (he ω hω t ht i)
  exact ⟨calibration_accuracy herr, calibration_inaccuracy herr⟩

theorem awareness_event [MeasurableSpace Ω] (μ : Measure Ω) (δ : ℝ)
    (hvalid : R.ValidEnclosure μ δ) (bar : ℝ) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - δ ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ t ≤ R.horizon,
        {i | bar + R.error ω t i ≤ R.reference ω t i} ⊆ R.aware ω t bar ∧
        R.aware ω t bar ⊆ {i | bar - R.error ω t i ≤ R.reference ω t i} := by
  obtain ⟨good, hm, hp, he⟩ := hvalid
  exact ⟨good, hm, hp, fun ω hω t ht ↦
    threshold_sandwich _ _ _ bar (he ω hω t ht)⟩

end Run

namespace Battery
variable {A Ω : Type*} [Fintype A] [MeasurableSpace Ω]
  {N n : A → ℕ} {T Λ J : A → Type*}
  (R : (a : A) → Run Ω (N a) (n a) (T a) (Λ a) (J a))
  (label : (a : A) → Fin (N a)) (time : A → ℝ≥0) (γ : A → ℝ) (χ : ℝ)

def actual (ω : Ω) : ℝ := ∑ a, γ a * (R a).read χ ω (time a) (label a)
def reference (ω : Ω) : ℝ := ∑ a, γ a * ((R a).reference ω (time a) (label a) / χ)
def bill (ω : Ω) : ℝ := ∑ a, |γ a| * ((R a).error ω (time a) (label a) / χ)

variable {R label time γ χ}

theorem joint (μ : Measure Ω) [IsProbabilityMeasure μ] (δ : A → ℝ)
    (hvalid : ∀ a, (R a).ValidEnclosure μ (δ a)) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (∑ a, δ a) ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ a, ∀ t ≤ (R a).horizon, ∀ i,
        |(R a).activity ω t i - (R a).reference ω t i| ≤ (R a).error ω t i := by
  classical
  choose good hm hp he using hvalid
  obtain ⟨hgm, hmass⟩ := intersection_mass μ good δ hm hp
  exact ⟨⋂ a, good a, hgm, hmass,
    fun ω hω a t ht i ↦ he a ω (mem_iInter.mp hω a) t ht i⟩

/-- One event carries every coordinate of every question, at every certified
time, and the selected signed contrast. No question borrows another's pool. -/
theorem full_battery (μ : Measure Ω) [IsProbabilityMeasure μ] (δ : A → ℝ)
    (hvalid : ∀ a, (R a).ValidEnclosure μ (δ a)) (hχ : 0 < χ)
    (htime : ∀ a, time a ≤ (R a).horizon) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (∑ a, δ a) ≤ μ.real good ∧
      ∀ ω ∈ good,
        (∀ a, ∀ t ≤ (R a).horizon, ∀ i,
          |(R a).read χ ω t i - (R a).reference ω t i / χ| ≤ (R a).error ω t i / χ) ∧
        |actual R label time γ χ ω - reference R label time γ χ ω| ≤
          bill R label time γ χ ω := by
  obtain ⟨good, hm, hp, he⟩ := joint μ δ hvalid
  refine ⟨good, hm, hp, fun ω hω ↦ ?_⟩
  have herr := fun a t ht i ↦ (R a).read_error hχ (he ω hω a t ht i)
  exact ⟨herr, finite_contrast_error γ _ _ _
    (fun a ↦ herr a (time a) (htime a) (label a))⟩

end Battery

/- Reads and actual questions have separate indices. Repeated reads of one
run share its success event and charge its failure probability only once. -/
namespace Contrast
variable {A K Ω : Type*} [Fintype A] [Fintype K] [MeasurableSpace Ω]
  {N n : A → ℕ} {T Λ J : A → Type*}
  (R : (a : A) → Run Ω (N a) (n a) (T a) (Λ a) (J a)) (question : K → A)
  (label : (k : K) → Fin (N (question k))) (time : K → ℝ≥0) (γ : K → ℝ) (χ : ℝ)

def actual (ω : Ω) : ℝ := ∑ k, γ k * (R (question k)).read χ ω (time k) (label k)
def reference (ω : Ω) : ℝ :=
  ∑ k, γ k * ((R (question k)).reference ω (time k) (label k) / χ)
def bill (ω : Ω) : ℝ :=
  ∑ k, |γ k| * ((R (question k)).error ω (time k) (label k) / χ)

variable {R question label time γ χ}

theorem event (μ : Measure Ω) [IsProbabilityMeasure μ] (δ : A → ℝ)
    (hvalid : ∀ a, (R a).ValidEnclosure μ (δ a)) (hχ : 0 < χ)
    (htime : ∀ k, time k ≤ (R (question k)).horizon) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (∑ a, δ a) ≤ μ.real good ∧
      ∀ ω ∈ good,
        |actual R question label time γ χ ω - reference R question label time γ χ ω| ≤
            bill R question label time γ χ ω ∧
        (bill R question label time γ χ ω < |reference R question label time γ χ ω| →
          (0 < actual R question label time γ χ ω ↔
            0 < reference R question label time γ χ ω) ∧
          (actual R question label time γ χ ω < 0 ↔
            reference R question label time γ χ ω < 0)) := by
  obtain ⟨good, hm, hp, he⟩ := Battery.joint μ δ hvalid
  refine ⟨good, hm, hp, fun ω hω ↦ ?_⟩
  have herr :
      |actual R question label time γ χ ω - reference R question label time γ χ ω| ≤
        bill R question label time γ χ ω :=
    finite_contrast_error γ _ _ _ (fun k ↦
      (R (question k)).read_error hχ
        (he ω hω (question k) (time k) (htime k) (label k)))
  exact ⟨herr, margin_sign herr⟩

/-- Real-valued outer masses in complete generality. Measurable declared
margin/read events recover ordinary preparation probabilities. -/
theorem preparation (μ : Measure Ω) [IsProbabilityMeasure μ] (δ : A → ℝ)
    (hvalid : ∀ a, (R a).ValidEnclosure μ (δ a)) (hχ : 0 < χ)
    (htime : ∀ k, time k ≤ (R (question k)).horizon) :
    max 0 (μ.real {ω | bill R question label time γ χ ω <
        reference R question label time γ χ ω} - min 1 (∑ a, δ a)) ≤
      μ.real {ω | 0 < actual R question label time γ χ ω} ∧
      μ.real {ω | 0 < actual R question label time γ χ ω} ≤
        min 1 (μ.real {ω | -bill R question label time γ χ ω ≤
          reference R question label time γ χ ω} + min 1 (∑ a, δ a)) := by
  obtain ⟨good, hm, hp, he⟩ := event μ δ hvalid hχ htime
  exact margin_probability μ _ _ _ good hm _ hp (fun ω hω ↦ (he ω hω).1)

end Contrast
end
end MindFormal.JudgmentMargins
