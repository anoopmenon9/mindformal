import MindFormal.Chapters.Ch12.JudgmentMargins.Native
import MindTag
set_option linter.style.header false

/-! L531: the six complete conditional J14 consequences. The valid J13
enclosure is a printed hypothesis, never the desired J14 conclusion. Native
adapters keep the original sample and actual state; finite-driver adapters
are explicitly corners. Tags are candidates for an independent source read. -/
namespace MindFormal.JudgmentMargins
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

section Battery
variable {A Ω : Type*} [Fintype A] [MeasurableSpace Ω]
  {N n : A → ℕ} {T Λ J : A → Type*}

/-- 15.9.36, J14. P: any finite signed battery of existing actual runs R,
each with its own catalogue, mind, horizon and complete comparison pools;
the original grounds have the declared common probability coupling μ.
The read index K selects questions, coordinates and times; several reads
of one run share its enclosure, paying that run's failure bill only once.
E: hvalid grants each printed J13 activity enclosure, with its full failure
bill δ; hχ fixes one positive read unit, and htime keeps every read within
its finite certificate. The reference is the computed finite load formula,
and the error keeps the entering bank, all pool errors and reflected noise.
U: none. The weighted absolute error and both strict sign transfers follow
on one measurable event of mass at least one minus the truncated sum of
all participating failures. No independent histories, settled writers or
mean reference are assumed. Thin and equality margins earn no sign claim.
The general projection accepts countable native noise; ofOwnFloor supplies
its enclosure on the existing finite-driver corner without a new run. -/
@[clause "15.9" 36]
theorem j14_contrast {K : Type*} [Fintype K]
    (R : (a : A) → Run Ω (N a) (n a) (T a) (Λ a) (J a))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (δ : A → ℝ)
    (hvalid : ∀ a, (R a).ValidEnclosure μ (δ a))
    (χ : ℝ) (hχ : 0 < χ) (question : K → A)
    (label : (k : K) → Fin (N (question k))) (time : K → ℝ≥0) (γ : K → ℝ)
    (htime : ∀ k, time k ≤ (R (question k)).horizon) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (∑ a, δ a) ≤ μ.real good ∧
      ∀ ω ∈ good,
        |Contrast.actual R question label time γ χ ω -
          Contrast.reference R question label time γ χ ω| ≤
            Contrast.bill R question label time γ χ ω ∧
        (Contrast.bill R question label time γ χ ω <
            |Contrast.reference R question label time γ χ ω| →
          (0 < Contrast.actual R question label time γ χ ω ↔
            0 < Contrast.reference R question label time γ χ ω) ∧
          (Contrast.actual R question label time γ χ ω < 0 ↔
            Contrast.reference R question label time γ χ ω < 0)) :=
  Contrast.event μ δ hvalid hχ htime

/-- 15.9.38, J14. P: separately elicited actual questions R, with separate
content catalogues, complete reference pools, original histories and valid
enclosures hvalid; μ is only the coupling needed to discuss a joint event.
E: δ is each question's complete failure bill, χ is the declared positive
unit, and htime bounds each selected finite read. U: none. Every coordinate
of every question is enclosed simultaneously at every certified time, and
the finite signed battery pays the full sum of absolute-coefficient errors.
The joint success mass is at least 1-min(1,sum δ), with no independence,
shared denominator, frozen writer, winner selection or cancellation hold. -/
@[clause "15.9" 38]
theorem j14_battery
    (R : (a : A) → Run Ω (N a) (n a) (T a) (Λ a) (J a))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (δ : A → ℝ)
    (hvalid : ∀ a, (R a).ValidEnclosure μ (δ a))
    (χ : ℝ) (hχ : 0 < χ) (label : (a : A) → Fin (N a))
    (time : A → ℝ≥0) (γ : A → ℝ) (htime : ∀ a, time a ≤ (R a).horizon) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (∑ a, δ a) ≤ μ.real good ∧
      ∀ ω ∈ good,
        (∀ a, ∀ t ≤ (R a).horizon, ∀ i,
          |(R a).read χ ω t i - (R a).reference ω t i / χ| ≤ (R a).error ω t i / χ) ∧
        |Battery.actual R label time γ χ ω - Battery.reference R label time γ χ ω| ≤
          Battery.bill R label time γ χ ω :=
  Battery.full_battery μ δ hvalid hχ htime

/-- 15.9.39, J14. P: μ is the specified probability distribution of
preparations and their original noise, or any declared coupling; the actual
run projections and independently calculated comparison data may vary with
that preparation. E: hvalid is the source's valid per-run J13 enclosure,
δ retains every failure mass, χ is fixed and positive, and htime bounds
the selected reads. K indexes reads separately from actual questions, so
repeated reads of one run charge its failure mass once. U: none.
Both masses for a strictly positive actual
contrast follow: the strict positive reference margin less failures is a
lower bound truncated at zero; the weak negative reference margin plus
failures is an upper bound truncated at one. These are real-valued outer
masses for arbitrary sets, hence probabilities when the declared margin
and read events are measurable. No measurability, independence, integrable
tails, mean-path identity or group-mean conclusion is silently inferred. -/
@[clause "15.9" 39]
theorem j14_preparation {K : Type*} [Fintype K]
    (R : (a : A) → Run Ω (N a) (n a) (T a) (Λ a) (J a))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (δ : A → ℝ)
    (hvalid : ∀ a, (R a).ValidEnclosure μ (δ a))
    (χ : ℝ) (hχ : 0 < χ) (question : K → A)
    (label : (k : K) → Fin (N (question k))) (time : K → ℝ≥0) (γ : K → ℝ)
    (htime : ∀ k, time k ≤ (R (question k)).horizon) :
    max 0 (μ.real {ω | Contrast.bill R question label time γ χ ω <
        Contrast.reference R question label time γ χ ω} - min 1 (∑ a, δ a)) ≤
          μ.real {ω | 0 < Contrast.actual R question label time γ χ ω} ∧
      μ.real {ω | 0 < Contrast.actual R question label time γ χ ω} ≤
        min 1 (μ.real {ω | -Contrast.bill R question label time γ χ ω ≤
          Contrast.reference R question label time γ χ ω} + min 1 (∑ a, δ a)) :=
  Contrast.preparation μ δ hvalid hχ htime

end Battery

section OneRun
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}

/-- 15.9.37, J14. P: the existing actual run R, its original measure μ,
declared target p and tolerance ε. E: hvalid is its printed finite J13
enclosure with full failure bill δ; hχ fixes χ>0 before reading. U: none.
On one measurable event of mass at least 1-δ, at every certified time and
coordinate, |reference/χ-p|+E/χ≤ε implies actual accuracy ≤ε. The fixed
target, complete comparison/error construction and equality boundary are
retained; activity remains the declared instrument, not an invented report
or a guaranteed calibration of every noisy trial. -/
@[clause "15.9" 37]
theorem j14_accuracy (R : Run Ω N n T Λ J) (μ : Measure Ω) (δ : ℝ)
    (hvalid : R.ValidEnclosure μ δ) (χ : ℝ) (hχ : 0 < χ)
    (p : Fin N → ℝ) (ε : ℝ) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - δ ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ t ≤ R.horizon, ∀ i,
        |R.reference ω t i / χ - p i| + R.error ω t i / χ ≤ ε →
          |R.read χ ω t i - p i| ≤ ε := by
  obtain ⟨good, hm, hp, he⟩ := R.calibration_event μ δ hvalid χ hχ p ε
  exact ⟨good, hm, hp, fun ω hω t ht i ↦ (he ω hω t ht i).1⟩

/-- 15.9.40, J14. P: the actual complete state path R, its original
measure μ and the declared awareness threshold bar. E: hvalid is the
source's valid J13 activity enclosure and full failure bill δ. U: none.
At every certified finite time, the computed inner threshold set is
contained in the actual awareness set, which is contained in the computed
outer set, on one measurable event of mass at least 1-δ. Awareness uses
bar≤actual activity, including equality and bar=0; its errors are in
activity units. These are success-event inclusions of the actual state,
not unconditional pathwise enclosures or an assertion about a native act. -/
@[clause "15.9" 40]
theorem j14_awareness (R : Run Ω N n T Λ J) (μ : Measure Ω) (δ : ℝ)
    (hvalid : R.ValidEnclosure μ δ) (bar : ℝ) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - δ ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ t ≤ R.horizon,
        {i | bar + R.error ω t i ≤ R.reference ω t i} ⊆ R.aware ω t bar ∧
        R.aware ω t bar ⊆ {i | bar - R.error ω t i ≤ R.reference ω t i} :=
  R.awareness_event μ δ hvalid bar

/-- 15.9.59, J14. P: the existing actual run R, original measure μ,
declared target p and tolerance ε. E: hvalid supplies exactly the source's
finite J13 enclosure and full failure bill δ, and hχ fixes χ>0. U: none.
On the same measurable success event as the sufficient accuracy condition,
ε<|reference/χ-p|-E/χ implies strict actual inaccuracy ε<|actual read-p|.
The reverse triangle inequality proves this separate sufficient test; it
is not the negation of the accuracy test. Equality in the failure margin
does not imply strict inaccuracy. All certified times/coordinates, complete
comparison pools, moving states and original-noise samples are retained. -/
@[clause "15.9" 59]
theorem j14_inaccuracy (R : Run Ω N n T Λ J) (μ : Measure Ω) (δ : ℝ)
    (hvalid : R.ValidEnclosure μ δ) (χ : ℝ) (hχ : 0 < χ)
    (p : Fin N → ℝ) (ε : ℝ) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - δ ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ t ≤ R.horizon, ∀ i,
        (|R.reference ω t i / χ - p i| + R.error ω t i / χ ≤ ε →
          |R.read χ ω t i - p i| ≤ ε) ∧
        (ε < |R.reference ω t i / χ - p i| - R.error ω t i / χ →
          ε < |R.read χ ω t i - p i|) :=
  R.calibration_event μ δ hvalid χ hχ p ε

end OneRun
end
end MindFormal.JudgmentMargins
