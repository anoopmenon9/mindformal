import MindFormal.Run.A595Finite.Menu
set_option linter.style.header false

/-!
F1: finite race, calibrated read and menu.

Takes: an existing or separately constructed `GroupsWorld.CompleteExperiment`
on its original finite Brownian family; `Parameters` with activity reflected
only at zero, full entering-bank/input envelopes and full II/III coefficient
bounds on an artificial stopping box; `Noise` with original stopped-bracket
caps; and `Read` with an independently computed finite partition, full-pool
loads, start errors and support errors for every admissible binary focus.
W and v are unbounded state variables. The box never introduces a regulator.
The complete experiment carries causal preparation/returns, gain, vector
values, both writers, traces, residual focus and BOTH release remainders.

Provides: one measurable event with the stated truncated Gaussian failure
bill, strict no-exit, the complete state enclosure and J13's likelihood
intervals at EVERY certified time/content. `menu_event` gives finite signed
contrasts, both calibration tests and actual first native IV/V records from
independently evaluated guard/score, release and ALL-rival margins. Deferral
and excluded-label adapters are in `Read.Certified`. `finite_event` couples
separately prepared runs, charging each run once, without independence;
`finite_menu_event` certifies all their menus and a signed contrast across
preparations, each retaining its own complete normalization pool.

Instantiation: choose the source's existing native family and causal input
program; fill `Parameters`, `Noise` and `Read` from its printed constants,
initial uncertainty and named holds; add a `Menu` of read times/contents and
native `Answer` margins. Invoke `likelihood_event`, `menu_event`, or
`finite_event`. NC/PN/SH/J15 can reuse this same contract without another
noise/event construction. An existential consumer must first CONSTRUCT its
native experiment with the installed source-specific family. This template
does not postulate a solver, successful history, winner, or desired event.
The first consumer, 15.9.35, is conditional on exactly such printed primitive
certificates; it does not assert a new native world's existence. No mean-zero
innovation or reference-as-mean assertion is made.
-/
namespace MindFormal.A595Finite
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- A reusable source-specific primitive contract. None of its fields is a
probabilistic enclosure or a desired native answer. -/
structure Template (E : CompleteExperiment (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) hB) (a : A) (H : ℝ≥0) where
  parameters : Parameters E a H
  noise : Noise parameters
  comparison : Read parameters

namespace Template
variable [Finite J]
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} (T : Template E a H)

theorem event : ∃ good : Set Ω, MeasurableSet good ∧
    1 - T.noise.failure ≤ μ.real good ∧ ∀ ω ∈ good, T.comparison.Certified ω :=
  T.comparison.certified_event T.noise

theorem likelihood_event (χ : ℝ) (hχ : 0 < χ) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ T.parameters.stream ∧
      1 - T.noise.failure ≤ μ.real good ∧ ∀ ω ∈ good,
        (H : WithTop ℝ≥0) < T.parameters.stop ω ∧
        (∀ t ≤ H, InCorridorBox 0 T.parameters.X T.parameters.Xr T.parameters.W
          T.parameters.v (E.observed.path a t ω)) ∧
        ∀ t ∈ Icc 0 (H : ℝ), ∀ i,
          |GivenCompleteHistory.likelihood E.observed a χ t.toNNReal ω i -
            T.comparison.reference i t / χ| ≤ T.comparison.errorBound i t / χ :=
  T.comparison.event T.noise χ hχ

theorem menu_event {I K : Type*} [Fintype I] (M : Menu T.comparison I K) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - T.noise.failure ≤ μ.real good ∧
      ∀ ω ∈ good, T.comparison.Certified ω ∧ M.Success ω :=
  M.event T.noise

/-- Finite preparations retain their own complete native histories, content
pools, horizons and full comparison data. Repeated questions within a run
do not incur another failure charge. The measure is any declared coupling
of the original experiments; neither independence nor neural resets occur. -/
theorem finite_event {I : Type*} [Fintype I]
    {E : I → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
    {a : I → A} {H : I → ℝ≥0} (T : (i : I) → Template (E i) (a i) (H i)) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (∑ i, (T i).noise.failure) ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ i, (T i).comparison.Certified ω := by
  choose good hm hp he using fun i ↦ (T i).event
  obtain ⟨hmeas, hmass⟩ := JudgmentMargins.intersection_mass μ good
    (fun i ↦ (T i).noise.failure) hm hp
  exact ⟨⋂ i, good i, hmeas, hmass, fun ω hω i ↦ he i ω ((mem_iInter.mp hω) i)⟩

/-- A finite battery of prepared cue/outcome/answer menus, including signed
comparisons BETWEEN preparations. Inner menu reads share their run's event;
outer coefficients pay absolute errors, with no cancellation or independence
assumption and no common denominator imposed on distinct preparations. -/
theorem finite_menu_event {I : Type*} [Fintype I]
    {K L : I → Type*} [∀ i, Fintype (K i)]
    {E : I → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
    {a : I → A} {H : I → ℝ≥0} (T : (i : I) → Template (E i) (a i) (H i))
    (M : (i : I) → Menu (T i).comparison (K i) (L i)) (γ : I → ℝ) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (∑ i, (T i).noise.failure) ≤ μ.real good ∧ ∀ ω ∈ good,
      (∀ i, (T i).comparison.Certified ω ∧ (M i).Success ω) ∧
      |(∑ i, γ i * (M i).contrast ω) - ∑ i, γ i * (M i).referenceContrast| ≤
        ∑ i, |γ i| * (M i).bill ∧
      ((∑ i, |γ i| * (M i).bill) < |∑ i, γ i * (M i).referenceContrast| →
        (0 < (∑ i, γ i * (M i).contrast ω) ↔
          0 < (∑ i, γ i * (M i).referenceContrast)) ∧
        ((∑ i, γ i * (M i).contrast ω) < 0 ↔
          (∑ i, γ i * (M i).referenceContrast) < 0)) := by
  obtain ⟨good, hm, hp, he⟩ := finite_event T
  refine ⟨good, hm, hp, ?_⟩
  intro ω hω
  have hs (i) := (M i).success (he ω hω i)
  have hc := finite_contrast_error γ (fun i ↦ (M i).contrast ω)
    (fun i ↦ (M i).referenceContrast) (fun i ↦ (M i).bill) (fun i ↦ (hs i).contrast)
  exact ⟨fun i ↦ ⟨he ω hω i, hs i⟩, hc, margin_sign hc⟩

end Template
end
end MindFormal.A595Finite
