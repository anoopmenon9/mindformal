import MindFormal.Chapters.Ch08.A695LearningValue.DirectPair
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue.Direct
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration A674GeneralNoise
open scoped NNReal ENNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V : A → Type*} [∀ a, Fintype (V a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- The complete finite native conclusion of (25)–(26), with the
printed supplied primary schedule, entering state and original row bounds.
The reference's F is the actual entering trace array. -/
def DirectCertificate
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := fun _ ↦ Unit) hB) : Prop :=
  ∀ (a : A), FloorOnly E → ∀ (H : ℝ≥0), 0 < H →
    ∀ {zx zv Gx Gv Fmax Kmax : ℝ}, 0 < zx → 0 < zv → 0 < Gx → 0 < Gv → 0 ≤ Fmax → 0 ≤ Kmax →
    (∀ r : Unit → ℝ, 0 ≤ r → (E.observed.member a).drift.presence r = r ()) →
    (∀ r : Unit → ℝ, 0 ≤ r → (E.observed.member a).drift.presenceDerivative r () = 1) →
    (∀ z, (E.observed.member a).drift.response z = z) →
    (∀ᵐ ω ∂μ,
      (∀ i, mindActivity (E.observed.path a 0 ω) i = 0) ∧
      (∀ i b τ, mindValue (E.observed.path a 0 ω) i b τ = 0) ∧
      (∀ i, mindTrace (E.observed.path a 0 ω) i () ≤ Fmax)) →
    ∀ (K : Fin (n a) → ℝ → ℝ), (∀ b, IntervalIntegrable (K b) volume 0 H) →
    (∀ᵐ ω ∂μ, ∀ t ∈ Icc (0 : ℝ) H, ∀ b,
      (E.observed.member a).drift.reward (E.observed.input t.toNNReal ω a) b = K b t) →
    (∀ b t, t ∈ Icc (0 : ℝ) H → |K b t| ≤ Kmax) →
    (∀ᵐ ω ∂μ, ∀ t ∈ Ioc 0 H, ∀ i,
      (∑' j, ‖(E.observed.member a).amplitude
        (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j‖ₑ ^ 2) ≤ ENNReal.ofReal (Gx ^ 2)) →
    (∀ᵐ ω ∂μ, ∀ t ∈ Ioc 0 H, ∀ i b τ,
      (∑' j, ‖(E.observed.member a).amplitude
        (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inr (.inl (i, b, τ)))) j‖ₑ ^ 2) ≤ ENNReal.ofReal (Gv ^ 2)) →
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - 2 * (N a) * Real.exp (-zx ^ 2 / (2 * (Gx ^ 2 * (H : ℝ)))) -
        2 * (N a) * (n a) * Fintype.card (V a) *
          Real.exp (-zv ^ 2 / (2 * (Gv ^ 2 * (H : ℝ)))) ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ b τ t, t ∈ Icc (0 : ℝ) H → ∀ i,
        let d := (E.observed.member a).drift
        let F := fun j ↦ mindTrace (E.observed.path a 0 ω) j ()
        let chi := d.η b * (d.rate () + (d.τ τ)⁻¹) * (∑ j, F j ^ 2) / (2 * d.rate ())
        |mindValue (E.observed.path a t.toNNReal ω) i b τ -
          d.η b * F i * fadingScalar (d.rate ()) chi (K b) t| ≤
          valueError (d.η b) (d.rate ()) (d.τ τ) H
            (activityRadius d.activity.ν d.activity.g H zx) Fmax Kmax zv (N a)

theorem direct_certificate
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := fun _ ↦ Unit) hB) :
    DirectCertificate E := by
  intro a floor H hH zx zv Gx Gv Fmax Kmax hzx hzv hGx hGv hF hmax hp hd hr hinit
    K hK hKactual hKmax hrowX hrowV
  obtain ⟨good, hgm, hmass, hgood⟩ := direct_value_event E a floor H hH
    hzx hzv hGx hGv hF hmax hp hd hr hinit K hK hKactual hKmax hrowX hrowV
    (Filter.Eventually.of_forall fun _ ↦ True.intro)
  exact ⟨good, hgm, hmass, fun ω hω ↦ (hgood ω hω).2⟩

variable {Ω₀ : Type*} [mΩ₀ : MeasurableSpace Ω₀]
  {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀] {ℱ₀ : Filtration ℝ≥0 mΩ₀} [ℱ₀.IsRightContinuous]
  {B₀ : ValueDelay.GroupSources → ℝ≥0 → Ω₀ → ℝ}

/-- P: 13.13.14 in full. H: a supplied finite-ground complete native run;
the primary schedule, entering state, positive row bounds and linear
presence/identity-response corner are quantified in DirectCertificate.
The independent Brownian ground used for the asserted example is supplied,
with the installed completeness hypotheses. C: (25)–(26), every element
and horizon, and a constructed four-content native pair with finite-width
delay curves, opposite element changes, reference margins above 1e-4,
joint error below 1.1e-7 and probability at least 1-48 exp(-50)>0.
Both II writers, all III donors, D4, the gain, drive, all original rows,
native IV/V and causal nonprimary receipts remain active. Neither a good
event nor a continuation, winner or numerical calibration is assumed for
the existential example. No claim identifies the reference with a mean. -/
@[clause "13.13" 14]
theorem result_13_13_14_L698
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := fun _ ↦ Unit) hB)
    (hB₀ : BrownianFiltration μ₀ ℱ₀ B₀)
    (hnull : ∀ s : Set Ω₀, μ₀ s = 0 → MeasurableSet[ℱ₀ 0] s) :
    DirectCertificate E ∧
    (∀ d ∈ Icc (0 : ℝ) (1 / 20), (1 / 256 : ℝ) ≤ delayValue (1 / 32) (1 / 8) d ∧
      (1 / 144 : ℝ) < delayValue (1 / 2) 2 d) ∧
    (ValueDelay.reference 1 0 - ValueDelay.reference 0 0 ≤ -(3 / 20480 : ℝ) ∧
      (1 / 4800 : ℝ) < ValueDelay.reference 1 1 - ValueDelay.reference 0 1) ∧
    ((1 / 10000 : ℝ) < 3 / 20480 ∧ (1 / 10000 : ℝ) < 1 / 4800) ∧
    (∀ nu : ℝ, 0 < nu → nu ≤ 1 / 10000000000 →
      activityRadius nu (1 / 10) 1 (1 / 100000000000) < 2001 / 10000000000000) ∧
    (∀ b, 2 * ValueDelay.error (ValueDelay.rate b) < 11 / 100000000) ∧
    0 < (1 : ℝ) - 48 * Real.exp (-50) ∧
    ∃ r : PrimitiveGroup.NativeContinuation
      (ValueDelay.group (μ := μ₀) (ℱ := ℱ₀) (by norm_num : (0 : ℝ) < 1 / 1000000000000)) hB₀,
      ∃ L : r.Regulator, ValueDelay.PairedDelay L := by
  exact ⟨direct_certificate E, delay_reference_margins.1, ValueDelay.reference_changes,
    by norm_num, fun nu hnu hn ↦ (activity_budget hnu hn).2, ValueDelay.error_budget,
    ValueDelay.positive_probability_bill, ValueDelay.constructed_delay_example hB₀ hnull⟩

end
end MindFormal.A695LearningValue.Direct
