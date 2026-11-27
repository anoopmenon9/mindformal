import MindFormal.Run.A695LearningValue.Activity
import MindFormal.Run.A695LearningValue.Mean
import MindTag
import MindFormal.Chapters.Ch07.A695LearningValue.Cohort
import MindFormal.Chapters.Ch07.A695LearningValue.Pairing
import MindFormal.Chapters.Ch07.A695LearningValue.Descent
import MindFormal.Chapters.Ch07.A695LearningValue.GammaLatency
import MindFormal.Chapters.Ch07.A695LearningValue.ThresholdPopulation
import MindFormal.Chapters.Ch07.A695LearningValue.ReturnCauses
import MindFormal.Chapters.Ch07.A695LearningValue.Map
import MindFormal.Chapters.Ch07.A695LearningValue.Spacing

set_option linter.style.header false
set_option linter.unusedFintypeInType false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- P: 12.29.11, RC9 paragraph 6: RC8's identically inactive blank delay
is not an actual positive-noise trajectory. H: the supplied complete
admitted native run on its finite original Brownian ground; C2 is its
nonzero activity row, with arbitrary shared, state/input-dependent loadings.
C: on one event of probability one each positive interval has nonconstant
activity, and its D4 convolution is strictly positive for every positive
rate. The proof retains the complete drift and actual finite-variation
reflection term when identifying the original quadratic variation. No
constant-noise restriction, future-event conditioning or zero-activity
premise is supplied. The assertion is about the given run, not existence. -/
@[clause "12.29" 11]
theorem result_12_29_11_L698 (a : A) (i : Fin (N a)) :
    ∀ᵐ ω ∂μ, ∀ u v : ℝ≥0, u < v →
      (∀ z : ℝ, ¬∀ t ∈ Icc u v,
        mindActivity (E.observed.path a t ω) i = z) ∧
      (∀ lam : ℝ, 0 < lam → 0 < lam * ∫ s in (u : ℝ)..(v : ℝ),
        Real.exp (-lam * ((v : ℝ) - s)) *
          mindActivity (E.observed.path a s.toNNReal ω) i) := by
  filter_upwards [activity_no_flat_intervals E a i,
    activity_trace_forcing_positive E a i] with ω hf hp u v huv
  exact ⟨hf u v huv, hp u v huv⟩

/-- P: 12.30.14, RC10 paragraph 6: an actual positive-noise activity cannot
vanish throughout a positive interval. H: a supplied complete admitted
native run, with all original finite Brownian loadings and actual activity
reflection. C: almost surely it is not identically zero on ANY positive
interval, including an interval selected from the observed path. This is
the original-row quadratic-variation obstruction; no restriction to
constant independent noise, no omitted writer and no future conditioning. -/
@[clause "12.30" 14]
theorem result_12_30_14_L698 (a : A) (i : Fin (N a)) :
    ∀ᵐ ω ∂μ, ∀ u v : ℝ≥0, u < v →
      ¬∀ t ∈ Icc u v, mindActivity (E.observed.path a t ω) i = 0 :=
  (activity_no_flat_intervals E a i).mono fun _ h u v huv ↦ h u v huv 0

omit [Fintype J] in
/-- P: 12.30.18 / RC10.17: the stationary whole-mind mean balances.
H: a supplied complete native run with minimal activity reflection,
integrable coordinates, full drifts, matrix factors/products and regulator;
the stationary coordinate/writer laws and the printed true-martingale
innovations. These are moment/law assumptions, not balance assumptions.
C: I's mean includes the actual nonnegative floor rate, D4 balances traces,
both gain-weighted II writers balance, every element and horizon of III
balances, and the matrix mean has its full centered covariance correction.
No independence, mean-state substitution, existence or attraction is claimed. -/
@[clause "12.30" 18]
theorem result_12_30_18_L698 (floor : A674GeneralNoise.FloorOnly E) (a : A)
    (h : StationaryMoments E a)
    (hb : ∀ i j, Integrable (A617Market.rowForce E a i j 0) μ)
    (hA : ∀ i j k, Integrable (A617Market.rowMatrix E a i j k 0) μ)
    (hAW : ∀ i j k, Integrable (fun ω ↦ A617Market.rowMatrix E a i j k 0 ω *
      mindRelation (E.observed.path a 0 ω) i k) μ) : WholeMindBalance E a :=
  whole_mind_balance E floor a (h.centered E a) hb hA hAW

end
end MindFormal.A695LearningValue

