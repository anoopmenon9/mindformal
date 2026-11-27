import MindFormal.Run.CompanionPrivatePrices.FiniteComparison
import MindFormal.Tools.A699Shared.OriginalExcursionBudget
import MindFormal.Tools.SequentialEvents

set_option linter.style.header false

namespace MindFormal.CompanionPrivatePrices
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
open scoped NNReal BigOperators
open MathFin.ItoIntegralL2 (timeMeasure)

/-- Every scalar coordinate, including all signed relation/value rows and
D4 traces, is charged once. These are the original sources, not independent
replacement noises assigned to prices or traders. -/
abbrev NativeCoordinate {N : ℕ} (M n : Fin N → ℕ) (V Λ : Fin N → Type*) :=
  (a : Fin N) × CoordinateIndex (Fin (M a)) (n a) (V a) (Λ a)

def excursionBill (H : ℝ≥0) (scale bound : ℝ) : ℝ :=
  if scale = 0 then 0 else min 1 (2 * Real.exp (-bound ^ 2 / (2 * (scale ^ 2 * H))))

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {N : ℕ} {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- Construct and price a common original-innovation event for the SAME
complete native experiment. The enclosure pays all other failures (initial
strip, signal/dividend stream, localization, timing); it is not a conditioned
Brownian law. Zero-energy rows cost zero. A finite horizon inside the actual
stopped window retains the literal full native equation at every time. -/
theorem native_innovation_event
    (E : CompleteExperiment (A := Fin N) (N := M) (n := n)
      (V := V) (Λ := Λ) hB)
    (k : ℕ) (positive : 0 < k) (H : ℝ≥0)
    (enclosure : Set Ω) (measurable : MeasurableSet enclosure)
    (otherFailure : ℝ) (other : 1 - otherFailure ≤ μ.real enclosure)
    (covered : ∀ ω ∈ enclosure, H ≤ (E.equations.window k).time ω)
    (scale bound : NativeCoordinate M n V Λ → ℝ)
    (nonnegative : ∀ q, 0 ≤ scale q ∧ 0 ≤ bound q)
    (strict : ∀ q, 0 < scale q → 0 < bound q)
    (energy : ∀ q, ∀ᵐ ω ∂μ, ω ∈ enclosure →
      ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 (k : ℝ≥0)),
        ∑ j, ((E.equations.window k).rows q.1 q.2 j (t, ω)) ^ 2 ≤ (scale q) ^ 2) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      μ.real goodᶜ ≤ min 1 (otherFailure + ∑ q, excursionBill k (scale q) (bound q)) ∧
      ∀ ω ∈ good, ∀ (a : Fin N) (t : ℝ≥0), t ≤ H →
        E.observed.path a t ω = E.observed.path a 0 ω +
          driftPath ((E.equations.window k).drift a) k t ω + E.observed.push a t ω +
            (fun i ↦ rowCont hB k ((E.equations.window k).rows a i) t ω) ∧
        ∀ i, |rowCont hB k ((E.equations.window k).rows a i) t ω| ≤ bound ⟨a, i⟩ := by
  classical
  have hk : 0 < (k : ℝ≥0) := by exact_mod_cast positive
  have each (q : NativeCoordinate M n V Λ) :=
    A699Shared.original_excursion_budget hB hk ((E.equations.window k).rows q.1 q.2)
      enclosure (nonnegative q).1 (nonnegative q).2 (strict q) (energy q)
  choose bad price control using each
  have allControl : ∀ᵐ ω ∂μ, ∀ q, ω ∈ enclosure → ω ∉ bad q →
      ∀ t ≤ (k : ℝ≥0), |rowCont hB k ((E.equations.window k).rows q.1 q.2) t ω| ≤
        bound q := (ae_all_iff).mpr control
  have common := allControl.and (E.equations.window k).equation
  obtain ⟨good, hm, subset, correct, chance⟩ := finite_certificate_event μ enclosure
    measurable other bad (fun q ↦ excursionBill k (scale q) (bound q)) price common
  refine ⟨good, hm, subset, ?_, ?_⟩
  · have complement := probReal_add_probReal_compl (μ := μ) hm
    linarith
  · intro ω hω a t ht
    have hw := covered ω (subset hω)
    have htk : t ≤ (k : ℝ≥0) := ht.trans (hw.trans ((E.equations.window k).time_le ω))
    obtain ⟨⟨noise, equation⟩, avoids⟩ := correct ω hω
    refine ⟨?_, fun i ↦ noise ⟨a, i⟩ (subset hω) (avoids ⟨a, i⟩) t htk⟩
    simpa only [min_eq_left (ht.trans hw)] using equation a t htk

end
end MindFormal.CompanionPrivatePrices
