import MindFormal.Equations.LearningIllustrations
import MindFormal.Equations.OverlapContinuation
set_option linter.style.header false

namespace MindFormal
noncomputable section
open MeasureTheory
attribute [local instance] Classical.propDecidable

/-- 05.14 (14.6), 05.17 (17.4): selecting at fixed spacing until a fading
deadline gives exactly the capped floor count. A finite row/list and inclusive
availability convention are respected. The schedule still has to be certified
as native; this arithmetic does not manufacture timely selections. -/
theorem timely_selection_count (size : ℕ) (first spacing deadline : ℝ) (hs : 0 < spacing) :
    ((Finset.range size).filter (fun n : ℕ ↦ first + (n : ℝ) * spacing ≤ deadline)).card =
      min size (periodicReportCount first spacing deadline) := by
  have he : (Finset.range size).filter (fun n : ℕ ↦ first + (n : ℝ) * spacing ≤ deadline) =
      Finset.range (min size (periodicReportCount first spacing deadline)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
    rw [periodic_report_membership hs]
  rw [he, Finset.card_range]

/-- 05.14: the exchangeable row-extrapolated reference formula exceeds the
whole-report formula by exactly the unprotected timely fraction times one
minus guessing accuracy. Exchangeability and the native report/guess policy
are separate premises needed to identify these formulas with observations. -/
theorem partial_report_gap (N held row timely guess : ℝ) :
    (N * guess + (1 - guess) * (held + (N - held) * timely / row)) -
      (N * guess + (1 - guess) * held) =
      (1 - guess) * (N - held) * timely / row := by ring

/-- 05.16 (16.2): disjoint retained configurations cover the sum of their
piece-location cardinalities. This is the combinatorial decoding count;
recognition, maintenance and distinct correct placement acts are not assumed
to follow merely from naming a configuration. -/
theorem configuration_union_card {I P : Type*} [DecidableEq P]
    (held : Finset I) (pieces : I → Finset P)
    (hd : Set.PairwiseDisjoint (↑held) pieces) :
    (held.biUnion pieces).card = ∑ i ∈ held, (pieces i).card := by
  exact Finset.card_biUnion hd

/-- 05.16: when each retained configuration covers at least one piece and
one covers more than one, disjoint coverage strictly exceeds the number of
retained contents. Overlap instead uses the union and need not give this gain. -/
theorem configuration_compression {I P : Type*} [DecidableEq P]
    (held : Finset I) (pieces : I → Finset P)
    (hd : Set.PairwiseDisjoint (↑held) pieces)
    (hsize : ∀ i ∈ held, 1 ≤ (pieces i).card)
    (hstrict : ∃ i ∈ held, 1 < (pieces i).card) : held.card < (held.biUnion pieces).card := by
  rw [configuration_union_card held pieces hd]
  calc
    held.card = ∑ _i ∈ held, (1 : ℕ) := by simp
    _ < _ := Finset.sum_lt_sum hsize hstrict

/-- 05.17: extra filled delay strictly reduces any positive transient activity
at a positive decay rate. A report probability changes only when this decrease
crosses a report cutoff and no durable route already guarantees the answer. -/
theorem filled_delay_strict {ν initial early late : ℝ} (hν : 0 < ν)
    (hi : 0 < initial) (ht : early < late) :
    initial * Real.exp (-ν * late) < initial * Real.exp (-ν * early) := by
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) hi

/-- 05.17 (17.5): union with a deterministic transient-availability event
gives b+(1-b)F for durable-route probability b and indicator F. No independence
of different words or their durable routes is required. Native recall guards
must establish this union as the actual reference correct-report event. -/
theorem durable_recall_distribution {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (durable : Set Ω) (available : Prop) :
    μ.real (durable ∪ {_z : Ω | available}) =
      μ.real durable + (1 - μ.real durable) * (if available then 1 else 0) := by
  by_cases h : available <;> simp [h]

/-- 05.15, 05.18 (18.7): at a larger full pool, unchanged nonnegative probe
numerators cannot gain available items. This is the exact finite threshold
count step; the balanced default-matching read and native probes remain needed
to convert the count to one-half plus one-half of its tested fraction. -/
theorem probe_count_pool_antitone {I : Type*} (tested : Finset I) (J need : I → ℝ)
    {small large g : ℝ} (hs : 0 < small) (horder : small ≤ large)
    (hJ : ∀ i ∈ tested, 0 ≤ J i) :
    (tested.filter (fun i ↦ need i ≤ J i / large - g)).card ≤
      (tested.filter (fun i ↦ need i ≤ J i / small - g)).card := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  have hd := div_le_div_of_nonneg_left (hJ i hi.1) hs horder
  exact ⟨hi.1, by linarith [hi.2]⟩

end
end MindFormal
