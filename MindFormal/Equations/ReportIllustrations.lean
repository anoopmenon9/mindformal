import MindFormal.Equations.LearningIllustrations
set_option linter.style.header false

namespace MindFormal
noncomputable section
open MeasureTheory
attribute [local instance] Classical.propDecidable

/-- 04.23 F2: the matched-coefficient reference link grows by the exact
positive exponential difference between two imagery doses. Both episodes'
duration and rate are positive and the initial link is below equilibrium;
gaps, source-route learning and reporting criteria still need their budgets. -/
theorem imagery_dose_gain {rate final initial duration : ℝ} {small large : ℕ}
    (hr : 0 < rate) (hd : 0 < duration) (hi : initial < final) (hn : small < large) :
    referenceActivity rate final initial ((large : ℝ) * duration) -
      referenceActivity rate final initial ((small : ℝ) * duration) =
      (final - initial) * (Real.exp (-rate * ((small : ℝ) * duration)) -
        Real.exp (-rate * ((large : ℝ) * duration))) ∧
    referenceActivity rate final initial ((small : ℝ) * duration) <
      referenceActivity rate final initial ((large : ℝ) * duration) := by
  constructor
  · dsimp [referenceActivity]
    ring
  · apply referenceActivity_strictMono hr hi
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hn) hd

/-- 04.23 F4: lower and upper joint criterion regions, verified against both
native report stages on one good event, sandwich the joint report probability
with the failure allowance. Arbitrarily correlated criteria and errors are
allowed. These set implications still require the source-aware race proof. -/
theorem criterion_probability_sandwich {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (good lower upper event : Set Ω) {ε : ℝ}
    (hfail : μ.real goodᶜ ≤ ε) (hlo : good ∩ lower ⊆ event)
    (hhi : good ∩ event ⊆ upper) :
    μ.real lower - ε ≤ μ.real event ∧ μ.real event ≤ μ.real upper + ε := by
  have hl : lower ⊆ event ∪ goodᶜ := by
    intro z hz
    by_cases hg : z ∈ good
    · exact Or.inl (hlo ⟨hg, hz⟩)
    · exact Or.inr hg
  have hu : event ⊆ upper ∪ goodᶜ := by
    intro z hz
    by_cases hg : z ∈ good
    · exact Or.inl (hhi ⟨hg, hz⟩)
    · exact Or.inr hg
  have hlm := (measureReal_mono (μ := μ) hl).trans (measureReal_union_le _ _)
  have hum := (measureReal_mono (μ := μ) hu).trans (measureReal_union_le _ _)
  constructor <;> linarith

/-- The same event sandwich, clipped to the probability interval. -/
theorem criterion_probability_clipped {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (good lower upper event : Set Ω) {ε : ℝ}
    (hfail : μ.real goodᶜ ≤ ε) (hlo : good ∩ lower ⊆ event)
    (hhi : good ∩ event ⊆ upper) :
    max 0 (μ.real lower - ε) ≤ μ.real event ∧
      μ.real event ≤ min 1 (μ.real upper + ε) := by
  have h := criterion_probability_sandwich μ good lower upper event hfail hlo hhi
  exact ⟨max_le measureReal_nonneg h.1, le_min measureReal_le_one h.2⟩

/-- 04.32 C7-C9: the valued-distractor reference's larger other-input pool
delays a matched correct response while both targets remain reachable. This
composes full-pool cost with I's crossing time; it does not establish the
preceding colour acquisition, first capture or the retained-trial mean. -/
theorem distractor_reference_delay {ν J lowPool highPool g start need : ℝ}
    (hν : 0 < ν) (hJ : 0 < J) (hP : 0 < lowPool) (hcost : lowPool < highPool)
    (hs : start < need) (hreach : need < J / highPool - g) :
    passageTime ν (J / lowPool - g) start need <
      passageTime ν (J / highPool - g) start need := by
  apply target_latency_strict hν hs hreach
  have hp : 0 < highPool := hP.trans hcost
  have hh : J / highPool < J / lowPool := (div_lt_div_iff₀ hp hP).mpr (by nlinarith)
  linarith

/-- 04.21 S4, 04.32 C11, 05.14/05.16: a nonnegative gap on a good event
and a bounded adverse gap elsewhere give the displayed expectation lower
bound. Integrability and measurable good events are explicit; the good event
can be dependent on the read. Conditional applications use the actual supplied
conditional probability measure, whose construction is separate. -/
theorem bounded_read_gap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (good : Set Ω) (hgood : MeasurableSet good)
    (read : Ω → ℝ) (hint : Integrable read μ) {gap bound ε : ℝ}
    (hg : 0 ≤ gap) (hb : 0 ≤ bound) (hfail : μ.real goodᶜ ≤ ε)
    (hon : ∀ z ∈ good, gap ≤ read z) (hoff : ∀ z ∉ good, -bound ≤ read z) :
    gap * (1 - ε) - bound * ε ≤ ∫ z, read z ∂μ := by
  let lower := good.indicator (fun _ ↦ gap) - goodᶜ.indicator (fun _ ↦ bound)
  have hi : Integrable lower μ :=
    ((integrable_const gap).indicator hgood).sub ((integrable_const bound).indicator hgood.compl)
  have hle : ∫ z, lower z ∂μ ≤ ∫ z, read z ∂μ := by
    apply integral_mono hi hint
    intro z
    by_cases hz : z ∈ good
    · simpa [lower, hz] using hon z hz
    · simpa [lower, hz] using hoff z hz
  have he : (∫ z, lower z ∂μ) = μ.real good * gap - μ.real goodᶜ * bound := by
    dsimp only [lower, Pi.sub_apply]
    rw [integral_sub ((integrable_const gap).indicator hgood)
      ((integrable_const bound).indicator hgood.compl)]
    rw [integral_indicator_const gap hgood, integral_indicator_const bound hgood.compl]
    rfl
  have htotal := measureReal_add_measureReal_compl (μ := μ) hgood
  rw [probReal_univ] at htotal
  rw [he] at hle
  have hcharge := mul_le_mul_of_nonneg_right hfail (add_nonneg hg hb)
  nlinarith

end
end MindFormal
