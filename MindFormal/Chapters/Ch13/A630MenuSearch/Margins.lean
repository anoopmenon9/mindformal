import MindFormal.Run.A630MenuSearch.MarginEvent
import MindTag
set_option linter.style.header false

namespace MindFormal.A630MenuSearch
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0} (R : LocalReference E H)

/-- 08.28.18. The independently declared expected utility has a common
positive affine local score calibration. Earlier output exclusion, the
release window, terminal qualification and the complete two-error gap are
paid under LocalReference's local full-writing tests. The conclusion is a
native record probability, not an inference from a utility table alone. -/
@[clause "08.28" 18]
theorem result_08_28_18_L634 {S : Type*} [Fintype S]
    (probability : S → ℝ) (utility : Fin N → S → ℝ)
    (common : Ω → ℝ → ℝ) {scale L U : ℝ} (hscale : 0 < scale)
    (calibration : ∀ ω ∈ R.stream, ∀ t ∈ Icc L U, ∀ i,
      R.score ω t i = common ω t + scale * ∑ s, probability s * utility i s)
    (k : ℕ) (w : Fin N) (hw : E.mind.reads.outputs w = true)
    (hL : 0 ≤ L) (hLU : L ≤ U) (hU : U ≤ H)
    (release : ∀ ω ∈ R.stream,
      ((E.supportHistory ω).native H false).release k ∈ Icc 0 U)
    (before : ∀ ω ∈ R.stream, ∀ t ∈ Icc (0 : ℝ) H,
      ((E.supportHistory ω).native H false).release k ≤ t → t < L →
      ∀ i, E.mind.reads.outputs i = true →
        R.score ω t i + R.scoreError < E.mind.reads.actionBar)
    (qual : ∀ ω ∈ R.stream, E.mind.reads.actionBar + R.scoreError ≤ R.score ω U w)
    (gap : ∀ j, j ≠ w → E.mind.reads.outputs j = true →
      2 * R.scoreError / scale <
        (∑ s, probability s * utility w s) - ∑ s, probability s * utility j s) :
    1 - R.bill ≤ E.ground.μ.real
      {ω | ∃ t ∈ Icc L U, E.supportRecord H false k ω = (t, Sum.inl w)} := by
  exact LocalReference.expected_utility_probability R probability utility common hscale
    calibration k w hw hL hLU hU release before qual gap

/-- 08.28.22 / RP1.12--13. The local complete-drift, attained-mode,
loading, mismatch, clearance and read hypotheses construct one measurable
event. It supplies all candidate hit enclosures and every separated native
winner, including censored, unreachable and late-release candidates. No
all-chronological-history B/C/R certificate is introduced. -/
@[clause "08.28" 22]
theorem result_08_28_22_L634 (rlo rhi : ℝ) (k : ℕ) (hr0 : 0 ≤ rlo)
    (release : ∀ ω ∈ R.stream,
      ((E.supportHistory ω).native H false).release k ∈ Icc rlo rhi) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ R.stream ∧
      1 - R.bill ≤ E.ground.μ.real good ∧ ∀ ω ∈ good,
      (∀ i,
        hitTime (fun t ↦ R.score ω t i) (E.mind.reads.actionBar - R.scoreError) rlo H ≤
          hitTime (fun t ↦ (E.supportHistory ω).reads.scores false
            ((E.supportHistory ω).realPath t) i) E.mind.reads.actionBar
            (((E.supportHistory ω).native H false).release k) H ∧
        hitTime (fun t ↦ (E.supportHistory ω).reads.scores false
            ((E.supportHistory ω).realPath t) i) E.mind.reads.actionBar
            (((E.supportHistory ω).native H false).release k) H ≤
          hitTime (fun t ↦ R.score ω t i) (E.mind.reads.actionBar + R.scoreError) rhi H) ∧
      (∀ w, E.mind.reads.outputs w = true →
        hitTime (fun t ↦ R.score ω t w) (E.mind.reads.actionBar + R.scoreError) rhi H ≤
          ↑(H : ℝ) →
        (∀ j, j ≠ w → E.mind.reads.outputs j = true →
          hitTime (fun t ↦ R.score ω t w) (E.mind.reads.actionBar + R.scoreError) rhi H <
            hitTime (fun t ↦ R.score ω t j) (E.mind.reads.actionBar - R.scoreError) rlo H) →
        ∃ t ∈ Icc (0 : ℝ) H, E.supportRecord H false k ω = (t, Sum.inl w) ∧
          hitTime (fun t ↦ R.score ω t w) (E.mind.reads.actionBar - R.scoreError) rlo H ≤
            (t : WithTop ℝ) ∧ (t : WithTop ℝ) ≤
          hitTime (fun t ↦ R.score ω t w) (E.mind.reads.actionBar + R.scoreError) rhi H) := by
  exact LocalReference.margin_event R rlo rhi k hr0 release

/-- 08.28.23. Every measurable bin containing the entire certified enlarged
winning interval gets the same full row/control probability bill. Native
record measurability is proved; no exact reference timestamp is assumed. -/
@[clause "08.28" 23]
theorem result_08_28_23_L634 (rlo rhi : ℝ) (k : ℕ) (hr0 : 0 ≤ rlo)
    (release : ∀ ω ∈ R.stream,
      ((E.supportHistory ω).native H false).release k ∈ Icc rlo rhi)
    (w : Fin N) (hw : E.mind.reads.outputs w = true)
    (deadline : ∀ ω ∈ R.stream,
      hitTime (fun t ↦ R.score ω t w) (E.mind.reads.actionBar + R.scoreError) rhi H ≤ ↑(H : ℝ))
    (separation : ∀ ω ∈ R.stream, ∀ j, j ≠ w → E.mind.reads.outputs j = true →
      hitTime (fun t ↦ R.score ω t w) (E.mind.reads.actionBar + R.scoreError) rhi H <
        hitTime (fun t ↦ R.score ω t j) (E.mind.reads.actionBar - R.scoreError) rlo H)
    (bin : Set ℝ) (hbin : MeasurableSet bin)
    (contains : ∀ ω ∈ R.stream, ∀ t ∈ Icc (0 : ℝ) H,
      hitTime (fun t ↦ R.score ω t w) (E.mind.reads.actionBar - R.scoreError) rlo H ≤
        (t : WithTop ℝ) → (t : WithTop ℝ) ≤
      hitTime (fun t ↦ R.score ω t w) (E.mind.reads.actionBar + R.scoreError) rhi H → t ∈ bin) :
    MeasurableSet {ω | ∃ t ∈ Icc (0 : ℝ) H,
      t ∈ bin ∧ E.supportRecord H false k ω = (t, Sum.inl w)} ∧
    1 - R.bill ≤ E.ground.μ.real {ω | ∃ t ∈ Icc (0 : ℝ) H,
      t ∈ bin ∧ E.supportRecord H false k ω = (t, Sum.inl w)} := by
  exact LocalReference.race_bin_probability R rlo rhi k hr0 release w hw deadline separation bin
    hbin contains

/-- 08.28.24. Qualification and two-error dominance cover every possible
eligibility time and every actual output rival. Native V acts at its own
release, and every containing bin has the same finite bill. -/
@[clause "08.28" 24]
theorem result_08_28_24_L634 (rlo rhi : ℝ) (k : ℕ)
    (hr0 : 0 ≤ rlo) (hrH : rhi ≤ H)
    (release : ∀ ω ∈ R.stream,
      ((E.supportHistory ω).native H false).release k ∈ Icc rlo rhi)
    (w : Fin N) (hw : E.mind.reads.outputs w = true)
    (qual : ∀ ω ∈ R.stream, ∀ t ∈ Icc rlo rhi,
      E.mind.reads.actionBar + R.scoreError ≤ R.score ω t w)
    (gap : ∀ ω ∈ R.stream, ∀ t ∈ Icc rlo rhi,
      ∀ j, j ≠ w → E.mind.reads.outputs j = true →
      2 * R.scoreError < R.score ω t w - R.score ω t j)
    (bin : Set ℝ) (contains : Icc rlo rhi ⊆ bin) :
    1 - R.bill ≤ E.ground.μ.real
      {ω | ∃ t ∈ bin, E.supportRecord H false k ω = (t, Sum.inl w)} := by
  exact LocalReference.qualified_release_probability R rlo rhi k hr0 hrH release w hw qual gap
    bin contains

/-- 08.28.26. All upper reference output scores stay strictly below the
bar over every possible eligible search time. The complete local event
then certifies the actual deferral record, including eligibility after H. -/
@[clause "08.28" 26]
theorem result_08_28_26_L634 (rlo : ℝ) (k : ℕ) (hr0 : 0 ≤ rlo)
    (release : ∀ ω ∈ R.stream, rlo ≤ ((E.supportHistory ω).native H false).release k)
    (quiet : ∀ ω ∈ R.stream, ∀ t ∈ Icc rlo H,
      ∀ j, E.mind.reads.outputs j = true →
        R.score ω t j < E.mind.reads.actionBar - R.scoreError) :
    1 - R.bill ≤ E.ground.μ.real
      {ω | E.supportRecord H false k ω = emptyActionSlot (Fin N)} := by
  exact LocalReference.deferral_probability R rlo k hr0 release quiet

end
end MindFormal.A630MenuSearch
