import MindFormal.Tools.GivenHistoryRecords.Routing
import MindFormal.Run.GivenHistoryRecords.Native
import MindFormal.Chapters.Ch14.HeldMargin
import MindTag
set_option linter.style.header false
namespace MindFormal.GivenHistoryRecords
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal BigOperators
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 08.28.16, L576/L585. P: the supplied complete native history on its
original source/sample/time, with every moving value and trace coordinate.
H: a finite consequence list, common state weights/scale, and vanishing
complete routing residual at the actual state for the selected value kind.
C: the full presence-weighted forecast equals that scaled subjective
expectation. Repeated consequence labels sum; unrouted valued contents remain
in the residual. No finite-source restriction, deleted value or step. -/
@[clause "08.28" 16]
theorem result_08_28_16_L576
    (E : GivenCompleteHistory.History (A := A) (N := N) (n := n)
      (V := V) (Λ := Λ) (hB := hB)) (a : A) (ω : Ω) (t : ℝ)
    {S : Type*} [Fintype S] (label : S → Fin (N a)) (p : S → ℝ)
    (mass : ℝ) (b : Fin (n a)) (v : V a)
    (routing : (∑ i, ((E.observed.member a).presence
        (mindTrace (GivenCompleteHistory.state E.observed a ω t) i) -
      ∑ s, if label s = i then mass * p s else 0) *
        mindValue (GivenCompleteHistory.state E.observed a ω t) i b v) = 0) :
    (∑ i, (E.observed.member a).presence
      (mindTrace (GivenCompleteHistory.state E.observed a ω t) i) *
        mindValue (GivenCompleteHistory.state E.observed a ω t) i b v) =
      mass * ∑ s, p s * mindValue (GivenCompleteHistory.state E.observed a ω t)
        (label s) b v := by
  have h := routing_residual label (fun s ↦ mass * p s)
    (fun i ↦ (E.observed.member a).presence
      (mindTrace (GivenCompleteHistory.state E.observed a ω t) i))
    (fun i ↦ mindValue (GivenCompleteHistory.state E.observed a ω t) i b v)
  rw [routing] at h
  simpa only [mul_assoc,← Finset.mul_sum] using sub_eq_zero.mp h

/-- 08.28.25, L576/L585. P: RP1.13's explicitly held scalar comparison
and the computed score of a supplied complete original history. H: positive
rate/shifted requirement, nonnegative release, and the named held-score
identity only on the comparison horizon. C: both scalar and computed-score
first-passage times are maximum of actual eligibility and extended passage,
censored to infinity past the deadline. Unreachable targets, either sign
of the score shift, delayed eligibility and endpoint contact are retained.
This is only the printed held branch; no general writer freeze or step. -/
@[clause "08.28" 25]
theorem result_08_28_25_L576 :
    (∀ {ν target need release H : ℝ}, 0 < ν → 0 < need → 0 ≤ release →
      hitTime (referenceActivity ν target 0) need release H =
        if max (release : WithTop ℝ) (extendedPassageTime ν target 0 need) ≤ (H : WithTop ℝ)
        then max (release : WithTop ℝ) (extendedPassageTime ν target 0 need) else ⊤) ∧
    (∀ (E : GivenCompleteHistory.History (A := A) (N := N) (n := n)
      (V := V) (Λ := Λ) (hB := hB)) (H : ℝ≥0) (a : A) (ω : Ω)
      (ν : ℝ) (target need : Fin (N a) → ℝ), 0 < ν →
      (∀ t ∈ Icc (0 : ℝ) H, ∀ j, score E.observed H a ω t j =
        referenceActivity ν (target j) 0 t + (E.observed.member a).reads.actionBar - need j) →
      ∀ i shift release, 0 < need i+shift → 0 ≤ release →
      hitTime (fun t ↦ score E.observed H a ω t i)
        ((E.observed.member a).reads.actionBar+shift) release H =
        if max (release : WithTop ℝ) (extendedPassageTime ν (target i) 0 (need i+shift)) ≤
            (H : ℝ) then
          max (release : WithTop ℝ)
            (extendedPassageTime ν (target i) 0 (need i+shift)) else ⊤) := by
  refine ⟨@RevealedChoice.held_eligible_time,?_⟩
  intro E H a ω ν target need hν held i shift release hn hr
  have eqtime : hitTime (fun t ↦ score E.observed H a ω t i)
      ((E.observed.member a).reads.actionBar+shift) release H =
      hitTime (fun t ↦ referenceActivity ν (target i) 0 t +
        (E.observed.member a).reads.actionBar-need i)
        ((E.observed.member a).reads.actionBar+shift) release H := by
    unfold hitTime
    have he : {t | t ∈ Icc release (H : ℝ) ∧
        (E.observed.member a).reads.actionBar+shift ≤ score E.observed H a ω t i} =
        {t | t ∈ Icc release (H : ℝ) ∧ (E.observed.member a).reads.actionBar+shift ≤
          referenceActivity ν (target i) 0 t+(E.observed.member a).reads.actionBar-need i} := by
      ext t
      apply and_congr_right
      intro ht
      rw [held t ⟨hr.trans ht.1,ht.2⟩ i]
    rw [he]
  rw [eqtime,RevealedChoice.held_score_time _ _ _ _ _ _ _ hν hn hr]
end
end MindFormal.GivenHistoryRecords
