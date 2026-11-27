import MindFormal.Example.A695LogicPaper.CountWorld

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Natural
noncomputable section
open Set MeasureTheory A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped NNReal BigOperators

namespace Bank
variable {allow : ℝ} (A : Bank Star.generator Star.occupancy 1 allow)
    {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord 4)) (hB : CompletedEquationGround B)
    (clock : ClockRealization B 1 (Star.generator.markLaw 1 (by norm_num) Star.rate_cap))

def countNeutral (w : Word) := experimentWorld A.C.P B hB
  (CalendarRead.horizon A.C) (A.countWorld B (by norm_num) Star.rate_cap clock w)

/-- The original acquired event realizes every strict count-two
read margin on its actual calendar, and qualifies both later native
first-event constructors without assuming a successful word. -/
theorem count_neutral_event (w : Word) :
    ∃ S : Set Ω,MeasurableSet S ∧ 1-A.C.price 1 ≤ B.μ.real S ∧
      ∀ ω ∈ S,
        (∀ t ∈ Icc (0:ℝ) (CalendarRead.horizon A.C),
          ‖NativeCore.coreState (((A.countNeutral B hB clock w).supportHistory ω).state t)‖ ≤ 4) ∧
        (∀ t ∈ Icc (0:ℝ) (CalendarRead.horizon A.C),
          ((A.countNeutral B hB clock w).supportHistory ω).pulse t=0) ∧
        (∀ i,if countTwo w.list i then A.countAlpha+clearance ≤ mindActivity
          (((A.countNeutral B hB clock w).supportHistory ω).state (CalendarRead.horizon A.C)) i
        else mindActivity
          (((A.countNeutral B hB clock w).supportHistory ω).state (CalendarRead.horizon A.C)) i+
            clearance ≤ A.countAlpha) ∧
        ∃ i,A.countAlpha+2*clearance ≤ mindActivity
          (((A.countNeutral B hB clock w).supportHistory ω).state
            (A652Semantic.teachingTime A.C.P.activity.ν)) i := by
  obtain ⟨S,hSm,hSp,hS⟩ := A.calendar_endpoint_event B hB Star.irreducible
    Star.stationary Star.occupancy_sum Star.occupancy_pos (by norm_num) Star.rate_cap clock
    (A.countQuery w) (A.count_query_measurable w) (A.count_query_nonneg w) (A.count_query_bound w)
    (CueRead.display A.C.P.activity.σ (realCountDose w)) (A.count_query_endpoint w)
  refine ⟨S,hSm,hSp,?_⟩
  intro ω hω
  obtain ⟨hcore,hquiet,⟨z,hz,hzb,hread⟩,i,hi⟩ := hS ω hω
  refine ⟨hcore,hquiet,?_,?_⟩
  · intro j
    have hm := A.count_word_margins w z hz hzb j
    have he := hread j
    change |mindActivity
      (((A.countNeutral B hB clock w).supportHistory ω).state (CalendarRead.horizon A.C)) j-z j|
      < 1/10^26 at he
    cases hb : countTwo w.list j
    · simp only [hb,Bool.false_eq_true,↓reduceIte] at hm ⊢
      norm_num only [clearance,Nat.reducePow] at hm ⊢
      linarith [(abs_lt.mp he).2]
    · simp only [hb,↓reduceIte] at hm ⊢
      norm_num only [clearance,Nat.reducePow] at hm ⊢
      linarith [(abs_lt.mp he).1]
  · refine ⟨i,?_⟩
    have hα := (A.count_alpha_bounds).2.1
    have hA : (99/100:ℝ) < A.scale := A.amplitude_large
    change A.scale/8-1/160 ≤ mindActivity
      (((A.countNeutral B hB clock w).supportHistory ω).state
        (A652Semantic.teachingTime A.C.P.activity.ν)) i at hi
    norm_num [clearance]
    linarith

end Bank
end
end MindFormal.A695LogicPaper.Natural
