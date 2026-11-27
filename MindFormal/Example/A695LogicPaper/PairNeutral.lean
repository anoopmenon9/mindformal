import MindFormal.Example.A695LogicPaper.PairMargins

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Natural
noncomputable section
open Set MeasureTheory A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped NNReal BigOperators

namespace Bank
variable {allow : ℝ} (A : Bank Pair.generator Pair.occupancy 100000000 allow)
    {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord 4)) (hB : CompletedEquationGround B)
    (clock : ClockRealization B 100000000
      (Pair.generator.markLaw 100000000 (by norm_num) Pair.rate_cap))

def pairNeutral (w : Word) := experimentWorld A.C.P B hB
  (CalendarRead.horizon A.C) (A.wordWorld B (by norm_num) Pair.rate_cap clock 0 w)

/-- The original acquired event realizes every strict pair
read margin on its actual calendar, and qualifies both later native
first-event constructors without assuming a successful word. -/
theorem pair_neutral_event (r : Fin 3) (w : Word) :
    ∃ S : Set Ω,MeasurableSet S ∧ 1-A.C.price 100000000 ≤ B.μ.real S ∧
      ∀ ω ∈ S,
        (∀ t ∈ Icc (0:ℝ) (CalendarRead.horizon A.C),
          ‖NativeCore.coreState (((A.pairNeutral B hB clock w).supportHistory ω).state t)‖ ≤ 4) ∧
        (∀ t ∈ Icc (0:ℝ) (CalendarRead.horizon A.C),
          ((A.pairNeutral B hB clock w).supportHistory ω).pulse t=0) ∧
        (∀ i,if pairRelation r w.list i then A.pairAlpha r+clearance ≤ mindActivity
          (((A.pairNeutral B hB clock w).supportHistory ω).state (CalendarRead.horizon A.C)) i
        else mindActivity
          (((A.pairNeutral B hB clock w).supportHistory ω).state (CalendarRead.horizon A.C)) i+
            clearance ≤ A.pairAlpha r) ∧
        ∃ i,A.pairAlpha r+2*clearance ≤ mindActivity
          (((A.pairNeutral B hB clock w).supportHistory ω).state
            (A652Semantic.teachingTime A.C.P.activity.ν)) i := by
  obtain ⟨S,hSm,hSp,hS⟩ := A.calendar_endpoint_event B hB Pair.irreducible
    Pair.stationary Pair.occupancy_sum Pair.occupancy_pos (by norm_num) Pair.rate_cap clock
    (A.query 0 w) (A.query_measurable 0 w) (A.query_nonneg 0 w) (A.query_bound 0 w)
    (CueRead.display A.C.P.activity.σ (realDose 0 w)) (A.query_endpoint 0 w)
  refine ⟨S,hSm,hSp,?_⟩
  intro ω hω
  obtain ⟨hcore,hquiet,⟨z,hz,hzb,hread⟩,i,hi⟩ := hS ω hω
  refine ⟨hcore,hquiet,?_,?_⟩
  · intro j
    have hm := A.pair_word_margins r w z hz hzb j
    have he := hread j
    change |mindActivity
      (((A.pairNeutral B hB clock w).supportHistory ω).state (CalendarRead.horizon A.C)) j-z j|
      < 1/10^26 at he
    cases hb : pairRelation r w.list j
    · simp only [hb,Bool.false_eq_true,↓reduceIte] at hm ⊢
      norm_num only [clearance,Nat.reducePow] at hm ⊢
      linarith [(abs_lt.mp he).2]
    · simp only [hb,↓reduceIte] at hm ⊢
      norm_num only [clearance,Nat.reducePow] at hm ⊢
      linarith [(abs_lt.mp he).1]
  · refine ⟨i,?_⟩
    have hα := (A.pair_alpha_bounds r).2.1
    have hA : (3/8:ℝ) ≤ A.scale := A.amplitude_low
    change A.scale/8-1/160 ≤ mindActivity
      (((A.pairNeutral B hB clock w).supportHistory ω).state
        (A652Semantic.teachingTime A.C.P.activity.ν)) i at hi
    norm_num [clearance]
    linarith

end Bank
end
end MindFormal.A695LogicPaper.Natural
