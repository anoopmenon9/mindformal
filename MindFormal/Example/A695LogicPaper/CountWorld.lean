import MindFormal.Example.A695LogicPaper.CountRead

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Natural
noncomputable section
open Set MeasureTheory A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped NNReal BigOperators

namespace Bank
variable {Q : Generator (Fin 4)} {d : Fin 4 → ℝ} {q : ℝ≥0} {allow : ℝ}
    (A : Bank Q d q allow)

def countQuery (w : Word) (t : ℝ) (i : Port) : ℝ := A.query 1 w t i/16

theorem count_query_measurable (w : Word) (i : Port) :
    Measurable (fun t ↦ A.countQuery w t i) :=
  (A.query_measurable 1 w i).div_const 16

theorem count_query_nonneg (w : Word) (t : ℝ) (i : Port) :
    0 ≤ A.countQuery w t i := div_nonneg (A.query_nonneg 1 w t i) (by norm_num)

theorem count_query_bound (w : Word) (t : ℝ) (i : Port) :
    A.countQuery w t i ≤ 4*A.C.P.activity.σ := by
  have hh := A.query_bound 1 w t i
  have hs := A.C.P.activity.σ_pos
  unfold countQuery
  linarith

theorem count_query_endpoint (w : Word) (t : ℝ)
    (ht : t ∈ Icc ((CalendarRead.horizon A.C:ℝ)-readWindow) (CalendarRead.horizon A.C))
    (i : Port) :
    |A.countQuery w t i-CueRead.display A.C.P.activity.σ (realCountDose w) i| ≤
      A.C.P.activity.σ*(3/10^28) := by
  have hh := A.query_endpoint 1 w t ht i
  have hid : CueRead.display A.C.P.activity.σ (realCountDose w) i=
      CueRead.display A.C.P.activity.σ (realDose 1 w) i/16 := by
    norm_num [CueRead.display,realCountDose,countDose,realDose,wordDose]
    ring
  rw [hid]
  unfold countQuery
  rw [← sub_div,abs_div]
  norm_num only [abs_of_pos (by norm_num : (0:ℝ) < 16)]
  have hs := A.C.P.activity.σ_pos
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord 4)) (hB : CompletedEquationGround B)
    (hq : 0 < (q:ℝ)) (hcap : ∀ i,-(q:ℝ) ≤ Q.Q i i)
    (clock : ClockRealization B q (Q.markLaw q hq hcap))

def countWorld (w : Word) : ConstructedWorld (mind A.C.P) B :=
  CalendarRead.world B Q d q hq hcap clock A.C 0 (A.countQuery w)
    (A.count_query_measurable w) (A.count_query_nonneg w) (A.count_query_bound w)

def countInput (w : Word) (ω : Ω) (t : ℝ) : Port → ℝ :=
  CalendarProgram.input B q (Q.markLaw q hq hcap) clock A.C.D.U A.C.J.Lq
    (CalendarRead.episodeCap A.C) A.C.T 0 (A.countQuery w) ω t

theorem count_world_input (w : Word) (ω : Ω) (t : ℝ)
    (h : FiniteActionHistory Port) :
    (A.countWorld B hq hcap clock w).world t h ω=A.countInput B hq hcap clock w ω t := rfl

theorem count_input_bounds (w : Word) (ω : Ω) (t : ℝ) :
    0 ≤ A.countInput B hq hcap clock w ω t ∧
      ‖A.countInput B hq hcap clock w ω t‖ ≤ max A.C.D.U (4*A.C.P.activity.σ) := by
  have hc : 0 ≤ max A.C.D.U (4*A.C.P.activity.σ) :=
    A.C.D.U_pos.le.trans (le_max_left _ _)
  have hU := A.C.D.U_pos
  constructor
  · intro i
    unfold countInput CalendarProgram.input
    split_ifs
    · unfold trainInput portSignal
      split_ifs <;> positivity
    · rfl
    · exact A.count_query_nonneg w t i
  · apply (pi_norm_le_iff_of_nonneg hc).mpr
    intro i
    unfold countInput CalendarProgram.input
    split_ifs
    · unfold trainInput portSignal
      split_ifs
      · simpa only [Real.norm_eq_abs,abs_of_pos A.C.D.U_pos] using le_max_left A.C.D.U _
      · simpa only [norm_zero] using hc
    · simpa only [Pi.zero_apply,norm_zero] using hc
    · rw [Real.norm_eq_abs,abs_of_nonneg (A.count_query_nonneg w t i)]
      exact (A.count_query_bound w t i).trans (le_max_right _ _)

end Bank
end
end MindFormal.A695LogicPaper.Natural
