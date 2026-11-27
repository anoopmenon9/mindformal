import MindFormal.Example.A695LogicPaper.CalendarEndpoint
import MindFormal.Example.A695LogicPaper.StarMargins
import MindFormal.Example.A695LogicPaper.RecoveryRead
import MindFormal.Example.A695LogicPaper.CalendarStage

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

def recoveryQuery (t : ℝ) (i : Port) : ℝ :=
  A.C.P.activity.σ*recoveryDose (CalendarRead.horizon A.C) t i

theorem recovery_query_measurable (i : Port) :
    Measurable (fun t ↦ A.recoveryQuery t i) :=
  measurable_const.mul (recovery_measurable (CalendarRead.horizon A.C) i)

theorem recovery_query_nonneg (t : ℝ) (i : Port) : 0 ≤ A.recoveryQuery t i :=
  mul_nonneg A.C.P.activity.σ_pos.le (recovery_bounds (CalendarRead.horizon A.C) t i).1

theorem recovery_query_bound (t : ℝ) (i : Port) :
    A.recoveryQuery t i ≤ 4*A.C.P.activity.σ := by
  have hh := mul_le_mul_of_nonneg_left
    (recovery_bounds (CalendarRead.horizon A.C) t i).2 A.C.P.activity.σ_pos.le
  unfold recoveryQuery
  linarith [A.C.P.activity.σ_pos]

theorem recovery_query_endpoint (r : Fin 2) (t : ℝ)
    (ht : t ∈ Icc (recoveryTime (CalendarRead.horizon A.C) r-readWindow)
      (recoveryTime (CalendarRead.horizon A.C) r)) (i : Port) :
    |A.recoveryQuery t i-CueRead.display A.C.P.activity.σ (recoveryTarget r) i| ≤
      A.C.P.activity.σ*(3/10^28) := by
  unfold recoveryQuery CueRead.display
  rw [← mul_sub,abs_mul,abs_of_pos A.C.P.activity.σ_pos]
  exact mul_le_mul_of_nonneg_left
    (recovery_settling (CalendarRead.horizon A.C) r ht i) A.C.P.activity.σ_pos.le

theorem recovery_times (r : Fin 2) :
    recoveryTime (CalendarRead.horizon A.C) r ∈
      Icc ((A.C.T:ℝ)+A.C.J.Lq+2*readWindow) (CalendarRead.horizon A.C) := by
  fin_cases r
  · dsimp [recoveryTime,CalendarRead.horizon,NNReal.coe_add]
    rw [A.duration]
    norm_num [readWindow]
    linarith
  · dsimp [recoveryTime,CalendarRead.horizon,NNReal.coe_add]
    rw [A.duration]
    norm_num [readWindow]

variable {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord 4)) (hB : CompletedEquationGround B)
    (hq : 0 < (q:ℝ)) (hcap : ∀ i,-(q:ℝ) ≤ Q.Q i i)
    (clock : ClockRealization B q (Q.markLaw q hq hcap))

def recoveryWorld : ConstructedWorld (mind A.C.P) B :=
  CalendarRead.world B Q d q hq hcap clock A.C 0 (A.recoveryQuery)
    (A.recovery_query_measurable) (A.recovery_query_nonneg) (A.recovery_query_bound)

def recoveryInput (ω : Ω) (t : ℝ) : Port → ℝ :=
  CalendarProgram.input B q (Q.markLaw q hq hcap) clock A.C.D.U A.C.J.Lq
    (CalendarRead.episodeCap A.C) A.C.T 0 (A.recoveryQuery) ω t

theorem recovery_world_input (ω : Ω) (t : ℝ)
    (h : FiniteActionHistory Port) :
    (A.recoveryWorld B hq hcap clock).world t h ω=A.recoveryInput B hq hcap clock ω t := rfl

theorem recovery_input_bounds (ω : Ω) (t : ℝ) :
    0 ≤ A.recoveryInput B hq hcap clock ω t ∧
      ‖A.recoveryInput B hq hcap clock ω t‖ ≤ max A.C.D.U (4*A.C.P.activity.σ) := by
  have hc : 0 ≤ max A.C.D.U (4*A.C.P.activity.σ) :=
    A.C.D.U_pos.le.trans (le_max_left _ _)
  have hU := A.C.D.U_pos
  constructor
  · intro i
    unfold recoveryInput CalendarProgram.input
    split_ifs
    · unfold trainInput portSignal
      split_ifs <;> positivity
    · rfl
    · exact A.recovery_query_nonneg t i
  · apply (pi_norm_le_iff_of_nonneg hc).mpr
    intro i
    unfold recoveryInput CalendarProgram.input
    split_ifs
    · unfold trainInput portSignal
      split_ifs
      · simpa only [Real.norm_eq_abs,abs_of_pos A.C.D.U_pos] using le_max_left A.C.D.U _
      · simpa only [norm_zero] using hc
    · simpa only [Pi.zero_apply,norm_zero] using hc
    · rw [Real.norm_eq_abs,abs_of_nonneg (A.recovery_query_nonneg t i)]
      exact (A.recovery_query_bound t i).trans (le_max_right _ _)

end Bank
end
end MindFormal.A695LogicPaper.Natural
