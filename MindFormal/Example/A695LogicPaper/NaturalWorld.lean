import MindFormal.Example.A695LogicPaper.CalendarEndpoint
import MindFormal.Example.A695LogicPaper.StarMargins
import MindFormal.Tools.A695LogicPaper.PhysicalDisplays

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

def query (r : Fin 3) (w : Word) (t : ℝ) (i : Port) : ℝ :=
  A.C.P.activity.σ*physicalDose r (CalendarRead.horizon A.C) w t i

theorem query_measurable (r : Fin 3) (w : Word) (i : Port) :
    Measurable (fun t ↦ A.query r w t i) :=
  measurable_const.mul (physical_measurable r (CalendarRead.horizon A.C) w i)

theorem query_nonneg (r : Fin 3) (w : Word) (t : ℝ) (i : Port) :
    0 ≤ A.query r w t i :=
  mul_nonneg A.C.P.activity.σ_pos.le (physical_bounds r (CalendarRead.horizon A.C) w t i).1

theorem query_bound (r : Fin 3) (w : Word) (t : ℝ) (i : Port) :
    A.query r w t i ≤ 4*A.C.P.activity.σ := by
  have hh := mul_le_mul_of_nonneg_left
    (physical_bounds r (CalendarRead.horizon A.C) w t i).2 A.C.P.activity.σ_pos.le
  simpa only [query,mul_comm] using hh

theorem query_endpoint (r : Fin 3) (w : Word) (t : ℝ)
    (ht : t ∈ Icc ((CalendarRead.horizon A.C:ℝ)-readWindow) (CalendarRead.horizon A.C))
    (i : Port) :
    |A.query r w t i-CueRead.display A.C.P.activity.σ (realDose r w) i| ≤
      A.C.P.activity.σ*(3/10^28) := by
  unfold query CueRead.display realDose
  rw [← mul_sub,abs_mul,abs_of_pos A.C.P.activity.σ_pos]
  exact mul_le_mul_of_nonneg_left (physical_settling r (CalendarRead.horizon A.C) w ht i)
    A.C.P.activity.σ_pos.le

variable {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord 4)) (hB : CompletedEquationGround B)
    (hq : 0 < (q:ℝ)) (hcap : ∀ i,-(q:ℝ) ≤ Q.Q i i)
    (clock : ClockRealization B q (Q.markLaw q hq hcap))

def wordWorld (r : Fin 3) (w : Word) : ConstructedWorld (mind A.C.P) B :=
  CalendarRead.world B Q d q hq hcap clock A.C 0 (A.query r w)
    (A.query_measurable r w) (A.query_nonneg r w) (A.query_bound r w)

def wordInput (r : Fin 3) (w : Word) (ω : Ω) (t : ℝ) : Port → ℝ :=
  CalendarProgram.input B q (Q.markLaw q hq hcap) clock A.C.D.U A.C.J.Lq
    (CalendarRead.episodeCap A.C) A.C.T 0 (A.query r w) ω t

theorem word_world_input (r : Fin 3) (w : Word) (ω : Ω) (t : ℝ)
    (h : FiniteActionHistory Port) :
    (A.wordWorld B hq hcap clock r w).world t h ω=A.wordInput B hq hcap clock r w ω t := rfl

theorem word_input_bounds (r : Fin 3) (w : Word) (ω : Ω) (t : ℝ) :
    0 ≤ A.wordInput B hq hcap clock r w ω t ∧
      ‖A.wordInput B hq hcap clock r w ω t‖ ≤ max A.C.D.U (4*A.C.P.activity.σ) := by
  have hc : 0 ≤ max A.C.D.U (4*A.C.P.activity.σ) :=
    A.C.D.U_pos.le.trans (le_max_left _ _)
  have hU := A.C.D.U_pos
  constructor
  · intro i
    unfold wordInput CalendarProgram.input
    split_ifs
    · unfold trainInput portSignal
      split_ifs <;> positivity
    · rfl
    · exact A.query_nonneg r w t i
  · apply (pi_norm_le_iff_of_nonneg hc).mpr
    intro i
    unfold wordInput CalendarProgram.input
    split_ifs
    · unfold trainInput portSignal
      split_ifs
      · simpa only [Real.norm_eq_abs,abs_of_pos A.C.D.U_pos] using le_max_left A.C.D.U _
      · simpa only [norm_zero] using hc
    · simpa only [Pi.zero_apply,norm_zero] using hc
    · rw [Real.norm_eq_abs,abs_of_nonneg (A.query_nonneg r w t i)]
      exact (A.query_bound r w t i).trans (le_max_right _ _)

omit B hB hq hcap clock in
theorem teaching_before_end : 0 ≤ A652Semantic.teachingTime A.C.P.activity.ν ∧
    A652Semantic.teachingTime A.C.P.activity.ν+1/24 ≤ CalendarRead.horizon A.C := by
  have hi : A.C.P.activity.ν⁻¹ < (1/2:ℝ) := A.fast.trans_le (by norm_num [fastGoal])
  have hl : Real.log (2:ℝ) ≤ 1 := by
    convert Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2) using 1
    norm_num
  have ht : A652Semantic.teachingTime A.C.P.activity.ν < 1/2 :=
    (div_le_div_of_nonneg_right hl A.C.P.activity.ν_pos.le).trans_lt
      (by simpa only [one_div] using hi)
  have hTH : A.C.T ≤ CalendarRead.horizon A.C :=
    (le_add_of_nonneg_right A.C.J.Lq.coe_nonneg).trans
      (le_add_of_nonneg_right A.C.J.H.coe_nonneg)
  refine ⟨(A652Semantic.teachingTime_pos A.C.P.activity.ν_pos).le,?_⟩
  have hh : (A.C.T:ℝ) ≤ CalendarRead.horizon A.C := by exact_mod_cast hTH
  linarith [A.training_time]

end Bank
end
end MindFormal.A695LogicPaper.Natural
