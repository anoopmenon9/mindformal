import MindFormal.Example.A695LogicPaper.RecoveryWorld
import MindFormal.Tools.A695LogicPaper.GroupBattery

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

def recoveryNeutral := experimentWorld A.C.P B hB (CalendarRead.horizon A.C)
  (A.recoveryWorld B (by norm_num) Star.rate_cap clock)

/-- One continued native history has a displaced read and a later return.
The two read certificates use the same original drivers and paid writers. -/
theorem recovery_neutral_event :
    ∃ S : Set Ω,MeasurableSet S ∧ 1-2*A.C.price 1 ≤ B.μ.real S ∧
      ∀ ω ∈ S,
        (∀ t ∈ Icc (0:ℝ) (CalendarRead.horizon A.C),
          ‖NativeCore.coreState (((A.recoveryNeutral B hB clock).supportHistory ω).state t)‖ ≤ 4) ∧
        (∀ t ∈ Icc (0:ℝ) (CalendarRead.horizon A.C),
          ((A.recoveryNeutral B hB clock).supportHistory ω).pulse t=0) ∧
        (∀ r : Fin 2,if r=1 then A.starAlpha 0+clearance ≤ mindActivity
          (((A.recoveryNeutral B hB clock).supportHistory ω).state
            (recoveryTime (CalendarRead.horizon A.C) r)) 2
        else mindActivity (((A.recoveryNeutral B hB clock).supportHistory ω).state
          (recoveryTime (CalendarRead.horizon A.C) r)) 2+clearance ≤ A.starAlpha 0) ∧
        ∃ i,A.starAlpha 0+2*clearance ≤ mindActivity
          (((A.recoveryNeutral B hB clock).supportHistory ω).state
            (A652Semantic.teachingTime A.C.P.activity.ν)) i := by
  have hstage (r : Fin 2) := A.calendar_stage_event B hB Star.irreducible
    Star.stationary Star.occupancy_sum Star.occupancy_pos (by norm_num) Star.rate_cap clock
    A.recoveryQuery A.recovery_query_measurable A.recovery_query_nonneg A.recovery_query_bound
    (recoveryTime (CalendarRead.horizon A.C) r) (A.recovery_times r)
    (CueRead.display A.C.P.activity.σ (recoveryTarget r)) (A.recovery_query_endpoint r)
  choose S hm hp hS using hstage
  let := B.probability
  have hb := A617Judgment.finite_intersection_probability B.μ S hm
    (fun _ ↦ A.C.price 1) hp
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
  refine ⟨⋂ r,S r,hb.1,hb.2,?_⟩
  intro ω hω
  have hzero := hS 0 ω (mem_iInter.mp hω 0)
  refine ⟨hzero.1,hzero.2.1,?_,?_⟩
  · intro r
    obtain ⟨_,_,⟨z,hz,hzb,hread⟩,_⟩ := hS r ω (mem_iInter.mp hω r)
    have hh := A.recovery_read_margins r z hz hzb
    have he := hread 2
    change |mindActivity (((A.recoveryNeutral B hB clock).supportHistory ω).state
      (recoveryTime (CalendarRead.horizon A.C) r)) 2-z 2| < 1/10^26 at he
    split_ifs at hh ⊢ with hr
    · norm_num [clearance] at hh ⊢
      linarith [(abs_lt.mp he).1]
    · norm_num [clearance] at hh ⊢
      linarith [(abs_lt.mp he).2]
  · obtain ⟨i,hi⟩ := hzero.2.2.2
    refine ⟨i,?_⟩
    have hα := (A.star_alpha_bounds 0).2.1
    have hA : (3/8:ℝ) ≤ A.scale := A.amplitude_low
    change A.scale/8-1/160 ≤ mindActivity
      (((A.recoveryNeutral B hB clock).supportHistory ω).state
        (A652Semantic.teachingTime A.C.P.activity.ν)) i at hi
    norm_num [clearance]
    linarith

end Bank
end
end MindFormal.A695LogicPaper.Natural
