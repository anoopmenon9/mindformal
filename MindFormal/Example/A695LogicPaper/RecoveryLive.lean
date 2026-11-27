import MindFormal.Example.A695LogicPaper.RecoveryNeutral
import MindFormal.Example.A695LogicPaper.StarLive
import MindFormal.Example.A695LogicPaper.AtParameter
import MindFormal.Tools.A695LogicPaper.GroupBattery

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Natural
noncomputable section
open Set MeasureTheory A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily NativeCore
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq

namespace Bank
variable {allow : ℝ} (A : Bank Star.generator Star.occupancy 1 allow)

variable {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord 4)) (hB : CompletedEquationGround B)
    (clock : ClockRealization B 1 (Star.generator.markLaw 1 (by norm_num) Star.rate_cap))

def recoveryTrial (ε : ℝ) (he : 0 < ε) (he1 : ε < 1) :=
  Live.liveExperiment A.C.P ε (A.starAlpha 0) he he1 (A.star_alpha_bounds 0).1 B hB
    (CalendarRead.horizon A.C) (A.recoveryWorld B (by norm_num) Star.rate_cap clock)

def RecoveryTeaching (ε : ℝ) (he : 0 < ε) (he1 : ε < 1) (ω : Ω) : Prop :=
  let R := (A.recoveryTrial B hB clock ε he he1).supportHistory ω
  ∃ tf ifocus ta iact,
    tf ∈ Icc (0:ℝ) (A652Semantic.teachingTime A.C.P.activity.ν) ∧
    ((R.native (CalendarRead.horizon A.C) true).search 0).event=some (tf,ifocus) ∧
    ta ∈ Icc (0:ℝ) (A652Semantic.teachingTime A.C.P.activity.ν) ∧
    ((R.native (CalendarRead.horizon A.C) false).search 0).event=some (ta,iact) ∧
    ta+1/48 < CalendarRead.horizon A.C ∧
    Live.actReturn ε (ta+1/48,actionPast (ta+1/48)
      (((R.toFinite (ta+1/48).toNNReal).coupledHistory false).val)) iact=ε ∧
    R.input (ta+1/48) iact=A.recoveryInput B (by norm_num) Star.rate_cap clock ω (ta+1/48) iact+ε

/-- One positive perturbation, selected before the grounds and words,
preserves the displacement and return reads and their actual native
first events and strict-past input returns. -/
theorem recovery_live (ε : ℝ) (he : 0 < ε) (he1 : ε < 1)
    (he2 : 2*ε < clearance) (herr : A.comparisonError ε < min 1 clearance) :
    ∃ S : Set Ω,MeasurableSet S ∧ 1-2*A.C.price 1 ≤ B.μ.real S ∧
      ∀ ω ∈ S,
        (∀ r : Fin 2,A.starAlpha 0 ≤ mindActivity
          (((A.recoveryTrial B hB clock ε he he1).supportHistory ω).state
            (recoveryTime (CalendarRead.horizon A.C) r)) 2 ↔ r=1) ∧
        A.RecoveryTeaching B hB clock ε he he1 ω := by
  obtain ⟨S,hSm,hSp,hS⟩ := A.recovery_neutral_event B hB clock
  obtain ⟨V,hVm,hVp,hV⟩ := Live.at_parameter (N := 4) A.C.P (A.starAlpha 0)
    (A.star_alpha_bounds 0).1 ε he he1 B hB (CalendarRead.horizon A.C)
    (A.recoveryWorld B (by norm_num) Star.rate_cap clock)
    (A.recoveryInput B (by norm_num) Star.rate_cap clock)
    (U := max A.C.D.U (4*A.C.P.activity.σ)) (R := 4) (d := clearance)
    (A.recovery_world_input B (by norm_num) Star.rate_cap clock)
    (A.C.D.U_pos.le.trans (le_max_left _ _)) (by norm_num : (0:ℝ) ≤ 4) he2 herr
    (A.recovery_input_bounds B (by norm_num) Star.rate_cap clock)
    (fun r : Fin 2 ↦ ⟨recoveryTime (CalendarRead.horizon A.C) r,
      (show 0 ≤ (A.C.T:ℝ)+A.C.J.Lq+2*readWindow from by
        have ht := A.C.T.coe_nonneg
        have hl := A.C.J.Lq.coe_nonneg
        norm_num [readWindow]
        linarith).trans (A.recovery_times r).1,(A.recovery_times r).2⟩)
    (fun _ ↦ 2) (fun r ↦ decide (r=1)) (fun _ ↦ A.starAlpha 0)
    (A652Semantic.teachingTime A.C.P.activity.ν)
    A.teaching_before_end.1 A.teaching_before_end.2 S hSm hSp
      (by simpa only [decide_eq_true_eq,recoveryNeutral] using hS)
  refine ⟨V,hVm,hVp,?_⟩
  intro ω hω
  obtain ⟨hbits,hTeach⟩ := hV ω hω
  refine ⟨?_,?_⟩
  swap
  · simpa only [RecoveryTeaching,recoveryTrial] using hTeach
  intro r
  simpa only [decide_eq_true_eq,recoveryTrial] using hbits r

end Bank

/-- An acquired finite live instance displaces and restores one conclusion
within the same history. The complete two-read failure bill is paid. -/
theorem acquired_recovery_family {failure : ℝ} (hf : 0 < failure) :
    ∃ A : Bank Star.generator Star.occupancy 1 (failure/2),
      ∃ (ε : ℝ) (he : 0 < ε) (he1 : ε < 1),
        ∀ (Ω : Type*) [MeasurableSpace Ω] (B : EquationGround Ω (Coord 4))
          (hB : CompletedEquationGround B)
          (clock : ClockRealization B 1
            (Star.generator.markLaw 1 (by norm_num) Star.rate_cap)),
          ∃ S : Set Ω,MeasurableSet S ∧ 1-failure ≤ B.μ.real S ∧
            ∀ ω ∈ S,
              (∀ r : Fin 2,A.starAlpha 0 ≤ mindActivity
                (((A.recoveryTrial B hB clock ε he he1).supportHistory ω).state
                  (recoveryTime (CalendarRead.horizon A.C) r)) 2 ↔ r=1) ∧
              A.RecoveryTeaching B hB clock ε he he1 ω := by
  obtain ⟨A⟩ := bank_exists Star.generator Star.irreducible Star.occupancy Star.stationary
    Star.occupancy_sum Star.occupancy_pos 1 (by norm_num) Star.rate_cap
    (by positivity : 0 < failure/2)
  obtain ⟨ε,he,he1,he2,herr,_⟩ := A.star_live_parameter
  refine ⟨A,ε,he,he1,?_⟩
  intro Ω _ B hB clock
  obtain ⟨S,hSm,hSp,hS⟩ := A.recovery_live B hB clock ε he he1 he2 herr
  refine ⟨S,hSm,?_,hS⟩
  linarith [A.price]

end
end MindFormal.A695LogicPaper.Natural
