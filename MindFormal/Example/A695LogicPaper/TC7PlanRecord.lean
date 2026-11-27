import MindFormal.Example.A695LogicPaper.TC7PlanWorld
import MindFormal.Example.A695LogicPaper.TC7PreparedRead
import MindFormal.Example.A695LogicPaper.TC7BeforeRead
import MindFormal.Example.A695LogicPaper.TC7FirstRecord

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MeasureTheory MindFormal.OmissionTests
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {ε noise : ℝ}
    (hε : ε∈Ioc (0 : ℝ) (1/10000000000)) (P : FiniteReadPlan ε) (hn : 0<noise)
    (ground : EquationGround Ω Unit) (complete : CompletedEquationGround ground)
    (continued : Bool) (ω : Ω)

local notation "E" => planExperiment hε P noise hn ground complete continued
local notation "G" => StateExperiment.supportHistory (E) ω

set_option maxHeartbeats 800000 in
-- The own-run assembly unfolds the finite experiment in both native output branches.
/-- An examination corridor and primitive driver allowance imply the
first native answer and retained active coefficients. The full output
prefix, initial release and actual crossing are derived on the own run. -/
theorem plan_native_record (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (hexam : ∀ s∈Icc (0 : ℝ) (examinationCut continued),
      ‖(G).state s-smallState s‖ ≤ min readStep (1/1000))
    (hnoise : ∀ s∈Icc (0 : ℝ) (planHorizon P : ℝ),∀ c,
      |(G).driver s.toNNReal c| ≤ P.b) :
    ((E).supportRecord (planHorizon P) false 0 ω).2=
        (if continued then Sum.inl 0 else Sum.inl 1) ∧
      ∀ s∈Icc (11/10+P.τ) (planHorizon P : ℝ),∀ i : Fin 6,i.val<3 →
        ∀ j : Fin 6,j.val<3 → |(G).W s i j-armRow continued i j| ≤ 4*readStep := by
  have hstart : (G).state 0=smallState 0 :=
    small_experiment_start P.hν P.hlam ε hε.1 noise hn ground complete
      (planHorizon P) (planInput P continued) (protocol_measurable _ _ _ _ _ _)
      (plan_input_bound_nonneg hε) (plan_input_bound hε P continued)
      (plan_input_nonnegative hε P continued) ω
  have hinput (s : ℝ) (hs : s∈Icc (0 : ℝ) (planHorizon P : ℝ)) :
      (G).input s=planInput P continued s :=
    small_experiment_input P.hν P.hlam ε hε.1 noise hn ground complete
      (planHorizon P) (planInput P continued) (protocol_measurable _ _ _ _ _ _)
      (plan_input_bound_nonneg hε) (plan_input_bound hε P continued)
      (plan_input_nonnegative hε P continued) ω hω s hs.1
  have ha : 0 ≤ examinationCut continued := by
    cases continued <;> norm_num [examinationCut]
  have hcut (i j : Fin 6) : |(G).W (examinationCut continued) i j-
      mindRelation (smallState (examinationCut continued)) i j| ≤ readStep := by
    have hcoord := norm_le_pi_norm ((G).state (examinationCut continued)-
      smallState (examinationCut continued)) (.inl (i,j))
    rw [Real.norm_eq_abs] at hcoord
    exact hcoord.trans ((hexam _ ⟨ha,le_rfl⟩).trans (min_le_left _ _))
  have hexamx (s : ℝ) (hs : s∈Icc (0 : ℝ) (examinationCut continued)) (i : Fin 6) :
      |(G).x s i-tc7Levels i| ≤ 1/1000 := by
    have hcoord := norm_le_pi_norm ((G).state s-smallState s) (.inr (.inl i))
    rw [Real.norm_eq_abs] at hcoord
    exact hcoord.trans ((hexam s hs).trans (min_le_right _ _))
  have hpre := native_before_read hε P (G) rfl continued hstart hexamx
    (fun s hs ↦ hinput s ⟨hs.1,by
      change s ≤ 11/10+P.τ+P.L
      linarith [hs.2,P.L_bounds.1]⟩)
    (fun s hs ↦ hnoise s ⟨hs.1,by
      change s ≤ 11/10+P.τ+P.L
      linarith [hs.2,P.L_bounds.1]⟩)
  have hout := native_prepared_read hε P (G) rfl continued hstart hcut hinput hnoise
  have hrows := native_post_instruction_rows hε P (G) rfl continued hstart hcut hinput hnoise
  refine ⟨?_,fun s hs ↦ (hrows s hs).2.1⟩
  have hwin : 3/20 ≤ (G).x (planHorizon P) (if continued then 0 else 1) := by
    by_cases hct : continued=true
    · have h := hout
      rw [ite_eq_left hct] at h
      rw [ite_eq_left hct]
      exact h.1
    · have h := hout
      rw [ite_eq_right hct] at h
      rw [ite_eq_right hct]
      exact h.1
  have hlose : ∀ s∈Icc (11/10+P.τ) (planHorizon P : ℝ),∀ j : Fin 6,
      j≠(if continued then 0 else 1) → j.val<2 → (G).x s j<3/20 := by
    intro s hs j hj hj2
    by_cases hct : continued=true
    · have h := hout
      rw [ite_eq_left hct] at h hj
      have hj1 : j=1 := Fin.ext (by omega)
      subst j
      exact h.2 s hs
    · have h := hout
      rw [ite_eq_right hct] at h hj
      have hj0 : j=0 := Fin.ext (by omega)
      subst j
      exact h.2 s hs
  have hrecord := first_record_of_activity P.hν P.hlam ε hε.1 noise (E) rfl ω
    (planHorizon P) (if continued then 0 else 1)
    (by split_ifs <;> decide) hpre hlose hwin
  simpa only [apply_ite] using hrecord

end
end MindFormal.A695LogicPaper.TC7
