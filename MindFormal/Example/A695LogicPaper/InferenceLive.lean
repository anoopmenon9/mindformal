import MindFormal.Example.A695LogicPaper.InferenceNeutral
import MindFormal.Tools.A695LogicPaper.DeadlineInstrument
import MindFormal.Tools.A617Judgment.EpisodeBatteryProbability

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Inferences
noncomputable section
open Set MeasureTheory A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped NNReal BigOperators
namespace Bank
variable {allow : ℝ} (A : Bank allow)

def comparisonError (ε : ℝ) : ℝ :=
  2*(Live.transferF (N := 4) A.C.P (max A.C.D.U A.C.P.activity.σ) (4+1)*ε*
    NativeRead.horizon A.C)*Real.exp
      (2*Live.transferL (N := 4) A.C.P (max A.C.D.U A.C.P.activity.σ) (4+1)*
        NativeRead.horizon A.C)

theorem live_parameter : ∃ ε : ℝ,0 < ε ∧ ε < 1 ∧ 2*ε < A.alpha/100 ∧
    A.comparisonError ε < min 1 (A.alpha/100) :=
  Live.finite_parameter (N := 4) A.C.P (NativeRead.horizon A.C)
    (U := max A.C.D.U A.C.P.activity.σ) (R := 4) (d := A.alpha/100)
    (A.C.D.U_pos.le.trans (le_max_left _ _)) (by norm_num : (0:ℝ) ≤ 4)
    (div_pos A.alpha_pos (by norm_num))

variable {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord 4)) (hB : CompletedEquationGround B)
    (clock : ClockRealization B 10 (generator.markLaw 10 (by norm_num) rate_cap))

def NativeTeaching (ε : ℝ) (he : 0 < ε) (he1 : ε < 1) (i : Fin 4) (ω : Ω) : Prop :=
  let R := (A.nativeTrial B hB clock ε he he1 i).supportHistory ω
  ∃ tf ifocus ta iact,
    tf ∈ Icc (0:ℝ) (A652Semantic.teachingTime A.C.P.activity.ν) ∧
    ((R.native (NativeRead.horizon A.C) true).search 0).event=some (tf,ifocus) ∧
    ta ∈ Icc (0:ℝ) (A652Semantic.teachingTime A.C.P.activity.ν) ∧
    ((R.native (NativeRead.horizon A.C) false).search 0).event=some (ta,iact) ∧
    ta+1/48 < NativeRead.horizon A.C ∧
    Live.actReturn ε (ta+1/48,actionPast (ta+1/48)
      (((R.toFinite (ta+1/48).toNNReal).coupledHistory false).val)) iact=ε ∧
    R.input (ta+1/48) iact=A.trialInput B clock i ω (ta+1/48) iact+ε

/-- One fixed live mind, original-noise coupling and actual return serve
every deadline for this premise. -/
theorem live_trial_event (ε : ℝ) (he : 0 < ε) (he1 : ε < 1)
    (he2 : 2*ε < A.alpha/100)
    (herr : A.comparisonError ε < min 1 (A.alpha/100)) (i : Fin 4) :
    ∃ S : Set Ω,MeasurableSet S ∧ 1-A.C.price 10 ≤ B.μ.real S ∧
      ∀ ω ∈ S,
        (∀ j : Fin 3,A.alpha ≤ mindActivity
          (((A.nativeTrial B hB clock ε he he1 i).supportHistory ω).state (A.read j))
            (receiver i) ↔ i.val ≤ j.val) ∧
        A.NativeTeaching B hB clock ε he he1 i ω := by
  obtain ⟨S,hSm,hSp,hS⟩ := A.neutral_trial_certificate B hB clock i
  obtain ⟨V,hVm,hVp,hV⟩ := Live.at_parameter (N := 4) A.C.P A.alpha A.alpha_pos ε he he1
    B hB (NativeRead.horizon A.C) (A.trialWorld B clock i) (A.trialInput B clock i)
    (U := max A.C.D.U A.C.P.activity.σ) (R := 4) (d := A.alpha/100)
    (A.trialWorld_input B clock i) (A.C.D.U_pos.le.trans (le_max_left _ _))
    (by norm_num : (0:ℝ) ≤ 4) he2 herr (A.trialInput_bounds B clock i)
    A.read (fun _ : Fin 3 ↦ receiver i) (fun j ↦ decide (i.val ≤ j.val)) (fun _ ↦ A.alpha)
    (A652Semantic.teachingTime A.C.P.activity.ν)
    A.teaching_before_end.1 A.teaching_before_end.2 S hSm hSp hS
  refine ⟨V,hVm,hVp,?_⟩
  intro ω hω
  obtain ⟨hread,hreturn⟩ := hV ω hω
  refine ⟨?_,hreturn⟩
  intro j
  simpa only [nativeTrial,decide_eq_true_eq] using hread j

theorem live_battery (ε : ℝ) (he : 0 < ε) (he1 : ε < 1)
    (he2 : 2*ε < A.alpha/100)
    (herr : A.comparisonError ε < min 1 (A.alpha/100)) :
    ∃ S : Set Ω,MeasurableSet S ∧ 1-4*A.C.price 10 ≤ B.μ.real S ∧
      ∀ ω ∈ S,∀ i : Fin 4,
        (∀ j : Fin 3,A.alpha ≤ mindActivity
          (((A.nativeTrial B hB clock ε he he1 i).supportHistory ω).state (A.read j))
            (receiver i) ↔ i.val ≤ j.val) ∧
        A.NativeTeaching B hB clock ε he he1 i ω := by
  let := B.probability
  choose S hm hp hS using A.live_trial_event B hB clock ε he he1 he2 herr
  have hb := A617Judgment.finite_intersection_probability B.μ S hm
    (fun _ : Fin 4 ↦ A.C.price 10) hp
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
  exact ⟨⋂ i,S i,hb.1,hb.2,fun ω hω i ↦ hS i ω (mem_iInter.mp hω i)⟩

def endorsement (ε : ℝ) (he : 0 < ε) (he1 : ε < 1) (i : Fin 4) : ℝ :=
  (instrumentLaw B.μ).real {z : Ω × Fin 3 | A.alpha ≤ mindActivity
    (((A.nativeTrial B hB clock ε he he1 i).supportHistory z.1).state (A.read z.2))
      (receiver i)}

theorem endorsement_bounds (ε : ℝ) (he : 0 < ε) (he1 : ε < 1)
    (he2 : 2*ε < A.alpha/100)
    (herr : A.comparisonError ε < min 1 (A.alpha/100)) (i : Fin 4) :
    idealRate i-A.C.price 10 ≤ A.endorsement B hB clock ε he he1 i ∧
      A.endorsement B hB clock ε he he1 i ≤ idealRate i+A.C.price 10 := by
  let := B.probability
  obtain ⟨S,hSm,hSp,hS⟩ := A.live_trial_event B hB clock ε he he1 he2 herr i
  exact complete_event_bill B.μ hSm hSp _ i (fun ω hω ↦ (hS ω hω).1)

end Bank
end
end MindFormal.A695LogicPaper.Inferences
