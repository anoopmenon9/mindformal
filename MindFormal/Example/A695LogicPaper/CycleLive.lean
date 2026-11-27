import MindFormal.Example.A695LogicPaper.CycleNeutral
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
variable {allow : ℝ} (A : Bank Cycle.generator Cycle.occupancy 1 allow)

variable {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord 4)) (hB : CompletedEquationGround B)
    (clock : ClockRealization B 1 (Cycle.generator.markLaw 1 (by norm_num) Cycle.rate_cap))

def cycleTrial (ε : ℝ) (he : 0 < ε) (he1 : ε < 1) (w : Word) :=
  Live.liveExperiment A.C.P ε (A.cycleAlpha) he he1 (A.cycle_alpha_bounds).1 B hB
    (CalendarRead.horizon A.C) (A.wordWorld B (by norm_num) Cycle.rate_cap clock 0 w)

def CycleTeaching (ε : ℝ) (he : 0 < ε) (he1 : ε < 1) (w : Word) (ω : Ω) : Prop :=
  let R := (A.cycleTrial B hB clock ε he he1 w).supportHistory ω
  ∃ tf ifocus ta iact,
    tf ∈ Icc (0:ℝ) (A652Semantic.teachingTime A.C.P.activity.ν) ∧
    ((R.native (CalendarRead.horizon A.C) true).search 0).event=some (tf,ifocus) ∧
    ta ∈ Icc (0:ℝ) (A652Semantic.teachingTime A.C.P.activity.ν) ∧
    ((R.native (CalendarRead.horizon A.C) false).search 0).event=some (ta,iact) ∧
    ta+1/48 < CalendarRead.horizon A.C ∧
    Live.actReturn ε (ta+1/48,actionPast (ta+1/48)
      (((R.toFinite (ta+1/48).toNNReal).coupledHistory false).val)) iact=ε ∧
    R.input (ta+1/48) iact=A.wordInput B (by norm_num) Cycle.rate_cap clock 0 w ω (ta+1/48) iact+ε

/-- One positive perturbation, selected before the grounds and words,
preserves all cycle awareness masks and their actual native
first events and strict-past input returns. -/
theorem cycle_live_word (ε : ℝ) (he : 0 < ε) (he1 : ε < 1)
    (he2 : 2*ε < clearance) (herr : A.comparisonError ε < min 1 clearance)
    (w : Word) :
    ∃ S : Set Ω,MeasurableSet S ∧ 1-A.C.price 1 ≤ B.μ.real S ∧
      ∀ ω ∈ S,
        (∀ i,A.cycleAlpha ≤ mindActivity
          (((A.cycleTrial B hB clock ε he he1 w).supportHistory ω).state
            (CalendarRead.horizon A.C)) i ↔ cycle w.list i=true) ∧
        A.CycleTeaching B hB clock ε he he1 w ω := by
  obtain ⟨S,hSm,hSp,hS⟩ := A.cycle_neutral_event B hB clock w
  obtain ⟨V,hVm,hVp,hV⟩ := Live.at_parameter (N := 4) A.C.P (A.cycleAlpha)
    (A.cycle_alpha_bounds).1 ε he he1 B hB (CalendarRead.horizon A.C)
    (A.wordWorld B (by norm_num) Cycle.rate_cap clock 0 w)
    (A.wordInput B (by norm_num) Cycle.rate_cap clock 0 w)
    (U := max A.C.D.U (4*A.C.P.activity.σ)) (R := 4) (d := clearance)
    (A.word_world_input B (by norm_num) Cycle.rate_cap clock 0 w)
    (A.C.D.U_pos.le.trans (le_max_left _ _)) (by norm_num : (0:ℝ) ≤ 4) he2 herr
    (A.word_input_bounds B (by norm_num) Cycle.rate_cap clock 0 w)
    (fun _ : Port ↦ ⟨CalendarRead.horizon A.C,(CalendarRead.horizon A.C).coe_nonneg,le_rfl⟩)
    id (fun i ↦ cycle w.list i) (fun _ ↦ A.cycleAlpha)
    (A652Semantic.teachingTime A.C.P.activity.ν)
    A.teaching_before_end.1 A.teaching_before_end.2 S hSm hSp hS
  exact ⟨V,hVm,hVp,hV⟩

/-- Every complete word mask is charged once on the supplied joint
ground. No independence of different words or reads is assumed. -/
theorem cycle_live_battery (ε : ℝ) (he : 0 < ε) (he1 : ε < 1)
    (he2 : 2*ε < clearance) (herr : A.comparisonError ε < min 1 clearance) :
    ∃ S : Set Ω,MeasurableSet S ∧ 1-85*A.C.price 1 ≤ B.μ.real S ∧
      ∀ ω ∈ S,∀ w : Word,
        (∀ i,A.cycleAlpha ≤ mindActivity
          (((A.cycleTrial B hB clock ε he he1 w).supportHistory ω).state
            (CalendarRead.horizon A.C)) i ↔ cycle w.list i=true) ∧
        A.CycleTeaching B hB clock ε he he1 w ω := by
  let := B.probability
  choose S hm hp hS using A.cycle_live_word B hB clock ε he he1 he2 herr
  have hb := A617Judgment.finite_intersection_probability B.μ S hm
    (fun _ ↦ A.C.price 1) hp
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,word_cardinality] at hb
  exact ⟨⋂ w,S w,hb.1,hb.2,fun ω hω w ↦ hS w ω (mem_iInter.mp hω w)⟩

end Bank

/-- A finite native acquired family supplies the cycle interface.
It starts all links at zero and selects finite parameters
before every ground, word and noise outcome. -/
theorem acquired_cycle_family {failure : ℝ} (hf : 0 < failure) :
    ∃ A : Bank Cycle.generator Cycle.occupancy 1 (failure/85),
      ∃ (ε : ℝ) (he : 0 < ε) (he1 : ε < 1),2*ε < clearance ∧
        A.comparisonError ε < min 1 clearance ∧
        ∀ (Ω : Type*) [MeasurableSpace Ω] (B : EquationGround Ω (Coord 4))
          (hB : CompletedEquationGround B)
          (clock : ClockRealization B 1
            (Cycle.generator.markLaw 1 (by norm_num) Cycle.rate_cap)),
          ∃ S : Set Ω,MeasurableSet S ∧ 1-failure ≤ B.μ.real S ∧
            (∀ ω ∈ S,∀ w : Word,
              (∀ i,(A.cycleAlpha ≤ mindActivity
                (((A.cycleTrial B hB clock ε he he1 w).supportHistory ω).state
                  (CalendarRead.horizon A.C)) i ↔ cycle w.list i=true)) ∧
              A.CycleTeaching B hB clock ε he he1 w ω) ∧
            (failure < 1/2 → ∀ (w : Word) (i : Port),
              ((1/2:ℝ) < B.μ.real {ω | A.cycleAlpha ≤ mindActivity
                (((A.cycleTrial B hB clock ε he he1 w).supportHistory ω).state
                  (CalendarRead.horizon A.C)) i} ↔ cycle w.list i=true)) := by
  obtain ⟨A⟩ := bank_exists Cycle.generator Cycle.irreducible Cycle.occupancy Cycle.stationary
    Cycle.occupancy_sum Cycle.occupancy_pos 1 (by norm_num) Cycle.rate_cap
    (by positivity : 0 < failure/85)
  obtain ⟨ε,he,he1,he2,herr⟩ := Live.finite_parameter (N := 4) A.C.P
    (CalendarRead.horizon A.C) (U := max A.C.D.U (4*A.C.P.activity.σ)) (R := 4)
    (d := clearance) (A.C.D.U_pos.le.trans (le_max_left _ _))
    (by norm_num : (0:ℝ) ≤ 4) (by norm_num [clearance])
  refine ⟨A,ε,he,he1,he2,herr,?_⟩
  intro Ω _ B hB clock
  let := B.probability
  obtain ⟨S,hSm,hSp,hS⟩ := A.cycle_live_battery B hB clock ε he he1 he2 herr
  have hmass : 1-failure ≤ B.μ.real S := by linarith [A.price]
  refine ⟨S,hSm,hmass,hS,?_⟩
  intro hhalf w i
  exact Grouped.majority_on_event B.μ S hSm (by linarith) _ _
    (fun ω hω ↦ (hS ω hω w).1 i)

end
end MindFormal.A695LogicPaper.Natural
