import MindFormal.Example.A695LogicPaper.StarNeutral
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
def comparisonError {Q : Generator (Fin 4)} {d : Fin 4 → ℝ} {q : ℝ≥0} {allow : ℝ}
    (A : Bank Q d q allow) (ε : ℝ) : ℝ :=
  2*(Live.transferF (N := 4) A.C.P (max A.C.D.U (4*A.C.P.activity.σ)) (4+1)*ε*
    CalendarRead.horizon A.C)*Real.exp
      (2*Live.transferL (N := 4) A.C.P (max A.C.D.U (4*A.C.P.activity.σ)) (4+1)*
        CalendarRead.horizon A.C)

variable {allow : ℝ} (A : Bank Star.generator Star.occupancy 1 allow)

theorem star_live_parameter : ∃ ε : ℝ,0 < ε ∧ ε < 1 ∧ 2*ε < clearance ∧
    A.comparisonError ε < min 1 clearance ∧ ∀ r,2*ε < A.starAlpha r/2 := by
  obtain ⟨ε,he,he1,he2,herr⟩ := Live.finite_parameter (N := 4) A.C.P
    (CalendarRead.horizon A.C) (U := max A.C.D.U (4*A.C.P.activity.σ)) (R := 4)
    (d := clearance) (A.C.D.U_pos.le.trans (le_max_left _ _))
    (by norm_num : (0:ℝ) ≤ 4) (by norm_num [clearance])
  refine ⟨ε,he,he1,he2,herr,?_⟩
  intro r
  have hh := (A.star_alpha_bounds r).2.2
  have hc : 0 < clearance := by norm_num [clearance]
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord 4)) (hB : CompletedEquationGround B)
    (clock : ClockRealization B 1 (Star.generator.markLaw 1 (by norm_num) Star.rate_cap))

def starTrial (ε : ℝ) (he : 0 < ε) (he1 : ε < 1) (r : Fin 3) (w : Word) :=
  Live.liveExperiment A.C.P ε (A.starAlpha r) he he1 (A.star_alpha_bounds r).1 B hB
    (CalendarRead.horizon A.C) (A.wordWorld B (by norm_num) Star.rate_cap clock r w)

def StarTeaching (ε : ℝ) (he : 0 < ε) (he1 : ε < 1) (r : Fin 3) (w : Word) (ω : Ω) : Prop :=
  let R := (A.starTrial B hB clock ε he he1 r w).supportHistory ω
  ∃ tf ifocus ta iact,
    tf ∈ Icc (0:ℝ) (A652Semantic.teachingTime A.C.P.activity.ν) ∧
    ((R.native (CalendarRead.horizon A.C) true).search 0).event=some (tf,ifocus) ∧
    ta ∈ Icc (0:ℝ) (A652Semantic.teachingTime A.C.P.activity.ν) ∧
    ((R.native (CalendarRead.horizon A.C) false).search 0).event=some (ta,iact) ∧
    ta+1/48 < CalendarRead.horizon A.C ∧
    Live.actReturn ε (ta+1/48,actionPast (ta+1/48)
      (((R.toFinite (ta+1/48).toNNReal).coupledHistory false).val)) iact=ε ∧
    R.input (ta+1/48) iact=A.wordInput B (by norm_num) Star.rate_cap clock r w ω (ta+1/48) iact+ε

/-- One positive perturbation, selected before the grounds and words,
preserves all star/copy/fading awareness masks and their actual native
first events and strict-past input returns. -/
theorem star_live_word (ε : ℝ) (he : 0 < ε) (he1 : ε < 1)
    (he2 : 2*ε < clearance) (herr : A.comparisonError ε < min 1 clearance)
    (r : Fin 3) (w : Word) :
    ∃ S : Set Ω,MeasurableSet S ∧ 1-A.C.price 1 ≤ B.μ.real S ∧
      ∀ ω ∈ S,
        (∀ i,A.starAlpha r ≤ mindActivity
          (((A.starTrial B hB clock ε he he1 r w).supportHistory ω).state
            (CalendarRead.horizon A.C)) i ↔ wordRelation r w.list i=true) ∧
        A.StarTeaching B hB clock ε he he1 r w ω := by
  obtain ⟨S,hSm,hSp,hS⟩ := A.star_neutral_event B hB clock r w
  obtain ⟨V,hVm,hVp,hV⟩ := Live.at_parameter (N := 4) A.C.P (A.starAlpha r)
    (A.star_alpha_bounds r).1 ε he he1 B hB (CalendarRead.horizon A.C)
    (A.wordWorld B (by norm_num) Star.rate_cap clock r w)
    (A.wordInput B (by norm_num) Star.rate_cap clock r w)
    (U := max A.C.D.U (4*A.C.P.activity.σ)) (R := 4) (d := clearance)
    (A.word_world_input B (by norm_num) Star.rate_cap clock r w)
    (A.C.D.U_pos.le.trans (le_max_left _ _)) (by norm_num : (0:ℝ) ≤ 4) he2 herr
    (A.word_input_bounds B (by norm_num) Star.rate_cap clock r w)
    (fun _ : Port ↦ ⟨CalendarRead.horizon A.C,(CalendarRead.horizon A.C).coe_nonneg,le_rfl⟩)
    id (fun i ↦ wordRelation r w.list i) (fun _ ↦ A.starAlpha r)
    (A652Semantic.teachingTime A.C.P.activity.ν)
    A.teaching_before_end.1 A.teaching_before_end.2 S hSm hSp hS
  exact ⟨V,hVm,hVp,hV⟩

/-- Every complete word mask is charged once on the supplied joint
ground. No independence of different words or reads is assumed. -/
theorem star_live_battery (ε : ℝ) (he : 0 < ε) (he1 : ε < 1)
    (he2 : 2*ε < clearance) (herr : A.comparisonError ε < min 1 clearance) (r : Fin 3) :
    ∃ S : Set Ω,MeasurableSet S ∧ 1-85*A.C.price 1 ≤ B.μ.real S ∧
      ∀ ω ∈ S,∀ w : Word,
        (∀ i,A.starAlpha r ≤ mindActivity
          (((A.starTrial B hB clock ε he he1 r w).supportHistory ω).state
            (CalendarRead.horizon A.C)) i ↔ wordRelation r w.list i=true) ∧
        A.StarTeaching B hB clock ε he he1 r w ω := by
  let := B.probability
  choose S hm hp hS using A.star_live_word B hB clock ε he he1 he2 herr r
  have hb := A617Judgment.finite_intersection_probability B.μ S hm
    (fun _ ↦ A.C.price 1) hp
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,word_cardinality] at hb
  exact ⟨⋂ w,S w,hb.1,hb.2,fun ω hω w ↦ hS w ω (mem_iInter.mp hω w)⟩

end Bank

/-- A finite native acquired family supplies the three naturally distinct
star interfaces. It starts all links at zero and selects finite parameters
before every ground, word and noise outcome. -/
theorem acquired_star_family {failure : ℝ} (hf : 0 < failure) :
    ∃ A : Bank Star.generator Star.occupancy 1 (failure/85),
      ∃ (ε : ℝ) (he : 0 < ε) (he1 : ε < 1),2*ε < clearance ∧
        A.comparisonError ε < min 1 clearance ∧
        ∀ (Ω : Type*) [MeasurableSpace Ω] (B : EquationGround Ω (Coord 4))
          (hB : CompletedEquationGround B)
          (clock : ClockRealization B 1
            (Star.generator.markLaw 1 (by norm_num) Star.rate_cap)) (r : Fin 3),
          ∃ S : Set Ω,MeasurableSet S ∧ 1-failure ≤ B.μ.real S ∧
            (∀ ω ∈ S,∀ w : Word,
              (∀ i,(A.starAlpha r ≤ mindActivity
                (((A.starTrial B hB clock ε he he1 r w).supportHistory ω).state
                  (CalendarRead.horizon A.C)) i ↔ wordRelation r w.list i=true)) ∧
              A.StarTeaching B hB clock ε he he1 r w ω) ∧
            (failure < 1/2 → ∀ (w : Word) (i : Port),
              ((1/2:ℝ) < B.μ.real {ω | A.starAlpha r ≤ mindActivity
                (((A.starTrial B hB clock ε he he1 r w).supportHistory ω).state
                  (CalendarRead.horizon A.C)) i} ↔ wordRelation r w.list i=true)) := by
  obtain ⟨A⟩ := bank_exists Star.generator Star.irreducible Star.occupancy Star.stationary
    Star.occupancy_sum Star.occupancy_pos 1 (by norm_num) Star.rate_cap
    (by positivity : 0 < failure/85)
  obtain ⟨ε,he,he1,he2,herr,_⟩ := A.star_live_parameter
  refine ⟨A,ε,he,he1,he2,herr,?_⟩
  intro Ω _ B hB clock r
  let := B.probability
  obtain ⟨S,hSm,hSp,hS⟩ := A.star_live_battery B hB clock ε he he1 he2 herr r
  have hmass : 1-failure ≤ B.μ.real S := by linarith [A.price]
  refine ⟨S,hSm,hmass,hS,?_⟩
  intro hhalf w i
  exact Grouped.majority_on_event B.μ S hSm (by linarith) _ _
    (fun ω hω ↦ (hS ω hω w).1 i)

end
end MindFormal.A695LogicPaper.Natural
