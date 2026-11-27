import MindFormal.Example.A695LogicPaper.StarLive

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Natural
noncomputable section
open Set MeasureTheory A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped NNReal BigOperators

namespace Bank
variable {allow : ℝ} (A : Bank Star.generator Star.occupancy 1 allow)

theorem bar_interval_nonempty (r : Fin 3) :
    0 < A.starAlpha r-clearance/4 ∧
      A.starAlpha r-clearance/4 < A.starAlpha r+clearance/4 := by
  have ha := (A.star_alpha_bounds r).2.2
  have hc : 0 < clearance := by norm_num [clearance]
  constructor <;> linarith

theorem bar_live_parameter : ∃ ε : ℝ,0 < ε ∧ ε < 1 ∧ 2*ε < clearance/2 ∧
    A.comparisonError ε < min 1 (clearance/2) := by
  exact Live.finite_parameter (N := 4) A.C.P
    (CalendarRead.horizon A.C) (U := max A.C.D.U (4*A.C.P.activity.σ)) (R := 4)
    (d := clearance/2) (A.C.D.U_pos.le.trans (le_max_left _ _))
    (by norm_num : (0:ℝ) ≤ 4) (by norm_num [clearance])

variable {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord 4)) (hB : CompletedEquationGround B)
    (clock : ClockRealization B 1 (Star.generator.markLaw 1 (by norm_num) Star.rate_cap))

def barTrial (α : ℝ) (hα : 0 < α) (ε : ℝ) (he : 0 < ε) (he1 : ε < 1)
    (r : Fin 3) (w : Word) :=
  Live.liveExperiment A.C.P ε α he he1 hα B hB
    (CalendarRead.horizon A.C) (A.wordWorld B (by norm_num) Star.rate_cap clock r w)

def BarTeaching (α : ℝ) (hα : 0 < α) (ε : ℝ) (he : 0 < ε) (he1 : ε < 1)
    (r : Fin 3) (w : Word) (ω : Ω) : Prop :=
  let R := (A.barTrial B hB clock α hα ε he he1 r w).supportHistory ω
  ∃ tf ifocus ta iact,
    tf ∈ Icc (0:ℝ) (A652Semantic.teachingTime A.C.P.activity.ν) ∧
    ((R.native (CalendarRead.horizon A.C) true).search 0).event=some (tf,ifocus) ∧
    ta ∈ Icc (0:ℝ) (A652Semantic.teachingTime A.C.P.activity.ν) ∧
    ((R.native (CalendarRead.horizon A.C) false).search 0).event=some (ta,iact) ∧
    ta+1/48 < CalendarRead.horizon A.C ∧
    Live.actReturn ε (ta+1/48,actionPast (ta+1/48)
      (((R.toFinite (ta+1/48).toNNReal).coupledHistory false).val)) iact=ε ∧
    R.input (ta+1/48) iact=A.wordInput B (by norm_num) Star.rate_cap clock r w ω (ta+1/48) iact+ε

/-- The same positive perturbation pays all bar changes in a nonempty
interval, including the changed focus history and its actual returns. -/
theorem bar_live_word (ε : ℝ) (he : 0 < ε) (he1 : ε < 1)
    (he2 : 2*ε < clearance/2) (herr : A.comparisonError ε < min 1 (clearance/2))
    (r : Fin 3) (α : ℝ) (hα : 0 < α) (hnear : |α-A.starAlpha r| < clearance/4)
    (w : Word) :
    ∃ S : Set Ω,MeasurableSet S ∧ 1-A.C.price 1 ≤ B.μ.real S ∧
      ∀ ω ∈ S,
        (∀ i,α ≤ mindActivity
          (((A.barTrial B hB clock α hα ε he he1 r w).supportHistory ω).state
            (CalendarRead.horizon A.C)) i ↔ wordRelation r w.list i=true) ∧
        A.BarTeaching B hB clock α hα ε he he1 r w ω := by
  obtain ⟨S,hSm,hSp,hS⟩ := A.star_neutral_event B hB clock r w
  have hc : 0 < clearance := by norm_num [clearance]
  obtain ⟨hlo,hhi⟩ := abs_lt.mp hnear
  have hcert : ∀ ω ∈ S,
      (∀ t ∈ Icc (0:ℝ) (CalendarRead.horizon A.C),
        ‖NativeCore.coreState
          (((A.starNeutral B hB clock r w).supportHistory ω).state t)‖ ≤ 4) ∧
      (∀ t ∈ Icc (0:ℝ) (CalendarRead.horizon A.C),
        ((A.starNeutral B hB clock r w).supportHistory ω).pulse t=0) ∧
      (∀ i,if wordRelation r w.list i then α+clearance/2 ≤ mindActivity
        (((A.starNeutral B hB clock r w).supportHistory ω).state (CalendarRead.horizon A.C)) i
      else mindActivity
        (((A.starNeutral B hB clock r w).supportHistory ω).state (CalendarRead.horizon A.C)) i+
          clearance/2 ≤ α) ∧
      ∃ i,α+2*(clearance/2) ≤ mindActivity
        (((A.starNeutral B hB clock r w).supportHistory ω).state
          (A652Semantic.teachingTime A.C.P.activity.ν)) i := by
    intro ω hω
    obtain ⟨hb,hq,hr,i,hi⟩ := hS ω hω
    refine ⟨hb,hq,?_,i,by linarith⟩
    intro j
    have hh := hr j
    cases hbit : wordRelation r w.list j <;>
      simp only [hbit,Bool.false_eq_true,↓reduceIte] at hh ⊢ <;> linarith
  obtain ⟨V,hVm,hVp,hV⟩ := Live.at_parameter (N := 4) A.C.P α hα
    ε he he1 B hB (CalendarRead.horizon A.C)
    (A.wordWorld B (by norm_num) Star.rate_cap clock r w)
    (A.wordInput B (by norm_num) Star.rate_cap clock r w)
    (U := max A.C.D.U (4*A.C.P.activity.σ)) (R := 4) (d := clearance/2)
    (A.word_world_input B (by norm_num) Star.rate_cap clock r w)
    (A.C.D.U_pos.le.trans (le_max_left _ _)) (by norm_num : (0:ℝ) ≤ 4) he2 herr
    (A.word_input_bounds B (by norm_num) Star.rate_cap clock r w)
    (fun _ : Port ↦ ⟨CalendarRead.horizon A.C,(CalendarRead.horizon A.C).coe_nonneg,le_rfl⟩)
    id (fun i ↦ wordRelation r w.list i) (fun _ ↦ α)
    (A652Semantic.teachingTime A.C.P.activity.ν)
    A.teaching_before_end.1 A.teaching_before_end.2 S hSm hSp
      (by simpa only [starNeutral,id_eq] using hcert)
  exact ⟨V,hVm,hVp,hV⟩

end Bank

/-- Acquisition and the finite probability bill are uniform throughout
an open interval of awareness bars. The table does not determine its
support margin; all focus effects are included in the live transfer. -/
theorem acquired_bar_family {failure : ℝ} (hf : 0 < failure) :
    ∃ A : Bank Star.generator Star.occupancy 1 (failure/85),
      (∀ r,0 < A.starAlpha r-clearance/4 ∧
        A.starAlpha r-clearance/4 < A.starAlpha r+clearance/4) ∧
      ∃ (ε : ℝ) (he : 0 < ε) (he1 : ε < 1),
        ∀ (r : Fin 3) (α : ℝ) (hα : 0 < α),|α-A.starAlpha r| < clearance/4 →
          ∀ (Ω : Type*) [MeasurableSpace Ω] (B : EquationGround Ω (Coord 4))
            (hB : CompletedEquationGround B)
            (clock : ClockRealization B 1
              (Star.generator.markLaw 1 (by norm_num) Star.rate_cap)),
            ∃ S : Set Ω,MeasurableSet S ∧ 1-failure ≤ B.μ.real S ∧
              (∀ ω ∈ S,∀ w : Word,
                (∀ i,α ≤ mindActivity
                  (((A.barTrial B hB clock α hα ε he he1 r w).supportHistory ω).state
                    (CalendarRead.horizon A.C)) i ↔ wordRelation r w.list i=true) ∧
                A.BarTeaching B hB clock α hα ε he he1 r w ω) ∧
              (failure < 1/2 → ∀ (w : Word) (i : Port),
                ((1/2:ℝ) < B.μ.real {ω | α ≤ mindActivity
                  (((A.barTrial B hB clock α hα ε he he1 r w).supportHistory ω).state
                    (CalendarRead.horizon A.C)) i} ↔ wordRelation r w.list i=true)) := by
  obtain ⟨A⟩ := bank_exists Star.generator Star.irreducible Star.occupancy Star.stationary
    Star.occupancy_sum Star.occupancy_pos 1 (by norm_num) Star.rate_cap
    (by positivity : 0 < failure/85)
  obtain ⟨ε,he,he1,he2,herr⟩ := A.bar_live_parameter
  refine ⟨A,A.bar_interval_nonempty,ε,he,he1,?_⟩
  intro r α hα hnear Ω _ B hB clock
  let := B.probability
  choose S hm hp hS using A.bar_live_word B hB clock ε he he1 he2 herr r α hα hnear
  have hb := A617Judgment.finite_intersection_probability B.μ S hm
    (fun _ ↦ A.C.price 1) hp
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,word_cardinality] at hb
  have hmass : 1-failure ≤ B.μ.real (⋂ w,S w) := by linarith [A.price,hb.2]
  have hall : ∀ ω ∈ ⋂ w,S w,∀ w,
      (∀ i,α ≤ mindActivity
        (((A.barTrial B hB clock α hα ε he he1 r w).supportHistory ω).state
          (CalendarRead.horizon A.C)) i ↔ wordRelation r w.list i=true) ∧
      A.BarTeaching B hB clock α hα ε he he1 r w ω :=
    fun ω hω w ↦ hS w ω (mem_iInter.mp hω w)
  refine ⟨⋂ w,S w,hb.1,hmass,hall,?_⟩
  intro hhalf w i
  exact Grouped.majority_on_event B.μ _ hb.1 (by linarith) _ _
    (fun ω hω ↦ (hall ω hω w).1 i)

end
end MindFormal.A695LogicPaper.Natural
