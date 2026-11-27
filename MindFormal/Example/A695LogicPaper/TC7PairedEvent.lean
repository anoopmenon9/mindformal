import MindFormal.Example.A695LogicPaper.TC7PlanRecord
import MindFormal.Example.A695LogicPaper.TC7ReadLeads
import MindFormal.Example.A695LogicPaper.TC7Examination
import MindFormal.Run.A695LogicPaper.TC7OwnEvent

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MeasureTheory MindFormal.OmissionTests
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {ε noise : ℝ}
    (hε : ε∈Ioc (0 : ℝ) (1/10000000000)) (P : FiniteReadPlan ε) (hn : 0<noise)
    (ground : EquationGround Ω Unit) (complete : CompletedEquationGround ground)

local notation "E" => planExperiment hε P noise hn ground complete

/-- The same measurable event pays both complete own-driver excursions
and the continued examination. It yields opposite first records and
strict retained cue comparisons, without independence between the arms. -/
theorem plan_paired_event (hσb : 1000*noise ≤ P.b)
    (herror : examinationError P.hν P.hlam ε hε.1 noise ≤ min readStep (1/1000)) :
    ∃ good : Set Ω,MeasurableSet good ∧ (997/1000 : ℝ) ≤ ground.μ.real good ∧
      ∀ ω∈good,
        (((E) false).supportRecord (planHorizon P) false 0 ω).2=Sum.inl 1 ∧
        (((E) true).supportRecord (planHorizon P) false 0 ω).2=Sum.inl 0 ∧
        (∀ t∈Icc (11/10+P.τ) (planHorizon P : ℝ),
          (((E) false).supportHistory ω).W t 1 2<(((E) true).supportHistory ω).W t 1 2 ∧
          (((E) false).supportHistory ω).W t 0 2-
              (((E) false).supportHistory ω).W t 1 2<
            (((E) true).supportHistory ω).W t 0 2-
              (((E) true).supportHistory ω).W t 1 2) ∧
        (∀ t∈Icc (0 : ℝ) 1,
          ‖(((E) true).supportHistory ω).state t-smallState t‖ ≤
            examinationError P.hν P.hlam ε hε.1 noise ∧
          (((E) true).supportHistory ω).pulse t=heldMode (some 0) ∧
          (((E) true).supportHistory ω).input t=0) := by
  have : IsProbabilityMeasure ground.μ := ground.probability
  have hH : (planHorizon P : ℝ)∈Ioc (0 : ℝ) 2 := by
    change (11/10 : ℝ)+P.τ+P.L∈Ioc (0 : ℝ) 2
    exact ⟨by linarith [P.τ_bounds.1,P.L_bounds.1],
      by linarith [P.τ_bounds.2,P.L_bounds.2]⟩
  have hrow (continued : Bool) : ∀ c z,z∈instanceArgumentDomain →
      ∑ k,(((E) continued).mind.amplitude z c k)^2 ≤ noise^2 :=
    fun c z _ ↦ small_loading_row P.hν P.hlam ε hε.1 noise c z
  obtain ⟨gs,hsm,hsp,hss,hsn⟩ := native_own_driver_event ((E) false) hn hσb (hrow false)
    (planHorizon P) hH
  obtain ⟨gc,hcm,hcp,hcs,hcn⟩ := native_own_driver_event ((E) true) hn hσb (hrow true)
    (planHorizon P) hH
  obtain ⟨ge,hem,hep,_,hen⟩ := native_examination_event P.hν P.hlam ε hε.1 noise hn
    ground complete (planHorizon P) (planInput P true) (protocol_measurable _ _ _ _ _ _)
    (plan_input_bound_nonneg hε) (plan_input_bound hε P true)
    (plan_input_nonnegative hε P true)
    (fun t ht ↦ protocol_examination _ _ _ _ _ ht)
    (herror.trans (min_le_right _ _))
  let good := gs∩gc∩ge
  have hm : MeasurableSet good := (hsm.inter hcm).inter hem
  have hmass : (997/1000 : ℝ) ≤ ground.μ.real good := by
    change (999/1000 : ℝ) ≤ ground.μ.real gs at hsp
    change (999/1000 : ℝ) ≤ ground.μ.real gc at hcp
    have hsbad : ground.μ.real gsᶜ ≤ (1/1000 : ℝ) := by
      linarith [probReal_add_probReal_compl (μ:=ground.μ) hsm]
    have hcbad : ground.μ.real gcᶜ ≤ (1/1000 : ℝ) := by
      linarith [probReal_add_probReal_compl (μ:=ground.μ) hcm]
    have hebad : ground.μ.real geᶜ ≤ (1/1000 : ℝ) := by
      linarith [probReal_add_probReal_compl (μ:=ground.μ) hem]
    have hc : goodᶜ=gsᶜ∪gcᶜ∪geᶜ := by
      ext ω
      simp only [good,mem_compl_iff,mem_inter_iff,mem_union]
      tauto
    have hcomp := probReal_add_probReal_compl (μ:=ground.μ) hm
    rw [hc] at hcomp
    linarith [measureReal_union_le (μ:=ground.μ) (gsᶜ∪gcᶜ) geᶜ,
      measureReal_union_le (μ:=ground.μ) gsᶜ gcᶜ]
  refine ⟨good,hm,hmass,?_⟩
  intro ω hω
  have hsω := hω.1.1
  have hcω := hω.1.2
  have heω := hω.2
  have hstop : ∀ s∈Icc (0 : ℝ) (examinationCut false),
      ‖(((E) false).supportHistory ω).state s-smallState s‖ ≤ min readStep (1/1000) := by
    intro s hs
    have hs0 : s=0 := by
      simp only [examinationCut,Bool.false_eq_true,ite_false] at hs
      linarith [hs.1,hs.2]
    subst s
    have hstart : (((E) false).supportHistory ω).state 0=smallState 0 :=
      small_experiment_start P.hν P.hlam ε hε.1 noise hn ground complete
        (planHorizon P) (planInput P false) (protocol_measurable _ _ _ _ _ _)
        (plan_input_bound_nonneg hε) (plan_input_bound hε P false)
        (plan_input_nonnegative hε P false) ω
    rw [hstart,sub_self,norm_zero]
    exact le_min read_step_bounds.1.1.le (by norm_num)
  have hcont : ∀ s∈Icc (0 : ℝ) (examinationCut true),
      ‖(((E) true).supportHistory ω).state s-smallState s‖ ≤ min readStep (1/1000) :=
    fun s hs ↦ ((hen ω heω s hs).1).trans herror
  have hsr := plan_native_record hε P hn ground complete false ω (hss hsω) hstop
    (hsn ω hsω)
  have hcr := plan_native_record hε P hn ground complete true ω (hcs hcω) hcont
    (hcn ω hcω)
  refine ⟨hsr.1,hcr.1,?_,hen ω heω⟩
  intro t ht
  exact retained_read_leads _ _ (hsr.2 t ht) (hcr.2 t ht)

end
end MindFormal.A695LogicPaper.TC7
