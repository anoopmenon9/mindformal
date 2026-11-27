import MindFormal.Chapters.Ch16.A695LogicPaper.DrawInitial
import MindFormal.Chapters.Ch16.A695LogicPaper.DrawPaper
import MindFormal.Run.A695LogicPaper.DrawHistory

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory ProbabilityTheory A595Paper Logic.L82.Paper
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Γ Ω : Type*} [Fintype Γ] [mΩ : MeasurableSpace Ω]
  (P : EnvelopeParameters (viewCount Γ)) (σs : ℝ) (hs : P.parameters.σ ≤ σs)
  (ground : EquationGround Ω (PageFamily.Coord (viewCount Γ+4)))
  (complete : CompletedEquationGround ground) (H : ℝ≥0)
  (v : Fin (viewCount Γ+4) → PageFamily.Values)
  (initial : Tape Γ) (draw : View Γ) (bit : Bool → Γ)
  (start : Command Γ) (table : View Γ → Command Γ)

local notation "E" => drawExperiment P σs hs ground complete H v initial draw bit start table

theorem draw_prepared_first_act (ω : Ω) :
    ((((E).supportHistory ω).native H false).search 0).event=some (0,0) :=
  initial_native_act (viewCount Γ) P v ((E).supportHistory ω) rfl rfl H false

theorem draw_prepared_first_paper (ω : Ω) :
    historyState initial (drawDecode bit start table)
      (nativePrefixHistory (((E).supportHistory ω).native H false) 1)=
      initial.apply start := by
  rw [historyState_prefix (((E).supportHistory ω).native H false) 1
    (fun _ ↦ 0) (fun _ ↦ 0) (fun j ↦ by
      have hj : j.val=0 := by omega
      change _=some (0,0)
      rw [hj]
      exact
        draw_prepared_first_act P σs hs ground complete H v initial draw bit start table ω)
    initial (drawDecode bit start table)]
  simp only [labelsState,List.ofFn_succ,List.ofFn_zero,List.foldl_cons,List.foldl_nil,
    receive,drawDecode_zero]

/-- From a literal prepared Draw display, the first Draw is produced by the
mind and received on its own tape. Neither its winner nor its exit is supplied. -/
theorem prepared_native_draw (hH : (1 : ℝ≥0) ≤ H)
    (hprepare : (initial.apply start).view=draw) :
    HasLaw (comparison (viewCount Γ) P σs (E) (fun _ ↦ 0))
      (gaussianReal 0 (bitScale P.parameters.ν σs^2).toNNReal) ground.μ ∧
    Indep (MeasurableSpace.comap
      (comparison (viewCount Γ) P σs (E) (fun _ ↦ 0)) inferInstance)
      (ground.filtration 0) ground.μ ∧
    ground.μ.real {ω | 0<comparison (viewCount Γ) P σs (E) (fun _ ↦ 0) ω}=1/2 ∧
    ground.μ.real {ω |
      actualBit ((E).supportHistory ω) 1≠
        decide (0<comparison (viewCount Γ) P σs (E) (fun _ ↦ 0) ω) ∨
      ¬ drawExit (viewCount Γ) P (E) (fun _ ↦ 0) (fun _ ↦ 0) ω} ≤
        couplingPrice (viewCount Γ) P σs ∧
    (∀ ω : Ω,drawExit (viewCount Γ) P (E) (fun _ ↦ 0) (fun _ ↦ 0) ω →
      historyState initial (drawDecode bit start table)
        (nativePrefixHistory (((E).supportHistory ω).native H false) 2)=
        (initial.apply start).apply
          (.write 1 (bit (actualBit ((E).supportHistory ω) 1)))) := by
  let := ground.probability
  have hτ : IsStoppingTime ground.filtration
      (fun _ : Ω ↦ ((0 : ℝ≥0) : WithTop ℝ≥0)) :=
    isStoppingTime_const ground.filtration 0
  have hp := paper_draw_bound P σs hs ground complete H v initial draw bit start table
    hτ (Filter.Eventually.of_forall fun _ ↦ by simpa using hH)
    (fun _ ↦ 0) (fun _ ↦ 0) (A := univ) MeasurableSet.univ
    (Filter.Eventually.of_forall fun ω _ ↦
      draw_initial_entry P σs hs ground complete H v initial draw bit start table ω)
    (Filter.Eventually.of_forall fun ω _ ↦
      draw_prepared_first_act P σs hs ground complete H v initial draw bit start table ω)
    (Filter.Eventually.of_forall fun ω _ ↦ by
      rw [draw_prepared_first_paper P σs hs ground complete H v initial draw bit start table]
      exact hprepare)
  refine ⟨hp.1,?_,?_,?_,?_⟩
  · simpa only [hτ,IsStoppingTime.measurableSpace_const] using hp.2.1
  · simpa only [univ_inter,probReal_univ,mul_one] using hp.2.2.1
  · simpa only [NNReal.coe_zero,zero_add,univ_inter,probReal_univ,mul_one]
      using hp.2.2.2.1
  · intro ω he
    have hw := native_paper_step (((E).supportHistory ω).native H false)
      initial (drawDecode bit start table) 0 1
      (drawPort (actualBit ((E).supportHistory ω) 1))
      (by simpa only [drawExperiment,NNReal.coe_zero,zero_add] using he.2.1)
    rw [draw_prepared_first_paper P σs hs ground complete H v initial draw bit start table]
      at hw
    rw [hw]
    change (initial.apply start).apply
      (drawDecode bit start table (drawPort (actualBit ((E).supportHistory ω) 1)))=_
    exact congrArg (Tape.apply (initial.apply start))
      (drawDecode_bit bit start table (actualBit ((E).supportHistory ω) 1))

end
end MindFormal.A695LogicPaper.PrivatePaper
