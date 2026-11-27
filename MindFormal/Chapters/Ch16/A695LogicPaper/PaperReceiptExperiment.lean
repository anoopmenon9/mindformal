import MindFormal.Chapters.Ch16.A695LogicPaper.PaperReceiptWorld
import MindFormal.Chapters.Ch16.A695LogicPaper.DrawGeneralIteration
import MindFormal.Chapters.Ch16.A695LogicPaper.PaperDiagnosticExecution

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PaperGames
noncomputable section
open Set MeasureTheory A595Paper PrivatePaper RandomInput BooleanArithmetic GenericPaper
open Logic.L82.Paper
open scoped NNReal
attribute [local instance] Classical.propDecidable Classical.decEq

open ProbabilityTheory

structure Receipt (Γ Ω Y : Type*) [MeasurableSpace Ω] [MeasurableSpace Y]
    (filtration : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)) where
  deadline : ℝ≥0
  paymentTime : ℝ≥0
  payment_after_commitment : deadline ≤ paymentTime
  scale : ℝ
  scale_nonnegative : 0 ≤ scale
  record : Ω → Y
  adapted : @Measurable Ω Y (filtration paymentTime) _ record
  reward : Y → Tape Γ → ℝ
  cost : Y → Tape Γ → ℝ
  rewardCap : ℝ
  costCap : ℝ
  rewardCap_nonnegative : 0 ≤ rewardCap
  costCap_nonnegative : 0 ≤ costCap
  reward_bounds : ∀ y s,0 ≤ reward y s ∧ reward y s ≤ rewardCap
  cost_bounds : ∀ y s,0 ≤ cost y s ∧ cost y s ≤ costCap

variable {Γ Ω Y : Type*} [Fintype Γ] [MeasurableSpace Ω]
  [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y]
  (P : EnvelopeParameters (viewCount Γ)) (σs : ℝ) (hs : P.parameters.σ  ≤  σs)
  (ground : EquationGround Ω (PageFamily.Coord (viewCount Γ+4)))
  (complete : CompletedEquationGround ground) (v : Fin (viewCount Γ+4) → PageFamily.Values)
  (initial : Tape Γ) (draw : View Γ) (bit : Bool → Γ)
  (start : Command Γ) (table : View Γ → Command Γ) (Q : Receipt Γ Ω Y ground.filtration)

/-- The same admitted neural member runs before and after commitment.
Only the causal external game instrument changes at the declared deadline. -/
def receiptExperiment :
    StateExperiment Ω (viewCount Γ+4) 2 Unit Unit (PageFamily.Coord (viewCount Γ+4)) :=
  {drawExperiment P σs hs ground complete Q.deadline v initial draw bit start table with
    world:=receiptWorld P σs ground initial (drawDecode bit start table) draw
      Q.deadline Q.paymentTime Q.scale Q.scale_nonnegative Q.record Q.adapted
      Q.reward Q.cost Q.rewardCap Q.costCap
      Q.rewardCap_nonnegative Q.costCap_nonnegative Q.reward_bounds Q.cost_bounds}

local notation "E" => receiptExperiment P σs hs ground complete v initial draw bit start table Q

/-- Every coefficient and every strict-past display clause is derived on
the actual payment run. This certificate supplies no successful command,
exit, arithmetic word or scored winner. -/
theorem receiptCoefficients : ProgramCoefficients P σs (E) initial draw bit start table where
  data:=fun _ ↦ rfl
  reads:=fun _ ↦ rfl
  pause:=fun _ ↦ rfl
  read:=by
    intro ω hg t ht h
    change (if _ then _ else _)=_
    rw [ite_eq_left hg]
    change receiptInput initial (drawDecode bit start table) draw Q.deadline Q.paymentTime
      Q.scale (Q.reward (Q.record ω)) (Q.cost (Q.record ω)) t h=_
    have htime : t ≤ Q.paymentTime:=ht.2.trans (by exact_mod_cast Q.payment_after_commitment)
    rw [receiptInput,ite_eq_left htime]
    rfl
  drawCaps:=by
    intro ω _ s hi d
    unfold StateExperiment.ownLoading
    change (∑ j,(drawMatrix (viewCount Γ) P.parameters.σ σs
      (((E).supportHistory ω).input s) (pricedRows (viewCount Γ) d) j)^2) ≤ _
    rw [hi,mode_row _ _ _ true _ (by simp [show (1 : Fin (viewCount Γ+4))≠2 by
      intro h;have hh:=congrArg Fin.val h
      norm_num [Nat.mod_eq_of_lt (by omega : 1<viewCount Γ+4),
        Nat.mod_eq_of_lt (by omega : 2<viewCount Γ+4)] at hh])]
  ordinaryCaps:=by
    intro ω _ s c hi d
    unfold StateExperiment.ownLoading
    change (∑ j,(drawMatrix (viewCount Γ) P.parameters.σ σs
      (((E).supportHistory ω).input s) (pricedRows (viewCount Γ) d) j)^2) ≤ _
    rw [hi,mode_row _ _ _ false _ (by simp)]
  private₂:=by
    intro ω _ s hi d
    unfold StateExperiment.ownLoading
    change drawMatrix (viewCount Γ) P.parameters.σ σs
      (((E).supportHistory ω).input s) (.inr (.inl 2)) d=_
    rw [hi]
    have hn : (1 : Fin (viewCount Γ+4))≠2:=by
      intro h;have hh:=congrArg Fin.val h
      norm_num [Nat.mod_eq_of_lt (by omega : 1<viewCount Γ+4),
        Nat.mod_eq_of_lt (by omega : 2<viewCount Γ+4)] at hh
    have hcard : ({1,2} : Finset (Fin (viewCount Γ+4))).card=2:=by simp [hn]
    simp [drawMatrix,drawScale,weight_draw (viewCount Γ) {1,2} hcard,activitySource]
  private₁:=by
    intro ω _ s hi d
    unfold StateExperiment.ownLoading
    change drawMatrix (viewCount Γ) P.parameters.σ σs
      (((E).supportHistory ω).input s) (.inr (.inl 1)) d=_
    rw [hi]
    have hn : (1 : Fin (viewCount Γ+4))≠2:=by
      intro h;have hh:=congrArg Fin.val h
      norm_num [Nat.mod_eq_of_lt (by omega : 1<viewCount Γ+4),
        Nat.mod_eq_of_lt (by omega : 2<viewCount Γ+4)] at hh
    have hcard : ({1,2} : Finset (Fin (viewCount Γ+4))).card=2:=by simp [hn]
    simp [drawMatrix,drawScale,weight_draw (viewCount Γ) {1,2} hcard,activitySource]

/-- The actual native zero event and complete entering envelope are
constructed on the payment run, with the same unreset paper throughout. -/
theorem receipt_initial_ready (ω : Ω) :
    generalProgramReady P σs (E) initial draw bit start table 0 ω := by
  let G:=(E).supportHistory ω
  have he : G.state 0=(preparedStart (viewCount Γ) v).val:=physicalGlobal_state_zero G
  have hb:=prepared_all_fields (viewCount Γ) v
  have hentry : Entry (viewCount Γ) P G 0 := by
    refine ⟨?_,?_,?_,?_⟩
    · intro i;simpa only [PhysicalGlobalData.x,he] using (hb.1 i).1
    · intro i;simpa only [PhysicalGlobalData.x,he] using (hb.1 i).2
    · intro i;simpa only [PhysicalGlobalData.r,he] using (hb.2.1 i ()).2
    · intro i j
      change |G.state 0 (.inl (i,j))| ≤ P.K
      rw [he]
      simpa only [preparedStart,abs_zero] using P.K_pos.le
  have hev:=initial_native_act (viewCount Γ) P v G rfl rfl Q.deadline false
  have hp:=historyState_prefix (G.native Q.deadline false) 1 (fun _ ↦ 0) (fun _ ↦ 0)
    (fun j ↦ by
      have hj : j.val=0:=by omega
      change ((G.native Q.deadline false).search j.val).event=some (0,0)
      rw [hj]
      exact hev)
    initial (drawDecode bit start table)
  have hp' : receivedPaper (E) initial (drawDecode bit start table) ω 0=
      initial.apply start := by
    change historyState initial (drawDecode bit start table)
      (nativePrefixHistory (G.native Q.deadline false) 1)=_
    simpa only [labelsState,List.ofFn_succ,List.ofFn_zero,List.foldl_cons,
      List.foldl_nil,receive,drawDecode_zero] using hp
  unfold generalProgramReady
  simp only [Nat.cast_zero,idealLabel,idealTape]
  exact ⟨hentry,hev,hp'⟩

end
end MindFormal.A695LogicPaper.PaperGames
