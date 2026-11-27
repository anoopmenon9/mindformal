import MindFormal.Example.ContractPresentation.NativeStart
import MindFormal.Run.NativeHeldFocus
import MindFormal.Run.ActualWriting

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! TX1 paragraphs 4 and 6: conditioned entering contexts with equal complete
value banks and exact predictions. The same admitted noisy mind continues all
its writers; the initial native race already distinguishes the contexts. -/
namespace MindFormal.ContractPresentation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def exactStart (ε : ℝ) (reverse : Bool) : PhysicalState 12 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl (i,j) => if j=favored reverse then
        (presentation reverse false none i+ε*(if i=favored reverse then 1 else 0))/(2/5) else 0
    | .inr (.inl i) => if i=favored reverse then 2/5 else if i=opposed reverse then 1/5 else 0
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr (i,_))) => if i=0 ∨ i=1 then 1/5 else 0,
   by constructor
      · intro i; simp only [mindActivity]; split_ifs <;> norm_num
      · intro i l; simp only [mindTrace]; split_ifs <;> norm_num⟩

variable {Ω : Type*} [MeasurableSpace Ω]

def exactExperiment (ε : ℝ) (hε : 0 < ε) (reverse : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    StateExperiment Ω 12 2 Unit Unit Coord :=
  { experiment ε hε reverse false G hG with
    start := ⟨fun _ ↦ exactStart ε reverse,measurable_const⟩
    start_sq := by
      change MemLp _ 2 G.μ
      let := G.probability
      exact memLp_const _ }

theorem exact_start (ε : ℝ) (hε : 0 < ε) (reverse : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) :
    ((exactExperiment ε hε reverse G hG).supportHistory ω).state 0 =
      (exactStart ε reverse).val := by
  rw [physicalGlobal_state_zero]
  rfl

theorem exact_scores (ε : ℝ) (hε : 0 < ε) (reverse attention : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) (i : Fin 12) :
    let R := (exactExperiment ε hε reverse G hG).supportHistory ω
    R.reads.scores attention (R.realPath 0) i =
      if i=favored reverse then 2/5 else if i=opposed reverse then 1/5 else 0 := by
  let R := (exactExperiment ε hε reverse G hG).supportHistory ω
  dsimp only
  cases attention
  · change (mind ε).reads.output _ = _
    rw [output_eq]
    change mindActivity (R.state 0) i+mindValue (R.state 0) i 0 ()-mindValue (R.state 0) i 1 () = _
    rw [exact_start]
    simp [exactStart,mindActivity,mindValue]
  · change (mind ε).reads.attention _ = _
    rw [attention_eq]
    change mindActivity (R.state 0) i+ε*(mindValue (R.state 0) i 0 ()-mindValue (R.state 0) i 1 ()) = _
    rw [exact_start]
    simp [exactStart,mindActivity,mindValue]

theorem exact_first (ε : ℝ) (hε : 0 < ε) (reverse attention : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) (H : ℝ≥0) :
    (exactExperiment ε hε reverse G hG).supportRecord H attention 0 ω =
      (0,Sum.inl (favored reverse)) := by
  let E := exactExperiment ε hε reverse G hG
  let R := E.supportHistory ω
  have hguard : 0 ≤ R.reads.guards attention (R.realPath 0) (favored reverse) := by
    cases attention
    · have ho : E.mind.reads.outputs (favored reverse) = true := by
        apply (output_iff ε _).mpr
        cases reverse <;> simp [favored]
      change 0 ≤ if E.mind.reads.outputs (favored reverse) then
        R.reads.scores false (R.realPath 0) (favored reverse)-E.mind.reads.actionBar else -1
      rw [ho,ite_eq_left rfl,exact_scores]
      change 0 ≤ (if favored reverse=favored reverse then (2/5:ℝ) else _)-(3/10:ℚ)
      norm_num
    · change 0 ≤ min (mindActivity (R.state 0) (favored reverse)-_)
        (R.reads.scores true (R.realPath 0) (favored reverse)-_)
      rw [exact_start,exact_scores]
      simp only [mindActivity,exactStart,ite_true]
      change 0 ≤ min ((2/5:ℝ)-(1/20:ℚ)) ((2/5:ℝ)-(1/10:ℚ))
      norm_num
  obtain ⟨t,ht,he⟩ := native_first_certificate ((R.native H attention).search 0)
    (favored reverse) (L := 0) (U := 0)
    (by rw [(R.native H attention).initial_release]) H.coe_nonneg
    (fun s hs hlt j ↦ by rw [(R.native H attention).initial_release] at hs; linarith)
    hguard (by
      intro s hs j hj _
      have hz : s=0 := le_antisymm hs.2 hs.1
      subst s
      refine ⟨hguard,?_⟩
      rw [exact_scores,exact_scores,ite_eq_right hj,ite_eq_left rfl]
      split_ifs <;> norm_num)
  have ht0 : t=0 := le_antisymm ht.2 ht.1
  subst t
  rw [E.support_record_eq,he]
  rfl

theorem exact_pulse_zero (ε : ℝ) (hε : 0 < ε) (reverse : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) :
    ((exactExperiment ε hε reverse G hG).supportHistory ω).pulse 0 =
      fun i ↦ if i=favored reverse then 1 else 0 := by
  let E := exactExperiment ε hε reverse G hG
  let R := E.supportHistory ω
  have he := (E.support_record_event_iff 0 true 0 ω 0 (favored reverse)).mp
    (exact_first ε hε reverse true G hG ω 0)
  have hp := native_schedule_held_pulse (R.native 0 true) (favored reverse) (m := 1)
    (by
      intro k hk
      have hk0 : k=0 := by omega
      subst k
      simpa using he)
    (t := 0) le_rfl (by simpa using (R.native 0 true).positive_pause)
  change nativeFocusPulse (R.native 0 true) 0 = _
  rw [hp]
  funext i
  simp [heldMode,eq_comm]

/-- Every row predicts its actual opening drive, including the native IV pulse. -/
theorem exact_prediction (ε : ℝ) (hε : 0 < ε) (reverse : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (hu : ((exactExperiment ε hε reverse G hG).supportHistory ω).input 0 =
      presentation reverse false none) (i : Fin 12) :
    actualError ((exactExperiment ε hε reverse G hG).supportHistory ω) i 0 = 0 := by
  rw [actualError,hu,exact_start,exact_pulse_zero]
  change PageFamily.drive ε (presentation reverse false none i)
    (if i=favored reverse then 1 else 0) (fun _ _ ↦ 0)-_ = 0
  simp only [PageFamily.drive,Saturation.magnitude,Saturation.ratio,abs_zero,zero_div,
    add_zero,mul_zero,mindRelation,mindActivity,exactStart]
  rw [Finset.sum_eq_single (favored reverse)]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- The surviving binding writer is strictly positive at that same exact prediction. -/
theorem exact_binding (ε : ℝ) (hε : 0 < ε) (reverse : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (hu : ((exactExperiment ε hε reverse G hG).supportHistory ω).input 0 =
      presentation reverse false none) :
    let R := (exactExperiment ε hε reverse G hG).supportHistory ω
    0 < assembledDrift R.data (R.input 0) (R.pulse 0) (R.state 0)
      (.inl (opposed reverse,opposed reverse)) := by
  dsimp only
  rw [actual_writer_drift,exact_prediction ε hε reverse G hG ω hu]
  have hg : 0 < actualGain ((exactExperiment ε hε reverse G hG).supportHistory ω) 0 :=
    hε.trans_le (gain_bounds hε _).1
  apply mul_pos hg
  rw [actualPresence,exact_start]
  rw [show ((exactExperiment ε hε reverse G hG).supportHistory ω).data =
    (mind ε).drift from rfl]
  cases reverse <;> norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data,
    exactStart,mindTrace,mindActivity,mindRelation,writerFactor,favored,opposed]

end
end MindFormal.ContractPresentation
