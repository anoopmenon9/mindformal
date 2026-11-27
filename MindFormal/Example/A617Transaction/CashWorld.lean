import MindFormal.Example.ContractPresentation.CounterNative
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Transaction.Countercases
noncomputable section
open Set MeasureTheory ContractPresentation RetainedClock
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
local instance : MeasurableSpace (Option Bool) := ⊤
local instance : MeasurableSingletonClass (Option Bool) := ⟨fun _ ↦ trivial⟩

/-- The same positive cash offer and zero payment on refusal in both
contexts. The other primary kind has no imposed cost delivery. -/
def cashPacket (context : Bool) (mark : Option Bool) (i : Fin 12) : ℝ :=
  if i=10 then (if mark=some true then 1/4 else 0) else
  if i=11 then 0 else presentation context false none i

theorem cashPacket_bounds (c : Bool) (mark : Option Bool) (i : Fin 12) :
    cashPacket c mark i ∈ Icc (0:ℝ) 2 := by
  unfold cashPacket
  split_ifs <;> try norm_num
  exact presentation_bounds c false none i

theorem matched_cash (c c' : Bool) (mark : Option Bool) :
    cashPacket c mark 10=cashPacket c' mark 10 ∧
      cashPacket c mark 11=cashPacket c' mark 11 ∧
      cashPacket c none 10=0 ∧ cashPacket c (some false) 10=0 ∧
      cashPacket c (some true) 10=1/4 := by
  simp [cashPacket]

/-- Unlike the presentation-opening protocol, this game's first V mark
already implements its cash response. Only strictly earlier marks are read. -/
def cashMark (h : FiniteActionHistory (Fin 12)) : Option Bool :=
  if nextIndex h=0 then none else
    if (h.val (nextIndex h-1)).2=Sum.inl 0 then some true else some false

theorem cashMark_measurable : Measurable cashMark := by
  have hi := nextIndex_measurable (N := 12)
  have hl : Measurable (fun h : FiniteActionHistory (Fin 12) ↦ h.val (nextIndex h-1)) :=
    history_slot_measurable.comp (measurable_id.prodMk (hi.sub measurable_const))
  exact Measurable.ite (measurableSet_eq_fun hi measurable_const) measurable_const
    (Measurable.ite (measurableSet_eq_fun hl.snd measurable_const) measurable_const measurable_const)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Strict-past returns continue after every actual V act. The context
changes the learned presentation, never the cash rule. -/
def cashWorld (ε : ℝ) (c : Bool) (G : EquationGround Ω Coord) :
    ConstructedWorld (mind ε) G := by
  have hm : Measurable (fun p : ℝ × FiniteActionHistory (Fin 12) ↦
      cashPacket c (cashMark (actionPast p.1 p.2))) :=
    (measurable_of_finite (cashPacket c)).comp
      (cashMark_measurable.comp actionPast_measurable)
  have hb (h : FiniteActionHistory (Fin 12)) : ‖cashPacket c (cashMark h)‖ ≤ 2 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    rw [Real.norm_eq_abs,abs_of_nonneg (cashPacket_bounds c _ i).1]
    exact (cashPacket_bounds c _ i).2
  refine {
    world := fun _ h _ ↦ cashPacket c (cashMark h)
    causal := {joint := ?_,history_progressive := ?_,common_bound := ?_}
    nonnegative := fun _ _ _ _ _ i ↦ (cashPacket_bounds c _ i).1
    off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i)) }
  · have hp : Measurable (fun p :
        (ℝ≥0 × {h : FiniteActionHistory (Fin 12) // ChronologicalHistory h}) × Ω ↦
          ((p.1.1:ℝ),p.1.2.val)) :=
      (measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
        (measurable_subtype_coe.comp measurable_fst.snd)
    dsimp only [strictPastInput]
    convert hm.comp hp using 1
    funext p
    rfl
  · intro H
    have hp : Measurable[(inferInstance : MeasurableSpace
        (Iic H × {h : FiniteActionHistory (Fin 12) // ChronologicalHistory h})).prod
          (G.filtration H)] (fun p :
        (Iic H × {h : FiniteActionHistory (Fin 12) // ChronologicalHistory h}) × Ω ↦
          (((p.1.1:ℝ≥0):ℝ),p.1.2.val)) :=
      (measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
          (measurable_subtype_coe.comp measurable_fst.snd)
    dsimp only [strictPastInput]
    convert hm.comp hp using 1
    funext p
    rfl
  · exact .of_forall fun _ _ _ _ _ ↦ ⟨2,by norm_num,fun _ _ ↦ hb _⟩

def cashExperiment (ε : ℝ) (hε : 0 < ε) (context : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    StateExperiment Ω 12 2 Unit Unit Coord :=
  {exactExperiment ε hε context G hG with world := cashWorld ε context G}

theorem cash_start (ε : ℝ) (hε : 0 < ε) (c : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) :
    ((cashExperiment ε hε c G hG).supportHistory ω).state 0=(exactStart ε c).val := by
  rw [physicalGlobal_state_zero]
  rfl

theorem cash_scores (ε : ℝ) (hε : 0 < ε) (c clock : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) (i : Fin 12) :
    let R := (cashExperiment ε hε c G hG).supportHistory ω
    R.reads.scores clock (R.realPath 0) i=
      if i=favored c then 2/5 else if i=opposed c then 1/5 else 0 := by
  dsimp only
  cases clock
  · change (mind ε).reads.output _ = _
    rw [output_eq]
    change mindActivity (((cashExperiment ε hε c G hG).supportHistory ω).state 0) i+
      mindValue (((cashExperiment ε hε c G hG).supportHistory ω).state 0) i 0 ()-
      mindValue (((cashExperiment ε hε c G hG).supportHistory ω).state 0) i 1 ()=_
    rw [cash_start]
    simp [exactStart,mindActivity,mindValue]
  · change (mind ε).reads.attention _ = _
    rw [attention_eq]
    change mindActivity (((cashExperiment ε hε c G hG).supportHistory ω).state 0) i+
      ε*(mindValue (((cashExperiment ε hε c G hG).supportHistory ω).state 0) i 0 ()-
      mindValue (((cashExperiment ε hε c G hG).supportHistory ω).state 0) i 1 ())=_
    rw [cash_start]
    simp [exactStart,mindActivity,mindValue]

theorem cash_first (ε : ℝ) (hε : 0 < ε) (c clock : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) (H : ℝ≥0) :
    (cashExperiment ε hε c G hG).supportRecord H clock 0 ω=(0,Sum.inl (favored c)) := by
  let E := cashExperiment ε hε c G hG
  let R := E.supportHistory ω
  have hguard : 0 ≤ R.reads.guards clock (R.realPath 0) (favored c) := by
    cases clock
    · have ho : E.mind.reads.outputs (favored c)=true := by
        apply (output_iff ε _).mpr
        cases c <;> simp [favored]
      change 0 ≤ if E.mind.reads.outputs (favored c) then
        R.reads.scores false (R.realPath 0) (favored c)-E.mind.reads.actionBar else -1
      rw [ho,ite_eq_left rfl,cash_scores]
      change 0 ≤ (if favored c=favored c then (2/5:ℝ) else _)-(3/10:ℚ)
      norm_num
    · change 0 ≤ min (mindActivity (R.state 0) (favored c)-_)
        (R.reads.scores true (R.realPath 0) (favored c)-_)
      rw [cash_start,cash_scores]
      simp only [mindActivity,exactStart,ite_true]
      change 0 ≤ min ((2/5:ℝ)-(1/20:ℚ)) ((2/5:ℝ)-(1/10:ℚ))
      norm_num
  obtain ⟨t,ht,he⟩ := native_first_certificate ((R.native H clock).search 0)
    (favored c) (L := 0) (U := 0)
    (by rw [(R.native H clock).initial_release]) H.coe_nonneg
    (fun s hs hlt _ ↦ by rw [(R.native H clock).initial_release] at hs; linarith)
    hguard (by
      intro s hs j hj _
      have hz : s=0 := le_antisymm hs.2 hs.1
      subst s
      refine ⟨hguard,?_⟩
      rw [cash_scores,cash_scores,ite_eq_right hj,ite_eq_left rfl]
      split_ifs <;> norm_num)
  have ht0 : t=0 := le_antisymm ht.2 ht.1
  subst t
  rw [E.support_record_eq,he]
  rfl

/-- At the tested act the entire value bank is matched at zero, so every
numerical weak ranking agrees. Both separate native clocks nevertheless
choose opposite contents in the two contexts. -/
theorem bank_and_native_countercase (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) (H : ℝ≥0) :
    (∀ c i b a, mindValue (((cashExperiment ε hε c G hG).supportHistory ω).state 0) i b a=0) ∧
    (∀ clock, (cashExperiment ε hε false G hG).supportRecord H clock 0 ω=(0,Sum.inl 0) ∧
      (cashExperiment ε hε true G hG).supportRecord H clock 0 ω=(0,Sum.inl 1)) := by
  refine ⟨?_,?_⟩
  · intro c i b a
    rw [cash_start]
    rfl
  · intro clock
    constructor
    · simpa [favored] using cash_first ε hε false clock G hG ω H
    · simpa [favored] using cash_first ε hε true clock G hG ω H

end
end MindFormal.A617Transaction.Countercases
