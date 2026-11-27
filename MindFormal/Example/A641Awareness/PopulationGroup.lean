import MindFormal.Example.A641Awareness.PopulationNonorder

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness.ParameterFamily
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

theorem firstReceipt_measurable : Measurable firstReceipt := by
  have he : firstReceipt=fun h : FiniteActionHistory (Fin 1) ↦
      if (h.val 0).2=Sum.inl 0 then (1:ℝ) else 0 := by
    funext h
    unfold firstReceipt
    cases he : (h.val 0).2 with
    | inl i => have hi : i=0 := Subsingleton.elim _ _;subst i;simp
    | inr u => simp
  rw [he]
  have hm : Measurable (fun h : FiniteActionHistory (Fin 1) ↦ (h.val 0).2) :=
    ((measurable_pi_apply 0).comp measurable_subtype_coe).snd
  exact Measurable.ite (measurableSet_eq_fun hm measurable_const)
    measurable_const measurable_const

theorem firstReceipt_bounds (h : FiniteActionHistory (Fin 1)) :
    firstReceipt h ∈ Icc (0:ℝ) 1 := by
  unfold firstReceipt
  cases (h.val 0).2 <;> norm_num

def populationMember (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (s : ℝ) (hs : s ∈ Icc (-1) 1)
    (α : ℝ) (ω : Ω) (a : Bool) : PhysicalGlobalData 1 2 Unit Unit :=
  if a then withReadBar (populationNative P G hG s hs ω) α
    else populationNative P G hG 0 (by norm_num) ω

set_option maxHeartbeats 800000 in
-- Elaborating the primitive dependent group record unfolds both complete
-- native member records while checking the fixed-history world proofs.
/-- Primitive two-member world: only the actual sender's past action
record supplies the added receipt. Both full native continuations are
constructed afresh by PhysicalGroupGlobalData. -/
def populationGroup (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (s : ℝ) (hs : s ∈ Icc (-1) 1)
    (α : ℝ) (ω : Ω) : PhysicalGroupGlobalData Bool (fun _ ↦ 1) (fun _ ↦ 2)
      (fun _ ↦ Unit) (fun _ ↦ Unit) where
  data a := (populationMember P G hG s hs α ω a).data
  regular a := (populationMember P G hG s hs α ω a).regular
  rate_nonneg a := (populationMember P G hG s hs α ω a).rate_nonneg
  start a := (populationMember P G hG s hs α ω a).start
  driver a := (populationMember P G hG s hs α ω a).driver
  driver_zero a := (populationMember P G hG s hs α ω a).driver_zero
  driver_trace a := (populationMember P G hG s hs α ω a).driver_trace
  read _ h a _ := if a then UnconfinedLearning.bitRead (h true)+s*firstReceipt (h false)
    else UnconfinedLearning.bitRead (h false)
  measurable := by
    intro h _ a
    apply measurable_pi_iff.mpr
    intro i
    cases a
    · change Measurable (fun t : ℝ ↦ UnconfinedLearning.bitRead (actionPast (max t 0) (h false)))
      have hi : Measurable (fun t : ℝ ↦ (max t 0,h false)) :=
        (measurable_id.max measurable_const).prodMk measurable_const
      exact UnconfinedLearning.strictBit_measurable.comp hi
    · change Measurable (fun t : ℝ ↦ UnconfinedLearning.bitRead (actionPast (max t 0) (h true))+
        s*firstReceipt (actionPast (max t 0) (h false)))
      have hi : Measurable (fun t : ℝ ↦ (max t 0,h true)) :=
        (measurable_id.max measurable_const).prodMk measurable_const
      have hj : Measurable (fun t : ℝ ↦ (max t 0,h false)) :=
        (measurable_id.max measurable_const).prodMk measurable_const
      exact (UnconfinedLearning.strictBit_measurable.comp hi).add
        (measurable_const.mul (firstReceipt_measurable.comp
          (actionPast_measurable.comp hj)))
  nonnegative := by
    intro h _ a t _ i
    have hr := firstReceipt_bounds (actionPast t (h false))
    cases a
    · exact (UnconfinedLearning.bitRead_bounds (actionPast t (h false))).elim (by intro he;rw [he];norm_num)
        (by intro he;rw [he];norm_num)
    · change 0 ≤ UnconfinedLearning.bitRead (actionPast t (h true))+
        s*firstReceipt (actionPast t (h false))
      have hm := mul_le_mul_of_nonneg_right hs.1 hr.1
      rcases UnconfinedLearning.bitRead_bounds (actionPast t (h true)) with he | he <;>
        rw [he] <;> nlinarith [hr.2]
  bounded := by
    intro h _ a H _
    refine ⟨3,by norm_num,fun t _ ↦ ?_⟩
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    have hr := firstReceipt_bounds (actionPast t (h false))
    cases a
    · change |UnconfinedLearning.bitRead (actionPast t (h false))| ≤ 3
      rcases UnconfinedLearning.bitRead_bounds (actionPast t (h false)) with he | he <;>
        rw [he] <;> norm_num
    · change |UnconfinedLearning.bitRead (actionPast t (h true))+
        s*firstReceipt (actionPast t (h false))| ≤ 3
      have hlo := mul_le_mul_of_nonneg_right hs.1 hr.1
      have hhi := mul_le_mul_of_nonneg_right hs.2 hr.1
      rcases UnconfinedLearning.bitRead_bounds (actionPast t (h true)) with he | he <;>
        rw [he,abs_le] <;> constructor <;> nlinarith [hr.2]
  pause a := (populationMember P G hG s hs α ω a).pause
  pause_pos a := (populationMember P G hG s hs α ω a).pause_pos
  reads a := (populationMember P G hG s hs α ω a).reads

theorem population_group_identification (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (s : ℝ) (hs : s ∈ Icc (-1) 1)
    (α : ℝ) (ω : Ω) (H : ℝ≥0) :
    let D := (populationGroup P G hG s hs α ω).toFinite H
    let R := fun a ↦ (populationMember P G hG s hs α ω a).toFinite H
    D.history=(fun c ↦ (R c.1).coupledHistory c.2) ∧
      ∀ a,D.path a=(R a).coupledPath := by
  dsimp only
  let D := (populationGroup P G hG s hs α ω).toFinite H
  let R := fun a ↦ (populationMember P G hG s hs α ω a).toFinite H
  let h : FiniteClocks.Histories (Bool × Bool) (fun _ ↦ 1) :=
    fun c ↦ (R c.1).coupledHistory c.2
  have hx : PhysicalGroupSolution D (fun a ↦ (R a).coupledPath) h := by
    intro a
    have ha := physical_coupled_solution (R a)
    refine ⟨?_,ha.2⟩
    have hi : EqOn ((R a).world.input ((R a).coupledHistory false).val)
        ((D.single h a).world.input (h (a,false)).val) (Ico 0 (H:ℝ)) := by
      intro t ht
      rw [physical_group_input]
      cases a
      · change (fun i ↦ UnconfinedLearning.bitRead
            (actionPast (max t 0) ((R false).coupledHistory false).val)+
              0*(if 0 < max t 0 then 1 else 0))=
          fun i ↦ UnconfinedLearning.bitRead
            (actionPast (max t 0) ((R false).coupledHistory false).val)
        simp only [zero_mul,add_zero]
      · change (fun i ↦ UnconfinedLearning.bitRead
            (actionPast (max t 0) ((R true).coupledHistory false).val)+
              s*(if 0 < max t 0 then 1 else 0))=
          fun i ↦ UnconfinedLearning.bitRead
            (actionPast (max t 0) ((R true).coupledHistory false).val)+
              s*firstReceipt (actionPast (max t 0) ((R false).coupledHistory false).val)
        have hr : firstReceipt (actionPast (max t 0) ((R false).coupledHistory false).val)=
            if 0 < max t 0 then 1 else 0 :=
          actual_first_receipt P G hG ω H (max t 0)
        rw [hr]
    exact physicalSolution_data_before_transfer H.coe_nonneg (R a).data
      _ _ _ _ hi (fun _ _ ↦ rfl) _ _ _ ha.1
  have he := physical_group_unique D (fun a ↦ (R a).coupledPath) h hx
  exact ⟨he.1.symm,fun a ↦ (congrFun he.2 a).symm⟩

end
end MindFormal.A641Awareness.ParameterFamily
