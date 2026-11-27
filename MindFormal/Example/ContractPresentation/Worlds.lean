import MindFormal.Example.ContractPresentation.Mind
import MindFormal.Run.HomogeneousActWorld
import MindFormal.Run.SupportRecords

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Two presentations of the same implemented contract. Every post-test act
updates the primary return through the latest retained strict-past action. -/
namespace MindFormal.ContractPresentation
noncomputable section
open Set MeasureTheory RetainedClock
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
local instance : MeasurableSpace (Option Bool) := ⊤
local instance : MeasurableSingletonClass (Option Bool) := ⟨fun _ ↦ trivial⟩

/-- none is the test stream; some true/false is the actual accepting/refusing return. -/
def presentation (reverse expanded : Bool) (mark : Option Bool) (i : Fin 12) : ℝ :=
  if i=favored reverse then 1 else if i=opposed reverse then 2 else
  if i=10 then (if mark=some true then 1 else 1/4) else
  if i=11 then (if mark=some false then 1 else 1/4) else
  if expanded then 1/4 else 0

theorem presentation_bounds (reverse expanded : Bool) (mark : Option Bool) (i : Fin 12) :
    presentation reverse expanded mark i ∈ Icc (0:ℝ) 2 := by
  dsimp [presentation]
  split_ifs <;> norm_num

theorem presentation_primary_bound (reverse expanded : Bool) (mark : Option Bool) :
    presentation reverse expanded mark 10 ≤ 1 ∧ presentation reverse expanded mark 11 ≤ 1 := by
  cases reverse <;> simp only [presentation,favored,opposed,Bool.false_eq_true,
    ite_true,ite_false] <;> norm_num <;> split_ifs <;> norm_num

/-- Neither eight extra word inputs nor the output-role swap changes the return rule. -/
theorem same_material (reverse : Bool) (mark : Option Bool) (b : Fin 2) :
    presentation reverse false mark (if b=0 then 10 else 11) =
      presentation reverse true mark (if b=0 then 10 else 11) := by
  cases reverse <;> fin_cases b <;> simp [presentation,favored,opposed]

/-- The initial V act opens the test. Only later acts select contractual returns. -/
def returnMark (h : FiniteActionHistory (Fin 12)) : Option Bool :=
  if nextIndex h ≤ 1 then none else
    if (h.val (nextIndex h-1)).2 = Sum.inl 0 then some true else some false

theorem returnMark_measurable : Measurable returnMark := by
  have hi := nextIndex_measurable (N := 12)
  have hl : Measurable (fun h : FiniteActionHistory (Fin 12) ↦
      h.val (nextIndex h-1)) :=
    history_slot_measurable.comp (measurable_id.prodMk (hi.sub measurable_const))
  exact Measurable.ite (measurableSet_le hi measurable_const) measurable_const
    (Measurable.ite (measurableSet_eq_fun hl.snd measurable_const)
      measurable_const measurable_const)

variable {Ω : Type*} [MeasurableSpace Ω]

set_option maxHeartbeats 800000 in
-- Elaborating the two completed-history measurable maps needs this local budget.
/-- Source D10 stream on the existing ConstructedWorld interface, for all later actions. -/
def world (ε : ℝ) (reverse expanded : Bool) (G : EquationGround Ω Coord) :
    ConstructedWorld (mind ε) G := by
  have hm : Measurable (fun p : ℝ × FiniteActionHistory (Fin 12) ↦
      presentation reverse expanded (returnMark (actionPast p.1 p.2))) :=
    (measurable_of_finite (presentation reverse expanded)).comp
      (returnMark_measurable.comp actionPast_measurable)
  have hb (h : FiniteActionHistory (Fin 12)) :
      ‖presentation reverse expanded (returnMark h)‖ ≤ 2 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    rw [Real.norm_eq_abs,abs_of_nonneg (presentation_bounds _ _ _ i).1]
    exact (presentation_bounds _ _ _ i).2
  refine {
    world := fun _ h _ ↦ presentation reverse expanded (returnMark h)
    causal := { joint := ?_, history_progressive := ?_, common_bound := ?_ }
    nonnegative := fun _ _ _ _ _ i ↦ (presentation_bounds _ _ _ i).1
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
  · exact Filter.Eventually.of_forall fun _ _ _ _ _ ↦
      ⟨2,by norm_num,fun _ _ ↦ hb _⟩

/-- Original experiment, run globally on its own noise; the truncation is not a hold. -/
def experiment (ε : ℝ) (hε : 0 < ε) (reverse expanded : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    StateExperiment Ω 12 2 Unit Unit Coord where
  mind := mind ε
  admission := admission hε
  ground := G
  completed := hG
  world := world ε reverse expanded G
  start := ⟨fun _ ↦ start reverse,measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := 3
  radius := 2
  radius_pos := by norm_num
  inputBound := 2
  allow := fun _ _ ↦ 1
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ ε^2
  bound_pos := fun _ ↦ sq_pos_of_pos hε
  amp_bound := by
    intro c z _ _ _
    simp only [amplitude_eq]
    rcases c with c | (c | (c | c)) <;> simp [sq_nonneg]

theorem actual_start (ε : ℝ) (hε : 0 < ε) (reverse expanded : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) :
    ((experiment ε hε reverse expanded G hG).supportHistory ω).state 0 = (start reverse).val := by
  rw [physicalGlobal_state_zero]
  rfl

end
end MindFormal.ContractPresentation
