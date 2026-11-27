import MindFormal.Example.A641Practice.SymmetricPrimitives

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def initial : PhysicalState 6 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl _ => 0
    | .inr (.inl i) => if i=0 then 1/10-duration/10 else
        if i=1 then 1/5 else if i=2 then 1/50 else if i=3 then 2/5 else 0
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr _)) => 0,
    by constructor <;> intro i <;> (try intro l) <;> fin_cases i <;>
      norm_num [mindActivity,mindTrace,duration]⟩

/-- Every actual output returns a positive reward/cost increment at a
fixed delay. The duration is shorter than the actual V refractory interval. -/
def pulseLabel (t : ℝ) (h : FiniteActionHistory (Fin 6)) : Fin 6 ⊕ Unit :=
  if RetainedClock.nextIndex h≠0 ∧ (TaskPreparations.lastSlot h).1+duration/4 ≤ t ∧
      t < (TaskPreparations.lastSlot h).1+duration/2 then (TaskPreparations.lastSlot h).2
  else Sum.inr ()

theorem pulseLabel_measurable :
    Measurable (fun p : ℝ × FiniteActionHistory (Fin 6) ↦ pulseLabel p.1 p.2) := by
  have hl : Measurable (fun p : ℝ × FiniteActionHistory (Fin 6) ↦ TaskPreparations.lastSlot p.2) :=
    TaskPreparations.lastSlot_measurable.comp measurable_snd
  apply Measurable.ite _ hl.snd measurable_const
  exact (measurableSet_eq_fun (RetainedClock.nextIndex_measurable.comp measurable_snd)
    (measurable_const (a:=0))).compl.inter
      ((measurableSet_le (hl.fst.add_const (duration/4)) measurable_fst).inter
        (measurableSet_lt measurable_fst (hl.fst.add_const (duration/2))))

def received (changed : Bool) (label : Fin 6 ⊕ Unit) : Fin 6 → ℝ :=
  ![if changed then 10 else 0,0,0,0,
    if label=Sum.inl 3 then 1/5 else 1/10,
    if label=Sum.inl 3 then 3/20 else 1/10]

def returned (changed : Bool) (p : ℝ × FiniteActionHistory (Fin 6)) : Fin 6 → ℝ :=
  received changed (pulseLabel p.1 p.2)

theorem received_bounds (changed : Bool) (label : Fin 6 ⊕ Unit) (i : Fin 6) :
    received changed label i∈Icc (0:ℝ) 10 := by
  fin_cases i <;> cases changed <;> dsimp [received] <;> (try split_ifs) <;> norm_num

def program (changed : Bool) : A595Carried.InputProgram 6 where
  read := returned changed
  measurable := (measurable_of_finite (received changed)).comp pulseLabel_measurable
  bound := 10
  bound_nonneg := by norm_num
  bounded := fun p ↦ (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 10)).mpr fun i ↦ by
    change ‖received changed (pulseLabel p.1 p.2) i‖ ≤ 10
    rw [Real.norm_eq_abs,abs_of_nonneg (received_bounds changed _ i).1]
    exact (received_bounds changed _ i).2
  nonnegative := fun p i ↦ (received_bounds changed _ i).1

/-- This numerical solver uses its own Fin encoding. Content calibration
and priority transport are made explicit in SymmetricEncoding. -/
def experiment {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
    (hB : CompletedEquationGround B) (noise : ℝ) (hn : 0 < noise) (changed : Bool) (H : ℝ≥0) :
    StateExperiment Ω 6 2 Unit Unit Coord :=
  A595Carried.episodeExperiment (mind noise) (admitted hn) B hB (program changed)
    (fun _ i hi ↦ by change i∉data.sensed at hi;simp [data,Preparation.data] at hi)
    initial ⟨0,0,0,H⟩ (fun _ ↦ noise) (fun _ ↦ hn) (by
      intro z _ c
      rw [amplitude_eq]
      rcases c with c | (c | (c | c))
      · simp [PageFamily.matrix]
      · simp [PageFamily.matrix]
      · simp [PageFamily.matrix]
      · simpa [PageFamily.matrix] using sq_nonneg noise)

theorem initial_score (noise : ℝ) (c : Bool) (i : Fin 6) :
    (mind noise).reads.scores c initial i=mindActivity initial.val i := by
  cases c <;> fin_cases i <;> norm_num [initial,mind,A595Carried.Source.withGain,withDrive,
    data,Preparation.data,RationalMind.toInstance,PhysicalNativeReads.scores,
    physicalReadState,RationalMind.readMap,linearRead_apply,mindActivity,mindValue,Fin.sum_univ_succ]

theorem initial_events (G : PhysicalGlobalData 6 2 Unit Unit) {noise : ℝ}
    (hi : G.state 0=initial.val) (hr : G.reads=(mind noise).reads)
    (H : ℝ≥0) (c : Bool) : ((G.native H c).search 0).event=some (0,3) := by
  have hz : G.realPath 0=initial := Subtype.ext hi
  apply RetellingSeparation.event_at_release _ (G.native H c).initial_release H.coe_nonneg 3
  · rw [hr,hz]
    cases c <;> norm_num [PhysicalNativeReads.guards,PhysicalNativeReads.scores,physicalReadState,
      mind,A595Carried.Source.withGain,withDrive,data,Preparation.data,RationalMind.toInstance,
      RationalMind.readMap,linearRead_apply,initial,mindActivity,mindValue,Fin.sum_univ_succ]
  · intro j hj _
    rw [hr,hz,initial_score,initial_score]
    fin_cases j <;> norm_num [initial,mindActivity,duration] at *

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
  (noise : ℝ) (hn : 0 < noise) (changed : Bool) (H : ℝ≥0)

theorem actual_initial (z : Ω) :
    ((experiment B hB noise hn changed H).supportHistory z).state 0=initial.val := physicalGlobal_state_zero _

theorem actual_return {z : Ω} (hz : (experiment B hB noise hn changed H).own.data.toPhysicalNoiseData.Good z)
    {t : ℝ} (ht : t∈Icc (0:ℝ) H) :
    let G := (experiment B hB noise hn changed H).supportHistory z
    G.input t=returned changed (t,actionPast t (nativeActionHistory (G.native H false))) := by
  dsimp only
  let G := (experiment B hB noise hn changed H).supportHistory z
  rw [physicalGlobal_input_eq G H t ht]
  change G.read (max t 0) (actionPast (max t 0) ((G.toFinite H).coupledHistory false).val)=_
  rw [max_eq_left ht.1,A595Carried.finite_history_native]
  change (if (experiment B hB noise hn changed H).own.data.toPhysicalNoiseData.Good z then
    returned changed (t,actionPast t (nativeActionHistory (G.native H false))) else 0)=_
  simp only [hz,ite_true]
  rfl

end
end MindFormal.A641Practice.Symmetric
