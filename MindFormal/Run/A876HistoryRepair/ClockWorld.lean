import MindFormal.Equations.A876HistoryRepair.ClockMember
import MindFormal.Run.ConstantAdapter
import MindFormal.Run.HomogeneousActWorld
import MindFormal.Run.PhysicalSolverMeasurability
import MindFormal.Run.PhysicalGlobalEquations

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A876HistoryRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory RetellingSeparation
open scoped NNReal
attribute [local instance] Classical.propDecidable

def clockDose (bit : Bool) (t : ℝ) : ℝ :=
  let s := max 0 (min 5 t)
  if bit = true ∧ s ≤ 1 then 2 + 6*s - 2*s^2 else if s ≤ 1 then 1 + 6*s else 4

theorem clockDose_bounds (bit : Bool) (t : ℝ) :
    0 ≤ clockDose bit t ∧ clockDose bit t ≤ 31 := by
  have hs0 : 0 ≤ max 0 (min 5 t) := le_max_left _ _
  have hs5 : max 0 (min 5 t) ≤ 5 := max_le (by norm_num) (min_le_left _ _)
  unfold clockDose
  dsimp only
  split_ifs with h h'
  · constructor <;> nlinarith [h.2]
  · constructor <;> linarith
  · norm_num

theorem clockDose_measurable : Measurable (fun p : Bool × ℝ ↦ clockDose p.1 p.2) := by
  unfold clockDose
  dsimp only
  have hs : Measurable (fun p : Bool × ℝ ↦ max 0 (min 5 p.2)) := by fun_prop
  apply Measurable.ite
  · exact ((measurable_fst (measurableSet_singleton true))).inter
      (measurableSet_le hs measurable_const)
  · fun_prop
  · exact Measurable.ite (measurableSet_le hs measurable_const)
      (by fun_prop) measurable_const

def clockWorldRead (bit : Bool) (t : ℝ)
    (h : FiniteActionHistory (Fin 2)) (i : Fin 2) : ℝ :=
  if i = 0 then
    (if t ≤ 1 then 1 - historyPulse 4 h t 0
      else if (h.val 1).2 = Sum.inl (0 : Fin 2) then 0 else 1)
  else clockDose bit t

theorem clockWorldRead_bounds (bit : Bool) (t : ℝ)
    (h : FiniteActionHistory (Fin 2)) :
    (0 ≤ clockWorldRead bit t h) ∧ ‖clockWorldRead bit t h‖ ≤ 31 := by
  have hp := historyPulse_binary 4 h t (0 : Fin 2)
  have hb := clockDose_bounds bit t
  have hp0 : 0 ≤ historyPulse 4 h t 0 := by rcases hp with h | h <;> simp_all
  have hp1 : historyPulse 4 h t 0 ≤ 1 := by rcases hp with h | h <;> simp_all
  constructor
  · intro i
    change 0 ≤ clockWorldRead bit t h i
    unfold clockWorldRead
    split_ifs <;> linarith
  · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 31)).mpr
    intro i
    unfold clockWorldRead
    split_ifs
    · rw [Real.norm_eq_abs,abs_le]
      constructor <;> linarith
    · norm_num
    · norm_num
    · rw [Real.norm_eq_abs,abs_le]
      constructor <;> linarith

/-- Joint input measurability is proved in the complete actual strict
action past. The parameter is a primitive world bit, never a native event. -/
theorem clockWorldRead_measurable : Measurable
    (fun p : (Bool × FiniteActionHistory (Fin 2)) × ℝ ↦
      clockWorldRead p.1.1 p.2 (actionPast p.2 p.1.2)) := by
  have hh : Measurable (fun p : (Bool × FiniteActionHistory (Fin 2)) × ℝ ↦
      actionPast p.2 p.1.2) :=
    actionPast_measurable.comp (measurable_snd.prodMk measurable_fst.snd)
  have hp : Measurable (fun p : (Bool × FiniteActionHistory (Fin 2)) × ℝ ↦
      historyPulse 4 (actionPast p.2 p.1.2) p.2) := historyPulse_joint_measurable.comp
    ((measurable_const.prodMk hh).prodMk measurable_snd)
  have hm : Measurable (fun p : (Bool × FiniteActionHistory (Fin 2)) × ℝ ↦
      ((actionPast p.2 p.1.2).val 1).2) :=
    measurable_snd.comp ((measurable_pi_apply 1).comp (measurable_subtype_coe.comp hh))
  apply Measurable.of_eval
  intro i
  by_cases hi : i = 0
  · simp only [clockWorldRead,hi,ite_true]
    exact Measurable.ite (measurableSet_le measurable_snd measurable_const)
      (measurable_const.sub ((measurable_pi_apply (0 : Fin 2)).comp hp))
      (Measurable.ite (measurableSet_eq_fun hm measurable_const) measurable_const measurable_const)
  · simp only [clockWorldRead,hi,ite_false]
    exact clockDose_measurable.comp (measurable_fst.fst.prodMk measurable_snd)

variable {Ω : Type*} [MeasurableSpace Ω]

set_option maxHeartbeats 800000 in
-- Elaborating the full joint/progressive input structures requires this local budget.
/-- Finite input with joint progressiveness on the strict action past. -/
def clockWorld (G : EquationGround Ω (Fin 3)) (bit : Ω → Bool)
    (hm : Measurable[G.filtration 0] bit) : ConstructedWorld clockMind G where
  world := fun t h ω ↦ clockWorldRead (bit ω) t h
  causal := {
    joint := by
      have hb := hm.mono (G.filtration.le 0) le_rfl
      exact clockWorldRead_measurable.comp
        (((hb.comp measurable_snd).prodMk
          (measurable_subtype_coe.comp measurable_fst.snd)).prodMk
            (measurable_coe_nnreal_real.comp measurable_fst.fst))
    history_progressive := by
      intro H
      have hb := hm.mono (G.filtration.mono (show (0:ℝ≥0) ≤ H from zero_le)) le_rfl
      let : MeasurableSpace Ω := G.filtration H
      exact clockWorldRead_measurable.comp
        (((hb.comp measurable_snd).prodMk
          (measurable_subtype_coe.comp measurable_fst.snd)).prodMk
            (measurable_coe_nnreal_real.comp
              (measurable_subtype_coe.comp measurable_fst.fst)))
    common_bound := .of_forall fun ω h _ H _ ↦
      ⟨31,by norm_num,fun t _ ↦ (clockWorldRead_bounds (bit ω) t _).2⟩ }
  nonnegative := fun ω h _ t _ ↦ (clockWorldRead_bounds (bit ω) t _).1
  off_sensed := by
    intro ω h _ t _ i hi
    exact False.elim (hi (Finset.mem_univ i))

def clockRunData (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (bit : Ω → Bool) (hm : Measurable[G.filtration 0] bit) :
    ConstantAmplitudeData Ω 2 2 Unit Unit (Fin 3) :=
  admittedConstantData clockMind clockMind_admission clockConstant G hG
    (clockWorld G bit hm) ⟨fun _ ↦ ⟨clockStartValue,clockStart_physical⟩,measurable_const⟩

def clockRun (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (bit : Ω → Bool) (hm : Measurable[G.filtration 0] bit) (ω : Ω) :
    PhysicalGlobalData 2 2 Unit Unit :=
  (clockRunData G hG bit hm).toPhysicalNoiseData.globalData ω

theorem clock_run_start (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (bit : Ω → Bool) (hm : Measurable[G.filtration 0] bit) (ω : Ω) :
    (clockRun G hG bit hm ω).state 0 = clockStartValue := by
  rw [physicalGlobal_state_zero]
  rfl

end
end MindFormal.A876HistoryRepair
