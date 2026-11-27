import MindFormal.Example.A695LearningValue.LargeRows
import MindFormal.Tools.ReflectedLinear.Trace

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Large
noncomputable section
open Set MeasureTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

def sensory (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2) (t : ℝ) : ℝ :=
  ValueWitnesses.NeutralFocus.drive (input t i) ((R eps winner a).pulse t i)
    (mindValue ((R eps winner a).state t) i)

def incoming (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2) (t : ℝ) : ℝ :=
  ∑ j,w eps winner a i j t*x eps winner a j t

def charge (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2) (t : ℝ) : ℝ :=
  assembledInputs (R eps winner a).data ((R eps winner a).input t)
    ((R eps winner a).pulse t) ((R eps winner a).state t) i

theorem sensory_bounds (eps : ℝ) (winner : Fin 2) (a : ℝ≥0)
    (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ sensory eps winner a i t ∧ sensory eps winner a i t ≤ 201 := by
  have hh := ValueWitnesses.NeutralFocus.drive_bounds (input_nonnegative t i)
    (pulse_binary eps winner a i ht) (mindValue ((R eps winner a).state t) i)
  have hu := input_bounds t i
  change 1 ≤ ValueWitnesses.NeutralFocus.drive _ _ _ ∧
    ValueWitnesses.NeutralFocus.drive _ _ _ ≤ 201
  constructor <;> linarith

theorem error_eq (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2) (t : ℝ) :
    actualError (R eps winner a) i t =
      sensory eps winner a i t-incoming eps winner a i t := by
  have hd : (R eps winner a).data.drive = drive := rfl
  have hu : (R eps winner a).input t i = input t i :=
    congrFun (R_input eps winner a t) i
  simp only [actualError,hd,hu,sensory,incoming,w,x]

theorem charge_eq (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2) (t : ℝ) :
    charge eps winner a i t =
      max (sensory eps winner a i t+incoming eps winner a i t) 0 := by
  have hd : (R eps winner a).data.drive = drive := rfl
  have hu : (R eps winner a).input t i = input t i :=
    congrFun (R_input eps winner a t) i
  have hp : (R eps winner a).data.transform.ψ = fun z ↦ max z 0 := rfl
  have hr (z : Unit → ℝ) : (R eps winner a).data.residue z = 0 := by
    norm_num [R,mind,data,ValueWitnesses.NeutralFocus.data,RationalMind.toInstance,
      EquationInstance.drift]
  simp only [charge,assembledInputs,rawInput,hd,hu,hp,hr,add_zero,sensory,incoming,w,x]

theorem incoming_bound (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hW : ∀ i j, |w eps winner a i j t| ≤ 2) (i : Fin 2) :
    |incoming eps winner a i t| ≤ 4 := by
  calc
    _ ≤ ∑ j,|w eps winner a i j t*x eps winner a j t| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 2,(2:ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul,abs_of_nonneg (x_bounds eps winner a ha j ht).1]
      exact (mul_le_mul_of_nonneg_right (hW i j)
        (x_bounds eps winner a ha j ht).1).trans (by
          have := (x_bounds eps winner a ha j ht).2
          linarith)
    _ = 4 := by norm_num

theorem charge_bounds (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hW : ∀ i j, |w eps winner a i j t| ≤ 2) (i : Fin 2) :
    0 ≤ charge eps winner a i t ∧ charge eps winner a i t ≤ 205 := by
  have hd := sensory_bounds eps winner a i ht
  have hw := abs_le.mp (incoming_bound eps winner a ha ht hW i)
  rw [charge_eq]
  exact ⟨le_max_right _ _,max_le (by linarith) (by norm_num)⟩

theorem error_bound (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hW : ∀ i j, |w eps winner a i j t| ≤ 2) (i : Fin 2) :
    |actualError (R eps winner a) i t| ≤ 205 := by
  have hd := sensory_bounds eps winner a i ht
  have hw := abs_le.mp (incoming_bound eps winner a ha ht hW i)
  rw [error_eq,abs_le]
  constructor <;> linarith

theorem charge_high (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    {t : ℝ} (ht : switchTime ≤ t) (hW : ∀ i j, |w eps winner a i j t| ≤ 2)
    (i : Fin 2) : 96 ≤ charge eps winner a i t := by
  have hu : input t i = 100 := by simp only [input,ite_eq_right (not_lt.mpr ht)]
  have hd := (ValueWitnesses.NeutralFocus.drive_bounds (by norm_num : (0:ℝ) ≤ 100)
    (pulse_binary eps winner a i (t := t) (by linarith [switchTime_ge_two]))
    (mindValue ((R eps winner a).state t) i)).1
  have hw := (abs_le.mp (incoming_bound eps winner a ha
    (by linarith [switchTime_ge_two]) hW i)).1
  have hs : 100 ≤ sensory eps winner a i t := by simpa only [sensory,hu] using hd
  rw [charge_eq]
  exact (show (96:ℝ) ≤ sensory eps winner a i t+incoming eps winner a i t by linarith).trans
    (le_max_left _ _)

theorem target_lower_of_charge (eps : ℝ) (winner : Fin 2) (a : ℝ≥0)
    {t : ℝ} (i : Fin 2) (hc : 96 ≤ charge eps winner a i t)
    (hu : ∀ j, charge eps winner a j t ≤ 205)
    (h0 : ∀ j, 0 ≤ charge eps winner a j t) :
    2/25 ≤ target eps winner a i t := by
  have hp : 0 < (100:ℝ)+∑ j,charge eps winner a j t := by
    rw [Fin.sum_univ_two]
    linarith [h0 0,h0 1]
  have hb : (100:ℝ)+∑ j,charge eps winner a j t ≤ 510 := by
    rw [Fin.sum_univ_two]
    linarith [hu 0,hu 1]
  have hr : (9/50:ℝ) ≤ charge eps winner a i t/(100+∑ j,charge eps winner a j t) := by
    rw [le_div_iff₀ hp]
    nlinarith
  exact (show (2/25:ℝ) ≤ charge eps winner a i t/
    (100+∑ j,charge eps winner a j t)-1/10 by linarith).trans (le_max_left _ _)

theorem target_high (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    {t : ℝ} (ht : switchTime ≤ t) (hW : ∀ i j, |w eps winner a i j t| ≤ 2)
    (i : Fin 2) : 2/25 ≤ target eps winner a i t := by
  have ht0 : 0 ≤ t := by linarith [switchTime_ge_two]
  exact target_lower_of_charge eps winner a i (charge_high eps winner a ha ht hW i)
    (fun j ↦ (charge_bounds eps winner a ha ht0 hW j).2)
    (fun j ↦ (charge_bounds eps winner a ha ht0 hW j).1)

end
end MindFormal.A695LearningValue.Large
