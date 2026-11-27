import MindFormal.Example.A695LearningValue.NeutralRows
import MindFormal.Tools.ReflectedLinear.Trace

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Neutral
noncomputable section
open Set MeasureTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

def sensory (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2) (t : ℝ) : ℝ :=
  drive 100 ((R eps winner a).pulse t i) (mindValue ((R eps winner a).state t) i)

def incoming (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2) (t : ℝ) : ℝ :=
  ∑ j,w eps winner a i j t*x eps winner a j t

def charge (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2) (t : ℝ) : ℝ :=
  assembledInputs (R eps winner a).data ((R eps winner a).input t)
    ((R eps winner a).pulse t) ((R eps winner a).state t) i

theorem sensory_bounds (eps : ℝ) (winner : Fin 2) (a : ℝ≥0)
    (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    100 ≤ sensory eps winner a i t ∧ sensory eps winner a i t ≤ 201 := by
  simpa only [sensory,show (100:ℝ)+101=201 by norm_num] using
    ValueWitnesses.NeutralFocus.drive_bounds (by norm_num : (0:ℝ) ≤ 100)
      (pulse_binary eps winner a i ht) (mindValue ((R eps winner a).state t) i)

theorem error_eq (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2) (t : ℝ) :
    actualError (R eps winner a) i t =
      sensory eps winner a i t-incoming eps winner a i t := by
  have hd : (R eps winner a).data.drive = drive := rfl
  have hu : (R eps winner a).input t i = 100 :=
    congrFun (nativeReference_input eps winner a t) i
  simp only [actualError,hd,hu,sensory,incoming,w,x]

theorem charge_eq (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2) (t : ℝ) :
    charge eps winner a i t =
      max (sensory eps winner a i t+incoming eps winner a i t) 0 := by
  have hd : (R eps winner a).data.drive = drive := rfl
  have hu : (R eps winner a).input t i = 100 :=
    congrFun (nativeReference_input eps winner a t) i
  have hp : (R eps winner a).data.transform.ψ = fun z ↦ max z 0 := rfl
  have hr (z : Unit → ℝ) : (R eps winner a).data.residue z = 0 := by
    norm_num [R,nativeReference,mind,data,RationalMind.toInstance,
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
    96 ≤ charge eps winner a i t ∧ charge eps winner a i t ≤ 205 := by
  have hd := sensory_bounds eps winner a i ht
  have hw := abs_le.mp (incoming_bound eps winner a ha ht hW i)
  rw [charge_eq,max_eq_left (by linarith)]
  constructor <;> linarith

theorem error_bound (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hW : ∀ i j, |w eps winner a i j t| ≤ 2) (i : Fin 2) :
    |actualError (R eps winner a) i t| ≤ 205 := by
  have hd := sensory_bounds eps winner a i ht
  have hw := abs_le.mp (incoming_bound eps winner a ha ht hW i)
  rw [error_eq,abs_le]
  constructor <;> linarith

theorem target_lower (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hW : ∀ i j, |w eps winner a i j t| ≤ 2) (i : Fin 2) :
    2/25 ≤ target eps winner a i t := by
  have h0 := charge_bounds eps winner a ha ht hW 0
  have h1 := charge_bounds eps winner a ha ht hW 1
  have hi := charge_bounds eps winner a ha ht hW i
  have hp : 0 < (100:ℝ)+∑ j,charge eps winner a j t := by
    rw [Fin.sum_univ_two]
    linarith
  have hu : (100:ℝ)+∑ j,charge eps winner a j t ≤ 510 := by
    rw [Fin.sum_univ_two]
    linarith
  have hr : (9/50:ℝ) ≤ charge eps winner a i t/(100+∑ j,charge eps winner a j t) := by
    rw [le_div_iff₀ hp]
    nlinarith
  exact (show (2/25:ℝ) ≤ charge eps winner a i t/
    (100+∑ j,charge eps winner a j t)-1/10 by linarith).trans (le_max_left _ _)

theorem x_lower_on (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    {T t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hW : ∀ s ∈ Icc 0 T, ∀ i j, |w eps winner a i j s| ≤ 2) (i : Fin 2) :
    (2/25)*(1-Real.exp (-t)) ≤ x eps winner a i t := by
  let H : ℝ≥0 := ⟨T,ht.trans htT⟩
  have hh := (learningReference_activity_bounds (ref eps winner a H) i
    (c := 2/25) le_rfl ht htT).1 (by
      intro s hs
      rw [ref_target eps winner a H i ⟨hs.1.le,hs.2.trans htT⟩]
      exact target_lower eps winner a ha hs.1.le (hW s ⟨hs.1.le,hs.2.trans htT⟩) i)
  rw [ResponsivePerturbation.reference_state _ rfl H t ⟨ht,htT⟩,
    ResponsivePerturbation.reference_state _ rfl H 0 ⟨le_rfl,H.coe_nonneg⟩,
    data_nu] at hh
  change referenceActivity 1 (2/25) (x eps winner a i 0) (t-0) ≤ x eps winner a i t at hh
  have hi := (x_bounds eps winner a ha i (t := 0) le_rfl).1
  dsimp [referenceActivity] at hh
  norm_num only [sub_zero,neg_mul,one_mul] at hh
  nlinarith [mul_nonneg hi (Real.exp_pos (-t)).le]

theorem r_lower_on (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    {T t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hW : ∀ s ∈ Icc 0 T, ∀ i j, |w eps winner a i j s| ≤ 2) (i : Fin 2) :
    (2/25)*(1-(1+t)*Real.exp (-t)) ≤ r eps winner a i t := by
  have hc : Continuous (r eps winner a i) := by
    unfold r mindTrace
    exact (continuous_apply (.inr (.inr (.inr (i,()))))).comp
      (R eps winner a).state.continuous
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt (r eps winner a i) (x eps winner a i s-r eps winner a i s) s := by
    have hh := (physicalGlobal_trace_derivative (R eps winner a) s hs.1.le i ())
      |>.hasDerivAt (Ici_mem_nhds hs.1)
    rw [data_rate,one_mul] at hh
    exact hh
  have hm := ReflectedLinear.trace_order ht
    (ReflectedLinear.settlingTrace (2/25) 0 0) (r eps winner a i)
    (ReflectedLinear.settlingActivity (2/25) 0) (x eps winner a i)
    (by unfold ReflectedLinear.settlingTrace; fun_prop) hc.continuousOn
    (fun s _ ↦ ReflectedLinear.settling_trace_derivative _ _ _ s) hd
    (fun s hs ↦ by
      have hh := x_lower_on eps winner a ha hs.1.le (hs.2.le.trans htT) hW i
      dsimp [ReflectedLinear.settlingActivity]
      linarith)
    (by rw [ReflectedLinear.settling_trace_zero,initial_r])
  dsimp [ReflectedLinear.settlingTrace] at hm
  linarith

end
end MindFormal.A695LearningValue.Neutral
