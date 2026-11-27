import MindFormal.Example.ValueWitnesses.NeutralNative

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Large
noncomputable section
open Set MeasureTheory ValueWitnesses.NeutralFocus
open scoped NNReal Topology BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def switchTime : ℝ := 2+1000000*Real.log 2
def releaseTime : ℝ := switchTime+3

theorem switchTime_ge_two : 2 ≤ switchTime := by
  have hh := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  dsimp [switchTime]
  linarith

theorem releaseTime_pos : 0 < releaseTime := by
  dsimp [releaseTime]
  linarith [switchTime_ge_two]

def data : RationalMind 2 1 Unit Unit Coord :=
  { ValueWitnesses.NeutralFocus.data with
    gainFloor := 1/100000
    gainCap := 1/100000
    delivery := fun _ _ ↦ 1/2 }

theorem data_admissible : data.Admissible := by decide +kernel

def clip (z : Fin 1 → ℝ) : Fin 1 → ℝ := fun b ↦ min (z b) 1

theorem clip_lipschitz : LipschitzWith 1 clip := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [dist_pi_le_iff (by positivity)]
  intro b
  have hh := (LipschitzWith.id.min_const (1:ℝ)).dist_le_mul (z b) (w b)
  have hp := norm_le_pi_norm (z-w) b
  simpa [clip,NNReal.coe_one,one_mul,dist_eq_norm,Pi.sub_apply] using hh.trans
    (by simpa only [NNReal.coe_one,one_mul,dist_eq_norm,Pi.sub_apply] using hp)

theorem clip_nonnegative {z : Fin 1 → ℝ} (hz : 0 ≤ z) : 0 ≤ clip z := by
  intro b
  exact le_min (hz b) (by norm_num)

theorem clip_norm {z : Fin 1 → ℝ} (hz : 0 ≤ z) : ‖clip z‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro b
  rw [Real.norm_eq_abs,abs_of_nonneg (clip_nonnegative hz b)]
  exact min_le_right _ _

def mind (eps : ℝ) : EquationInstance 2 1 Unit Unit Coord :=
  { data.toInstance data_admissible eps with
    drive := ValueWitnesses.NeutralFocus.drive
    presence := ValueWitnesses.NeutralFocus.presence
    delivery := fun u ↦ clip ((data.toInstance data_admissible eps).delivery u)
    pause := fun _ ↦ releaseTime }

theorem regular (eps : ℝ) : PresenceIndependentRegularity (mind eps).drift := by
  let A := data.admission data_admissible (by norm_num : (0:ℝ) < 1)
  refine { A.regular with
    drive := fun q _ ↦ lipschitzOnBalls_of_locallyLipschitz (drive_local q) _
    presence := fun R hR ↦ ⟨5,presence_lipschitz.mono (fun _ h ↦ h.1)⟩
    drive_growth := drive_growth
    reward := ?_
    reward_growth := ?_ }
  · intro R hR
    obtain ⟨K,hK⟩ := A.regular.reward R hR
    refine ⟨K,LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
    have hh := hK.dist_le_mul u hu v hv
    have hc := clip_lipschitz.dist_le_mul ((data.toInstance data_admissible 1).drift.reward u)
      ((data.toInstance data_admissible 1).drift.reward v)
    change ‖clip _-clip _‖ ≤ (K:ℝ)*‖u-v‖
    simp only [dist_eq_norm,NNReal.coe_one,one_mul] at hc hh
    exact hc.trans hh
  · refine ⟨1,by norm_num,?_⟩
    intro u hu
    have hn := A.delivery_nonnegative (fun i ↦ u i.val) (fun i ↦ hu i.val)
    change ‖clip _‖ ≤ 1*(1+‖u‖)
    exact (clip_norm hn).trans (by nlinarith [norm_nonneg u])

theorem admitted {eps : ℝ} (heps : 0 < eps) : InstanceAdmission (mind eps) := by
  let A := data.admission data_admissible heps
  refine { A with
    pause_positive := fun _ ↦ releaseTime_pos
    regular := regular eps
    drive_bounded_lipschitz := lipschitzOnBalls_of_locallyLipschitz drive_joint_local _
    presence_differentiable := fun r _ ↦ (presence_deriv r).differentiableAt.differentiableWithinAt
    presence_derivative_lipschitz := presence_derivative_regular
    presence_growth := presence_growth
    drive_nonnegative := fun u hu q hq v ↦ hu.trans (drive_bounds hu hq v).1
    drive_input_monotone := fun q _ v ↦ drive_input_mono q v
    drive_attended := fun u _ v ↦ drive_focus u v
    drive_magnitude_monotone := fun u hu q _ v w hvw ↦ drive_magnitude u q hu v w hvw
    drive_magnitude_bounded := (ValueWitnesses.NeutralFocus.admitted heps).drive_magnitude_bounded
    drive_zero := drive_zero
    presence_nonnegative := presence_order.1
    presence_monotone := presence_order.2.1
    presence_zero := presence_order.2.2
    delivery_lipschitz := by
      intro R hR
      obtain ⟨K,hK⟩ := A.delivery_lipschitz R hR
      refine ⟨K,LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
      have hh := hK.dist_le_mul u hu v hv
      have hc := clip_lipschitz.dist_le_mul ((data.toInstance data_admissible eps).delivery u)
        ((data.toInstance data_admissible eps).delivery v)
      change ‖clip _-clip _‖ ≤ (K:ℝ)*‖u-v‖
      simp only [dist_eq_norm,NNReal.coe_one,one_mul] at hc hh
      exact hc.trans hh
    delivery_growth := by
      refine ⟨1,by norm_num,?_⟩
      intro u hu
      change ‖clip _‖ ≤ 1*(1+‖u‖)
      exact (clip_norm (A.delivery_nonnegative u hu)).trans (by nlinarith [norm_nonneg u])
    delivery_nonnegative := fun u hu ↦ clip_nonnegative (A.delivery_nonnegative u hu)
    delivery_zero := ?_ }
  · change clip ((data.toInstance data_admissible eps).delivery 0) = 0
    rw [A.delivery_zero]
    ext b
    norm_num [clip]

def constant (eps : ℝ) : ConstantInstanceNoise (mind eps) where
  matrix := fun c j ↦ eps*(data.loading c j : ℝ)
  constant := fun _ ↦ rfl

def input (t : ℝ) : Fin 2 → ℝ := fun _ ↦ if t < switchTime then 1 else 100

theorem input_nonnegative (t : ℝ) : 0 ≤ input t := by
  intro i
  dsimp [input]
  split_ifs <;> norm_num

theorem input_bounds (t : ℝ) (i : Fin 2) : 1 ≤ input t i ∧ input t i ≤ 100 := by
  dsimp [input]
  split_ifs <;> norm_num

theorem input_measurable : Measurable input := by
  exact Measurable.of_eval fun _ ↦
    Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const

def R (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) : PhysicalGlobalData 2 1 Unit Unit where
  data := (mind eps).drift
  regular := canonicalPresence_regular_of_primitives _ (regular eps) presence_derivative_regular
  rate_nonneg := fun _ ↦ by norm_num [mind,data,ValueWitnesses.NeutralFocus.data,
    RationalMind.toInstance,EquationInstance.drift]
  start := initial winner a
  driver := 0
  driver_zero := rfl
  driver_trace := fun _ _ _ ↦ rfl
  read := fun t _ ↦ input t
  measurable := fun _ _ ↦ input_measurable.comp (measurable_id.max measurable_const)
  nonnegative := fun _ _ t _ ↦ input_nonnegative t
  bounded := fun _ _ _ _ ↦ ⟨100,by norm_num,fun _ _ ↦ by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    rw [Real.norm_eq_abs,abs_of_nonneg (input_nonnegative _ i)]
    exact (input_bounds _ i).2⟩
  pause := fun _ ↦ releaseTime
  pause_pos := fun _ ↦ releaseTime_pos
  reads := (mind eps).reads

theorem R_initial (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) :
    (R eps winner a).state 0 = (initial winner a).val := physicalGlobal_state_zero _

theorem R_input (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (t : ℝ) :
    (R eps winner a).input t = input t := by
  change input (max t 0) = input t
  by_cases ht : 0 ≤ t
  · rw [max_eq_left ht]
  · have ht' : t < switchTime := by linarith [switchTime_ge_two]
    have hz : (0:ℝ) < switchTime := by linarith [switchTime_ge_two]
    rw [max_eq_right (not_le.mp ht).le]
    funext i
    change (if (0:ℝ) < switchTime then 1 else 100) =
      (if t < switchTime then 1 else 100)
    rw [ite_eq_left ht',ite_eq_left hz]

theorem reward_one (eps : ℝ) (t : ℝ) (b : Fin 1) :
    (mind eps).drift.reward (input t) b = 1 := by
  fin_cases b
  dsimp [mind,EquationInstance.drift,clip,RationalMind.toInstance,data,
    ValueWitnesses.NeutralFocus.data]
  norm_num [input,Fin.sum_univ_two]
  split_ifs <;> norm_num

end
end MindFormal.A695LearningValue.Large
