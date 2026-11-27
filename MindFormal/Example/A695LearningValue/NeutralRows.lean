import MindFormal.Example.ValueWitnesses.NeutralNative
import MindFormal.Run.ResponsivePerturbation.Reference
import MindFormal.Run.ActualWriting
import MindFormal.Tools.A595Carried.IntegralBarrier

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Neutral
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev R (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) :=
  ValueWitnesses.NeutralFocus.nativeReference eps winner a
abbrev ref (eps : ℝ) (winner : Fin 2) (a H : ℝ≥0) :=
  ResponsivePerturbation.reference (R eps winner a) rfl H

@[simp] theorem data_nu (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) :
    (R eps winner a).data.activity.ν = 1 := by
  norm_num [R,ValueWitnesses.NeutralFocus.nativeReference,
    ValueWitnesses.NeutralFocus.mind,ValueWitnesses.NeutralFocus.data,
    RationalMind.toInstance,EquationInstance.drift]

@[simp] theorem data_sigma (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) :
    (R eps winner a).data.activity.σ = 100 := by
  norm_num [R,ValueWitnesses.NeutralFocus.nativeReference,
    ValueWitnesses.NeutralFocus.mind,ValueWitnesses.NeutralFocus.data,
    RationalMind.toInstance,EquationInstance.drift]

@[simp] theorem data_g (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) :
    (R eps winner a).data.activity.g = 1/10 := by
  norm_num [R,ValueWitnesses.NeutralFocus.nativeReference,
    ValueWitnesses.NeutralFocus.mind,ValueWitnesses.NeutralFocus.data,
    RationalMind.toInstance,EquationInstance.drift]

@[simp] theorem data_rate (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) :
    (R eps winner a).data.rate () = 1 := by
  norm_num [R,ValueWitnesses.NeutralFocus.nativeReference,
    ValueWitnesses.NeutralFocus.mind,ValueWitnesses.NeutralFocus.data,
    RationalMind.toInstance,EquationInstance.drift]

def x (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2) (t : ℝ) : ℝ :=
  mindActivity ((R eps winner a).state t) i

def r (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2) (t : ℝ) : ℝ :=
  mindTrace ((R eps winner a).state t) i ()

def w (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i j : Fin 2) (t : ℝ) : ℝ :=
  mindRelation ((R eps winner a).state t) i j

def v (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2) (t : ℝ) : ℝ :=
  mindValue ((R eps winner a).state t) i 0 ()

def target (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2) (t : ℝ) : ℝ :=
  normalizedTarget 100 (1/10) (assembledInputs (R eps winner a).data
    ((R eps winner a).input t) ((R eps winner a).pulse t) ((R eps winner a).state t)) i

theorem initial_x (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2) :
    x eps winner a i 0 = if i=winner then (a : ℝ) else 0 := by
  rw [x,ValueWitnesses.NeutralFocus.nativeReference_initial]
  simp [mindActivity,ValueWitnesses.NeutralFocus.initial]

theorem initial_r (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2) :
    r eps winner a i 0 = 0 := by
  rw [r,ValueWitnesses.NeutralFocus.nativeReference_initial]
  rfl

theorem initial_w (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i j : Fin 2) :
    w eps winner a i j 0 = 0 := by
  rw [w,ValueWitnesses.NeutralFocus.nativeReference_initial]
  rfl

theorem initial_v (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2) :
    v eps winner a i 0 = 0 := by
  rw [v,ValueWitnesses.NeutralFocus.nativeReference_initial]
  rfl

theorem ref_target (eps : ℝ) (winner : Fin 2) (a H : ℝ≥0) (i : Fin 2)
    {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) :
    (ref eps winner a H).target i t = target eps winner a i t := by
  unfold LearningReference.target
  rw [ResponsivePerturbation.reference_state _ rfl H t ht,
    (ResponsivePerturbation.reference_input_mode _ rfl H t ht).1,
    (ResponsivePerturbation.reference_input_mode _ rfl H t ht).2]
  simp only [data_sigma,data_g,target]

theorem target_bounds (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2) (t : ℝ) :
    0 ≤ target eps winner a i t ∧ target eps winner a i t ≤ 9/10 := by
  have h := assembledTarget_bounds (R eps winner a).data
    ((R eps winner a).input t) ((R eps winner a).pulse t) ((R eps winner a).state t) i
  simp only [data_sigma,data_g] at h
  constructor
  · exact h.1
  · exact h.2.le.trans (by norm_num)

theorem x_bounds (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ x eps winner a i t ∧ x eps winner a i t ≤ 1 := by
  have h0 := ((R eps winner a).realPath t).property.1 i
  let H : ℝ≥0 := ⟨t,ht⟩
  have hu := (learningReference_activity_bounds (ref eps winner a H) i
    (c := 1) le_rfl ht le_rfl).2 (by
      intro s hs
      rw [ref_target eps winner a H i ⟨hs.1.le,hs.2⟩]
      exact (target_bounds eps winner a i s).2.trans (by norm_num))
  rw [ResponsivePerturbation.reference_state _ rfl H t ⟨ht,le_rfl⟩,
    ResponsivePerturbation.reference_state _ rfl H 0 ⟨le_rfl,ht⟩] at hu
  rw [data_nu] at hu
  change x eps winner a i t ≤ referenceActivity 1 1 (x eps winner a i 0) (t-0) at hu
  have hstart : x eps winner a i 0 ≤ 1 := by
    rw [initial_x]
    split_ifs <;> linarith
  have hh : referenceActivity 1 1 (x eps winner a i 0) (t-0) ≤ 1 := by
    unfold referenceActivity
    nlinarith [Real.exp_pos (-(1 : ℝ)*(t-0))]
  exact ⟨h0,hu.trans hh⟩

theorem r_bounds (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ r eps winner a i t ∧ r eps winner a i t ≤ 1 := by
  have h0 := ((R eps winner a).realPath t).property.2 i ()
  have hh := actual_trace_upper (R eps winner a) i () le_rfl ht (initial_r eps winner a i)
    (fun s hs ↦ (x_bounds eps winner a ha i hs.1).2)
  rw [data_rate] at hh
  change r eps winner a i t ≤ 1*(1-Real.exp (-1*(t-0))) at hh
  exact ⟨h0,by linarith [Real.exp_pos (-1*(t-0))]⟩

theorem presence_bounds (eps : ℝ) (winner : Fin 2) (a : ℝ≥0)
    (i : Fin 2) (t : ℝ) :
    0 ≤ ValueWitnesses.NeutralFocus.cap (r eps winner a i t) ∧
      ValueWitnesses.NeutralFocus.cap (r eps winner a i t) ≤ 1/10 :=
  ValueWitnesses.NeutralFocus.cap_bounds (((R eps winner a).realPath t).property.2 i ())

theorem pulse_binary (eps : ℝ) (winner : Fin 2) (a : ℝ≥0)
    (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    (R eps winner a).pulse t i ∈ ({0,1} : Set ℝ) := by
  rw [physicalGlobal_pulse_eq _ ⟨t,ht⟩ t ⟨ht,le_rfl⟩]
  exact historyPulse_binary _ _ t i

theorem drive_bounds (eps : ℝ) (winner : Fin 2) (a : ℝ≥0)
    (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    100 ≤ actualError (R eps winner a) i t + ∑ j,w eps winner a i j t*x eps winner a j t ∧
    actualError (R eps winner a) i t + ∑ j,w eps winner a i j t*x eps winner a j t ≤ 201 := by
  have hh := ValueWitnesses.NeutralFocus.drive_bounds (u := 100) (by norm_num)
    (pulse_binary eps winner a i ht) (mindValue ((R eps winner a).state t) i)
  norm_num only at hh
  have hd : (R eps winner a).data.drive = ValueWitnesses.NeutralFocus.drive := rfl
  have hu : (R eps winner a).input t i = 100 :=
    congrFun (ValueWitnesses.NeutralFocus.nativeReference_input eps winner a t) i
  simp only [actualError,hd,hu,w,x,sub_add_cancel]
  exact hh

def wd (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i j : Fin 2) (t : ℝ) : ℝ :=
  (1/10000)*ValueWitnesses.NeutralFocus.cap (r eps winner a j t)*
      actualError (R eps winner a) i t +
    (9999/10000)*x eps winner a i t*
      (ValueWitnesses.NeutralFocus.cap (r eps winner a j t)-w eps winner a i j t)

theorem wd_original (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i j : Fin 2) (t : ℝ) :
    assembledDrift (R eps winner a).data ((R eps winner a).input t)
      ((R eps winner a).pulse t) ((R eps winner a).state t) (.inl (i,j)) =
        wd eps winner a i j t := by
  rw [actual_writer_drift]
  norm_num [actualGain,actualPresence,writerFactor,wd,R,
    ValueWitnesses.NeutralFocus.nativeReference,ValueWitnesses.NeutralFocus.mind,
    ValueWitnesses.NeutralFocus.data,
    RationalMind.toInstance,EquationInstance.drift,PageFamily.gain,
    ValueWitnesses.NeutralFocus.presence,Fintype.sum_unique,r,x,w]

theorem w_increment (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i j : Fin 2)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    w eps winner a i j t-w eps winner a i j s = ∫ z in s..t,wd eps winner a i j z := by
  have hh := physicalGlobal_increment (R eps winner a) (.inl (i,j)) rfl hs hst
  simp only [wd_original,show (R eps winner a).driver=0 from rfl,
    ContinuousMap.zero_apply,Pi.zero_apply,sub_self,add_zero] at hh
  exact hh

theorem wd_integrable (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i j : Fin 2)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (wd eps winner a i j) volume s t := by
  simpa only [wd_original] using physicalGlobal_drift_coordinate_integrable
    (R eps winner a) (.inl (i,j)) hs hst

end
end MindFormal.A695LearningValue.Neutral
