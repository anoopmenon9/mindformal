import MindFormal.Example.A695LearningValue.PriceMargins
import MindFormal.Example.A695LearningValue.PriceSlow
import MindFormal.Tools.A695LearningValue.SmoothControls

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Price
noncomputable section
open Set MeasureTheory AccessibleOutcome
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def pulseLength : ℝ := Real.log (9/7)
def pulseLevel (t : ℝ) : ℝ := (9/10)*(1-Real.exp (-t))
def otherMass (priced : Bool) : ℝ := if priced then 53/120 else 227/940
def activeWeight (priced : Bool) : ℝ := if priced then 3/16 else 9/47

def pulseInput (information priced : Bool) (view : Fin 2) (z : ℝ) (i : Fin 7) : ℝ :=
  if information then 0 else if i=f view then
    (397/3)*(1/100+otherMass priced*z)-activeWeight priced*z else 0

def pulseState (information priced : Bool) (view : Fin 2) (v : Fin 2 → ℝ)
    (r : Fin 7 → ℝ) (t : ℝ) : State
  | .inl (i,j) => if information then 0 else limitingRow priced i j
  | .inr (.inl i) => if information then 0 else if i=f view then pulseLevel t else 0
  | .inr (.inr (.inl (i,b,_))) => if i=hub then v b else 0
  | .inr (.inr (.inr (i,_))) => expConv 1 (r i)
      (fun t ↦ if information then 0 else if i=f view then pulseLevel t else 0) t

theorem pulseLength_positive : 0 < pulseLength := Real.log_pos (by norm_num)

theorem pulseLevel_initial : pulseLevel 0=0 := by simp [pulseLevel]

theorem pulseLevel_final : pulseLevel pulseLength=1/5 := by
  unfold pulseLevel pulseLength
  rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<9/7)]
  norm_num

theorem pulseLevel_bounds {t : ℝ} (ht : t ∈ Icc 0 pulseLength) :
    pulseLevel t ∈ Icc (0:ℝ) (1/5) := by
  have h0 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
  have h1 : pulseLevel t ≤ pulseLevel pulseLength := by
    unfold pulseLevel
    have he : Real.exp (-pulseLength) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith [ht.2])
    linarith
  exact ⟨by unfold pulseLevel; linarith,by rwa [pulseLevel_final] at h1⟩

theorem pulseInput_bounds (information priced : Bool) (view : Fin 2)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) (1 / 5)) (i : Fin 7) :
    pulseInput information priced view z i ∈ Icc (0:ℝ) 20 := by
  cases information <;> cases priced
  all_goals unfold pulseInput otherMass activeWeight
  all_goals split_ifs <;> constructor <;> nlinarith [hz.1,hz.2]

theorem pulse_transformed (information priced : Bool) (view : Fin 2)
    (v : Fin 2 → ℝ) (r : Fin 7 → ℝ) {t : ℝ} (ht : t ∈ Icc 0 pulseLength)
    (i : Fin 7) :
    assembledInputs (drift information) (pulseInput information priced view (pulseLevel t))
      (heldMode none) (pulseState information priced view v r t) i =
      if information then 0 else if i=f view then
        (397/3)*(1/100+otherMass priced*pulseLevel t)
      else if activeContent priced i then activeWeight priced*pulseLevel t
      else if i=fine view then (if priced then 1/15 else 1/20)*pulseLevel t else 0 := by
  have hz := pulseLevel_bounds ht
  have hfeature : f view ≠ hub := by fin_cases view <;> decide
  cases information <;> cases priced <;> fin_cases view <;> fin_cases i
  all_goals norm_num [assembledInputs,rawInput,drift,canonicalPresenceData,mind,withDrive,
    RationalMind.toInstance,EquationInstance.drift,data,informationData,positivePartTransform,
    oneContentDriftData,pulseInput,pulseState,limitingRow,activeContent,groupSize,
    PriceRows.equilibrium,otherMass,activeWeight,f,fine,hub,heldMode,mindActivity,mindRelation,
    mindValue,mindTrace,drive,Concept.valueMass,Saturation.magnitude,Saturation.ratio,
    Fin.sum_univ_succ]
  all_goals nlinarith [hz.1]

theorem pulse_pool (information priced : Bool) (view : Fin 2)
    (v : Fin 2 → ℝ) (r : Fin 7 → ℝ) {t : ℝ} (ht : t ∈ Icc 0 pulseLength) :
    pool (drift information).activity.σ
      (assembledInputs (drift information) (pulseInput information priced view (pulseLevel t))
        (heldMode none) (pulseState information priced view v r t)) =
      if information then 1 else (400/3)*(1/100+otherMass priced*pulseLevel t) := by
  unfold pool
  simp_rw [pulse_transformed information priced view v r ht]
  cases information <;> cases priced <;> fin_cases view
  all_goals norm_num [drift,canonicalPresenceData,mind,withDrive,RationalMind.toInstance,
    EquationInstance.drift,data,informationData,f,fine,hub,activeContent,activeWeight,
    otherMass,Fin.sum_univ_succ] <;> ring

theorem pulse_targets (information priced : Bool) (view : Fin 2)
    (v : Fin 2 → ℝ) (r : Fin 7 → ℝ) {t : ℝ} (ht : t ∈ Icc 0 pulseLength)
    (i : Fin 7) :
    target information (pulseInput information priced view (pulseLevel t))
      (pulseState information priced view v r t) i =
      if information then 0 else if i=f view then 9/10 else 0 := by
  have hz := pulseLevel_bounds ht
  have hd0 : 0 < 1/100+(227/940)*pulseLevel t := by nlinarith [hz.1]
  have hd1 : 0 < 1/100+(53/120)*pulseLevel t := by nlinarith [hz.1]
  have hratio (B : ℝ) (hB : 0 < B) : (397/3*B)/(400/3*B)=(397/400:ℝ) := by
    field_simp [hB.ne']
  unfold target normalizedTarget
  rw [pulse_pool information priced view v r ht,pulse_transformed information priced view v r ht]
  cases information <;> cases priced <;> fin_cases view <;> fin_cases i
  all_goals norm_num [drift,canonicalPresenceData,mind,withDrive,RationalMind.toInstance,
    EquationInstance.drift,data,informationData,f,fine,hub,activeContent,activeWeight,otherMass]
  all_goals first
    | apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [hz.1]
    | rw [hratio _ hd0]; norm_num
    | rw [hratio _ hd1]; norm_num

end
end MindFormal.A695LearningValue.Price
