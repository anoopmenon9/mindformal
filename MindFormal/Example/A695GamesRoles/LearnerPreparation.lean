import MindFormal.Example.A695GamesRoles.LearnerPrimitives
import MindFormal.Tools.A695GamesRoles.RetainedEligibility

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set
attribute [local instance] Classical.decEq Classical.propDecidable

def forecast (lessAccurate : Bool) : ℝ := if lessAccurate then 3/4 else 1/10

def acquired (lessAccurate : Bool) : Fin 7 → Fin 7 → ℝ := fun i j ↦
  if i=2 ∧ j=4 then 20*forecast lessAccurate
  else if i=3 ∧ j=4 then 20*(1-forecast lessAccurate)
  else if i=0 ∧ j=2 then 80
  else if i=0 ∧ j=3 then -40
  else if i=1 ∧ (j=2 ∨ j=3) then 20 else 0

def predictionStart (lessAccurate : Bool) : Fin 7 → ℝ := fun i ↦
  if i=2 then forecast lessAccurate/10-1/10000000000
  else if i=3 then (1-forecast lessAccurate)/10-1/10000000000
  else if i=4 then 1/2 else 0

/-- The signed policy links are fixed in both arms. Only the acquired
prediction links and their calibrated positive prediction preparation
change. The two action activities start equally below their action bar. -/
def focalStart (lessAccurate : Bool) : State
  | .inl (i,j) => acquired lessAccurate i j
  | .inr (.inl i) => predictionStart lessAccurate i
  | _ => 0

def partnerStart : State
  | .inr (.inl i) => if i=0 ∨ i=1 then 1/10 else 0
  | .inr (.inr (.inl (i,b,_))) => if b=0 then
      (if i=0 then 3 else if i=1 then 4 else 0) else 0
  | .inr (.inr (.inr (i,_))) => if i=0 then 1/6 else 0
  | _ => 0

theorem focalStart_physical (arm : Bool) : PhysicalMindState (focalStart arm) := by
  constructor
  · intro i
    cases arm <;> fin_cases i <;> norm_num [mindActivity,focalStart,predictionStart,forecast]
  · intro i l
    exact le_rfl

theorem partnerStart_physical : PhysicalMindState partnerStart := by
  constructor
  · intro i
    change 0 ≤ if i=0 ∨ i=1 then (1/10:ℝ) else 0
    split_ifs <;> norm_num
  · intro i l
    change 0 ≤ if i=0 then (1/6:ℝ) else 0
    split_ifs <;> norm_num

def start (arm : Bool) (a : Fin 2) : State := if a=0 then focalStart arm else partnerStart

theorem start_physical (arm : Bool) (a : Fin 2) : PhysicalMindState (start arm a) := by
  unfold start
  split_ifs
  · exact focalStart_physical arm
  · exact partnerStart_physical

def relationForecast (z : State) : ℝ :=
  max 0 (min 1 (mindRelation z 2 4/(mindRelation z 2 4+mindRelation z 3 4)))

def activityForecast (z : State) : ℝ :=
  (mindActivity z 2+1/10000000000)/(mindActivity z 2+mindActivity z 3+2/10000000000)

theorem prepared_forecast (arm : Bool) :
    relationForecast (focalStart arm)=forecast arm ∧
      activityForecast (focalStart arm)=forecast arm := by
  cases arm <;>
    norm_num [relationForecast,activityForecast,mindRelation,mindActivity,focalStart,
      acquired,predictionStart,forecast]

theorem prepared_policy (arm : Bool) :
    (mindRelation (focalStart arm) 0 2,mindRelation (focalStart arm) 0 3,
      mindRelation (focalStart arm) 1 2,mindRelation (focalStart arm) 1 3)=
        ((80:ℝ),-40,20,20) ∧
      mindActivity (focalStart arm) 0=mindActivity (focalStart arm) 1 := by
  norm_num [mindRelation,mindActivity,focalStart,acquired,predictionStart]

theorem same_partner : start true 1=start false 1 := by simp [start]

theorem partner_contrast :
    (mindValue partnerStart 0 0 ()-mindValue partnerStart 0 1 ())-
      (mindValue partnerStart 1 0 ()-mindValue partnerStart 1 1 ()) = -1 := by
  norm_num [mindValue,partnerStart]

theorem start_activity_bound (arm : Bool) (a : Fin 2) (i : Fin 7) :
    mindActivity (start arm a) i ≤ 1/2 := by
  by_cases ha : a=0 <;> cases arm <;> fin_cases i <;>
    norm_num [start,ha,mindActivity,focalStart,partnerStart,predictionStart,forecast]

theorem start_trace_bound (arm : Bool) (a : Fin 2) (i : Fin 7) (l : Unit) :
    mindTrace (start arm a) i l ≤ 1/6 := by
  by_cases ha : a=0 <;> fin_cases i <;>
    norm_num [start,ha,mindTrace,focalStart,partnerStart]

theorem start_relation_bound (arm : Bool) (a : Fin 2) (i j : Fin 7) :
    |mindRelation (start arm a) i j| ≤ 80 := by
  by_cases ha : a=0
  · cases arm <;> simp only [start,ha,ite_true,mindRelation,focalStart,acquired]
    all_goals split_ifs <;> norm_num [forecast]
  · simp [start,ha,mindRelation,partnerStart]

theorem partner_retained_value (i : Fin 7) (b : Fin 2) :
    mindValue partnerStart i b ()=RetainedEligibility.retainedValue 3 i b := by
  fin_cases i <;> fin_cases b <;> norm_num [mindValue,partnerStart,RetainedEligibility.retainedValue]

theorem partner_retained_trace (i : Fin 7) :
    mindTrace partnerStart i ()=RetainedEligibility.eligibility i := by
  fin_cases i <;> norm_num [mindTrace,partnerStart,RetainedEligibility.eligibility]

end
end MindFormal.A695GamesRoles.Learner
