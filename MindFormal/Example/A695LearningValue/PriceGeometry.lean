import MindFormal.Example.A695LearningValue.PricePrimitives
import MindFormal.Tools.A695LearningValue.PriceRows
import MindFormal.Run.NativeHeldFocus

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Price
noncomputable section
open Set Filter
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

def activeContent (priced : Bool) (i : Fin 7) : Prop :=
  i=0 ∨ i=1 ∨ (priced=true ∧ i=4)

def groupSize (priced : Bool) : ℕ := if priced then 3 else 2

def limitingRow (priced : Bool) (i j : Fin 7) : ℝ :=
  if activeContent priced j then
    if activeContent priced i then PriceRows.equilibrium (groupSize priced)
    else if i=2 ∨ i=3 then
      (if (i=2 ∧ j=0) ∨ (i=3 ∧ j=1) then 1/10 else 0)-
        1/(10*groupSize priced)
    else 0
  else 0

def rows (priced : Bool) (t : ℝ) (i j : Fin 7) : ℝ :=
  if activeContent priced j then
    if activeContent priced i then
      if priced then PriceRows.active (fun _ : Fin 3 ↦ 0)
        (if j=0 then 0 else if j=1 then 1 else 2) t
      else PriceRows.active (fun _ : Fin 2 ↦ 0) (if j=0 then 0 else 1) t
    else if i=2 ∨ i=3 then
      if priced then PriceRows.inactive (if i=2 then (0 : Fin 3) else 1)
        (if j=0 then 0 else if j=1 then 1 else 2) t
      else PriceRows.inactive (if i=2 then (0 : Fin 2) else 1)
        (if j=0 then 0 else 1) t
    else 0
  else 0

theorem rows_limit (priced : Bool) : Tendsto (rows priced) atTop (𝓝 (limitingRow priced)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  cases priced <;> fin_cases i <;> fin_cases j
  all_goals
    norm_num [rows,limitingRow,activeContent,groupSize]
  all_goals solve
    | exact PriceRows.active_limit _ _
    | exact tendsto_const_nhds
    | convert PriceRows.inactive_limit (d := 2) (by norm_num) (0 : Fin 2) (0 : Fin 2)
        using 1 <;> norm_num
    | convert PriceRows.inactive_limit (d := 2) (by norm_num) (0 : Fin 2) (1 : Fin 2)
        using 1 <;> norm_num
    | convert PriceRows.inactive_limit (d := 2) (by norm_num) (1 : Fin 2) (0 : Fin 2)
        using 1 <;> norm_num
    | convert PriceRows.inactive_limit (d := 2) (by norm_num) (1 : Fin 2) (1 : Fin 2)
        using 1 <;> norm_num
    | convert PriceRows.inactive_limit (d := 3) (by norm_num) (0 : Fin 3) (0 : Fin 3)
        using 1 <;> norm_num
    | convert PriceRows.inactive_limit (d := 3) (by norm_num) (0 : Fin 3) (1 : Fin 3)
        using 1 <;> norm_num
    | convert PriceRows.inactive_limit (d := 3) (by norm_num) (0 : Fin 3) (2 : Fin 3)
        using 1 <;> norm_num
    | convert PriceRows.inactive_limit (d := 3) (by norm_num) (1 : Fin 3) (0 : Fin 3)
        using 1 <;> norm_num
    | convert PriceRows.inactive_limit (d := 3) (by norm_num) (1 : Fin 3) (1 : Fin 3)
        using 1 <;> norm_num
    | convert PriceRows.inactive_limit (d := 3) (by norm_num) (1 : Fin 3) (2 : Fin 3)
        using 1; norm_num

def queryActivity (information : Bool) (view : Fin 2) (i : Fin 7) : ℝ :=
  if information then 0 else if i=f view then 1/5 else 0

def queryInput (information priced : Bool) (view : Fin 2) (i : Fin 7) : ℝ :=
  if information then
    if priced ∧ i=hub then (if view=0 then 1 else 1/10) else 0
  else if i=f view then 1/100 else 0

def center (information priced : Bool) (view : Fin 2) : State
  | .inl (i,j) => if information then 0 else limitingRow priced i j
  | .inr (.inl i) => queryActivity information view i
  | _ => 0

def concept (i : Fin 3) : Fin 7 := if i=0 then fine 0 else if i=1 then fine 1 else hub

def target (information : Bool) (u : Fin 7 → ℝ) (s : State) (i : Fin 7) : ℝ :=
  normalizedTarget (drift information).activity.σ (drift information).activity.g
    (assembledInputs (drift information) u (heldMode none) s) i

theorem query_nonnegative (information priced : Bool) (view : Fin 2) :
    0 ≤ queryInput information priced view := by
  intro i
  unfold queryInput
  split_ifs <;> norm_num

theorem query_bound (information priced : Bool) (view : Fin 2) :
    ‖queryInput information priced view‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  unfold queryInput
  split_ifs <;> norm_num

theorem center_physical (information priced : Bool) (view : Fin 2) :
    PhysicalMindState (center information priced view) := by
  constructor
  · intro i
    simp only [mindActivity,center,queryActivity]
    split_ifs <;> norm_num
  · intro i l
    simp [mindTrace,center]

theorem reference_group_targets (priced : Bool) (view : Fin 2) :
    (∀ i : Fin 2, target false (queryInput false priced view) (center false priced view)
      (fine i) = if priced then 0 else if i=view then 263/200400 else 0) ∧
    target false (queryInput false priced view) (center false priced view) hub =
      if priced then 461/2800 else 0 := by
  cases priced <;> fin_cases view <;> constructor
  all_goals first | intro i; fin_cases i | skip
  all_goals norm_num [target,queryInput,center,limitingRow,activeContent,groupSize,
    PriceRows.equilibrium,queryActivity,f,fine,hub,heldMode,drift,canonicalPresenceData,
    EquationInstance.drift,mind,withDrive,RationalMind.toInstance,data,assembledInputs,
    rawInput,mindActivity,mindRelation,mindTrace,mindValue,drive,Concept.valueMass,
    Saturation.magnitude,Saturation.ratio,normalizedTarget,pool,positivePartTransform,
    oneContentDriftData,
    Fin.sum_univ_succ]

theorem reference_information_targets (priced : Bool) (view : Fin 2) :
    (∀ i : Fin 2, target true (queryInput true priced view) (center true priced view)
      (fine i)=0) ∧
    target true (queryInput true priced view) (center true priced view) hub =
      if priced ∧ view=0 then 2/5 else 0 := by
  cases priced <;> fin_cases view <;> constructor
  all_goals first | intro i; fin_cases i | skip
  all_goals norm_num [target,queryInput,center,queryActivity,f,fine,hub,heldMode,
    drift,canonicalPresenceData,EquationInstance.drift,mind,withDrive,
    RationalMind.toInstance,data,informationData,assembledInputs,rawInput,
    mindActivity,mindRelation,mindTrace,mindValue,drive,Concept.valueMass,
    Saturation.magnitude,Saturation.ratio,normalizedTarget,pool,positivePartTransform,
    oneContentDriftData,
    Fin.sum_univ_succ]

end
end MindFormal.A695LearningValue.Price
