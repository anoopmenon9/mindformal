import MindFormal.Example.A630GameLearning.Admission

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695GamesRoles.Feedback
noncomputable section
open Set
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord := A630GameLearning.Source.Coord
abbrev State := A630GameLearning.Source.State
abbrev Sources := A630GameLearning.Source.GroupSources

def data (multiplier : ℕ) : RationalMind 4 2 Unit Unit A630GameLearning.Source.Sources :=
  {A630GameLearning.Source.data with
    delivery := fun b i ↦ (multiplier : ℚ)*A630GameLearning.Source.data.delivery b i}

theorem data_admitted (multiplier : ℕ) : (data multiplier).Admissible := by
  refine {A630GameLearning.Source.data_admitted with delivery_nonneg := ?_}
  intro b i
  exact mul_nonneg (Nat.cast_nonneg _) (A630GameLearning.Source.data_admitted.delivery_nonneg b i)

def groupData (a : Fin 2) (multiplier : ℕ) : RationalMind 4 2 Unit Unit Sources :=
  {data multiplier with loading := (A630GameLearning.Source.groupData a).loading}

theorem groupData_admitted (a : Fin 2) (multiplier : ℕ) :
    (groupData a multiplier).Admissible := by
  refine {A630GameLearning.Source.groupData_admitted a with delivery_nonneg := ?_}
  exact (data_admitted multiplier).delivery_nonneg

def base (a : Fin 2) (multiplier : ℕ) (epsilon : ℝ) :
    EquationInstance 4 2 Unit Unit Sources :=
  A630GameLearning.Source.withFunctions
    ((groupData a multiplier).toInstance (groupData_admitted a multiplier) (epsilon^4))
    (epsilon^2)

theorem base_admitted (a : Fin 2) (multiplier : ℕ) {epsilon : ℝ} (he : 0 < epsilon) :
    InstanceAdmission (base a multiplier epsilon) :=
  A630GameLearning.Source.withFunctions_admitted _
    ((groupData a multiplier).admission (groupData_admitted a multiplier) (pow_pos he 4))
    (sq_pos_of_pos he)

/-- The two preparations share their coefficients and original 56-source
ground. Activity and the matched horizon/trace filters are fast; focal
writing in III is slow. Partner III keeps a positive acquisition dose. Output uses the
admitted activity-first signed-value read; IV and V keep separate clocks. -/
def mind (a : Fin 2) (multiplier : ℕ) (epsilon : ℝ) (he : 0 < epsilon) :
    EquationInstance 4 2 Unit Unit Sources :=
  let I := base a multiplier epsilon
  { I with
    activity := {I.activity with ν := epsilon⁻¹, ν_pos := inv_pos.mpr he}
    τ := fun _ ↦ epsilon
    rate := fun _ ↦ epsilon⁻¹
    η := fun b ↦ (if a=0 then epsilon^2 else 1)*I.η b
    reads := {I.reads with output := (A630GameLearning.Source.mind a epsilon).reads.attention} }

theorem admitted (a : Fin 2) (multiplier : ℕ) {epsilon : ℝ} (he : 0 < epsilon) :
    InstanceAdmission (mind a multiplier epsilon he) := by
  let I := base a multiplier epsilon
  have A := base_admitted a multiplier he
  have R := A630GameLearning.Source.admitted a he
  refine { A with
    regular := {A.regular with}
    horizon_positive := fun _ ↦ he
    horizon_distinct := fun _ _ _ ↦ Subsingleton.elim _ _
    rate_positive := fun _ ↦ inv_pos.mpr he
    rate_distinct := fun _ _ _ ↦ Subsingleton.elim _ _
    learning_positive := by
      intro b
      change 0 < (if a=0 then epsilon^2 else 1)*I.η b
      exact mul_pos (by split_ifs <;> positivity) (A.learning_positive b)
    output_bounded_lipschitz := R.attention_bounded_lipschitz
    output_lipschitz := R.attention_lipschitz
    output_growth := R.attention_growth
    output_activity_monotone := R.attention_activity_monotone
    output_value_monotone := R.attention_value_monotone }

def constantNoise (a : Fin 2) (multiplier : ℕ) (epsilon : ℝ) (he : 0 < epsilon) :
    ConstantInstanceNoise (mind a multiplier epsilon he) :=
  ⟨fun c j ↦ epsilon^4*(groupData a multiplier).loading c j,fun _ ↦ rfl⟩

def forecast (lessAccurate : Bool) : ℝ := if lessAccurate then 3/4 else 1/10

/-- A deterministic acquired relation bank, with the declared forecast
read from its two retained prediction entries. No acquisition outcome or
native output event is included in this preparation. -/
def focalStart (lessAccurate : Bool) : State
  | .inl (i,j) => if i=0 ∧ j=0 then 6*forecast lessAccurate
      else if i=1 ∧ j=1 then 6*(1-forecast lessAccurate) else 0
  | _ => 0

theorem focalStart_physical (lessAccurate : Bool) : PhysicalMindState (focalStart lessAccurate) := by
  constructor <;> intros <;> exact le_rfl

def relationForecast (z : State) : ℝ :=
  max 0 (min 1 (mindRelation z 0 0/(mindRelation z 0 0+mindRelation z 1 1)))

theorem relationForecast_bounds (z : State) : relationForecast z ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem prepared_forecast (lessAccurate : Bool) :
    relationForecast (focalStart lessAccurate) = forecast lessAccurate := by
  cases lessAccurate <;> norm_num [relationForecast,mindRelation,focalStart,forecast]

/-- Only the focal acquired bank changes. The partner preparation is the
same physical state in both arms, including all signed W/v coordinates. -/
def start (partner : PhysicalState 4 2 Unit Unit) (lessAccurate : Bool) (a : Fin 2) : State :=
  if a=0 then focalStart lessAccurate else partner.val

theorem start_physical (partner : PhysicalState 4 2 Unit Unit)
    (lessAccurate : Bool) (a : Fin 2) : PhysicalMindState (start partner lessAccurate a) := by
  unfold start
  split_ifs
  · exact focalStart_physical lessAccurate
  · exact partner.property

theorem same_partner (partner : PhysicalState 4 2 Unit Unit) :
    start partner true 1 = start partner false 1 := by
  simp [start]

theorem original_source_count : Fintype.card Sources = 56 :=
  A630GameLearning.Source.original_source_count

theorem positive_unequal_rates (a : Fin 2) (multiplier : ℕ) {epsilon : ℝ} (he : 0 < epsilon) :
    0 < (mind a multiplier epsilon he).η 0 ∧
      (mind a multiplier epsilon he).η 0 < (mind a multiplier epsilon he).η 1 := by
  by_cases ha : a=0 <;>
    norm_num [mind,base,A630GameLearning.Source.withFunctions,
      RationalMind.toInstance,groupData,data,A630GameLearning.Source.data,ha]
  constructor <;> nlinarith [sq_pos_of_pos he]

theorem moving_gain {epsilon : ℝ} (he : 0 < epsilon) (a : Fin 2) (multiplier : ℕ) :
    (mind a multiplier epsilon he).gain 0 < (mind a multiplier epsilon he).gain (fun _ _ ↦ 1) :=
  A630GameLearning.Source.gain_nonconstant (sq_pos_of_pos he)

end
end MindFormal.A695GamesRoles.Feedback
