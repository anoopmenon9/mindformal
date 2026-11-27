import MindFormal.Example.TaskPreparations.Admission
import MindFormal.Run.StateAdapter
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

/-! MT18.1--MT18.6: all entering banks, traces, activities, output masks and
primitive parameters, in the original rational-data language. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set
open scoped NNReal BigOperators

def tinyQ : ℚ := 1 / 10 ^ (80 : ℕ)

theorem tinyQ_cast : (tinyQ : ℝ) = tiny := by norm_num [tinyQ, tiny]

abbrev Coord (N : ℕ) := CoordinateIndex (Fin N) 2 Unit Unit

def plus (core : ℕ) : Fin (core + 2) := ⟨core, by omega⟩
def minus (core : ℕ) : Fin (core + 2) := ⟨core + 1, by omega⟩

/-- Only the two extra ports are primary. Every core and primary port is sensed. -/
def data (core : ℕ) (W : Fin (core + 2) → Fin (core + 2) → ℚ)
    (v : Fin (core + 2) → Fin 2 → ℚ) (x r : Fin (core + 2) → ℚ)
    (rewardRate costRate bar pause : ℚ) (outputs : Fin (core + 2) → Bool) :
    RationalMind (core + 2) 2 Unit Unit (Coord (core + 2)) where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 10
  g := 1 / 100
  β := 1 / 2
  η := fun b ↦ if b = 0 then rewardRate else costRate
  τ := fun _ ↦ 1
  rate := fun _ ↦ tinyQ
  driveInput := 1
  driveFocus := tinyQ
  residue := fun _ ↦ tinyQ
  presence := fun _ ↦ 1
  delivery := fun b i ↦ if i = (if b = 0 then plus core else minus core) then 1 / tinyQ else 0
  response := fun b c ↦ if b = c then 1 else 0
  gainFloor := tinyQ
  gainWeight := fun _ _ ↦ tinyQ
  gainCap := 1
  sensed := Finset.univ
  primary := {plus core, minus core}
  attentionActivity := 1
  attentionValue := fun b _ ↦ if b = 0 then tinyQ else -tinyQ
  outputActivity := 1
  outputValue := fun b _ ↦ if b = 0 then 1 else -1
  outputs := outputs
  awarenessBar := 3 / 25
  attentionBar := 0
  actionBar := bar
  pause := fun c ↦ if c then 1 / 4 else pause
  loading := fun c j ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => if j = c then 1 else 0
  start := fun c ↦ match c with
    | .inl (i,j) => W i j
    | .inr (.inl i) => x i
    | .inr (.inr (.inl (i,b,_))) => v i b
    | .inr (.inr (.inr (i,_))) => r i
  schedule := []

/-- Admission signs and independent positive nontrace noise are derived for
every such finite primitive table, before any run is constructed. -/
theorem data_admissible (core : ℕ) (W : Fin (core + 2) → Fin (core + 2) → ℚ)
    (v : Fin (core + 2) → Fin 2 → ℚ) (x r : Fin (core + 2) → ℚ)
    (rewardRate costRate bar pause : ℚ) (outputs : Fin (core + 2) → Bool)
    (hr : 0 < rewardRate) (hc : 0 < costRate) (hp : 0 < pause) :
    (data core W v x r rewardRate costRate bar pause outputs).Admissible := by
  refine {
    horizons_nodup := by simp [data]
    horizons_complete := by simp [data]
    rates_nodup := by simp [data]
    rates_complete := by simp [data]
    ν_pos := by norm_num [data]
    σ_pos := by norm_num [data]
    g_pos := by norm_num [data]
    g_lt_one := by norm_num [data]
    β_pos := by norm_num [data]
    β_lt_one := by norm_num [data]
    value_dimension := by norm_num
    η_pos := ?_
    τ_pos := by norm_num [data]
    τ_distinct := fun _ _ _ ↦ Subsingleton.elim _ _
    rate_pos := by norm_num [data, tinyQ]
    rate_distinct := fun _ _ _ ↦ Subsingleton.elim _ _
    driveInput_nonneg := by norm_num [data]
    driveFocus_pos := by norm_num [data, tinyQ]
    presence_nonneg := by norm_num [data]
    delivery_nonneg := ?_
    gainFloor_pos := by norm_num [data, tinyQ]
    gainWeight_nonneg := by norm_num [data, tinyQ]
    gainCap_nonneg := by norm_num [data]
    primary_sensed := by simp [data]
    attention_nonneg := by norm_num [data]
    output_nonneg := by norm_num [data]
    awareness_nonneg := by norm_num [data]
    pause_pos := ?_
    activity_noise := ?_
    relation_noise := ?_
    value_noise := ?_
    trace_noise := by simp [data] }
  · intro b; dsimp [data]; split_ifs <;> assumption
  · intro b i; dsimp [data]; split_ifs <;> norm_num [tinyQ]
  · intro c; cases c <;> simp [data, hp]
  · intro i; exact ⟨.inr (.inl i), by simp [data]⟩
  · intro i j; exact ⟨.inl (i,j), by simp [data]⟩
  · intro i t; exact ⟨0, .inr (.inr (.inl (i,0,t))), by simp [data]⟩

/-- The exact declared entering state. Nonnegative x/r are primitive starts;
relations and the signed value bank have no imposed sign restriction. -/
def prepared {N : ℕ} (W : Fin N → Fin N → ℚ) (v : Fin N → Fin 2 → ℚ)
    (x r : Fin N → ℚ) (hx : ∀ i, 0 ≤ x i) (hr : ∀ i, 0 ≤ r i) :
    PhysicalState N 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl (i,j) => W i j
    | .inr (.inl i) => x i
    | .inr (.inr (.inl (i,b,_))) => v i b
    | .inr (.inr (.inr (i,_))) => r i,
   ⟨fun i ↦ by change (0 : ℝ) ≤ (x i : ℝ); exact_mod_cast hx i,
     fun i _ ↦ by change (0 : ℝ) ≤ (r i : ℝ); exact_mod_cast hr i⟩⟩

/-- 19.54's entire balanced acquired matrix, including the compensating row. -/
def checkingLinks (strength : ℚ) (i j : Fin 8) : ℚ :=
  if i = 3 ∧ j = 0 then 200 else if i = 5 ∧ j = 0 then -200 else
  if i = 2 ∧ j = 1 then 100 * strength else if i = 5 ∧ j = 1 then -100 * strength else
  if i = 4 ∧ j = 2 then 100 else if i = 3 ∧ j = 2 then -100 else 0

def checkingStart : Fin 8 → ℚ := ![1/10,0,0,0,0,1/5,0,0]
def checkingTrace : Fin 8 → ℚ := ![0,1,0,0,0,0,0,0]
def checkingInput (χ : ℚ) : Fin 8 → ℚ :=
  ![11,100*χ+1,1,3,7,67-100*χ,tinyQ,tinyQ/2]
def checkingData (strength : ℚ) :=
  data 6 (checkingLinks strength) 0 checkingStart checkingTrace tinyQ (2*tinyQ)
    (4/25) 20 (fun i ↦ i == 3 || i == 4)

theorem checking_admissible (strength : ℚ) : (checkingData strength).Admissible := by
  apply data_admissible <;> norm_num [tinyQ]

/-- 19.55's separate rates and retained state. Indices follow the declared
output priority: foil 0, trained 1, background 2, then the primary ports. -/
def learnerStart : Fin 5 → ℚ := ![0,9/10,1/5,0,0]
def learnerTrace : Fin 5 → ℚ := ![0,1,0,0,0]
def learnerValues (i : Fin 5) (b : Fin 2) : ℚ := if i = 0 ∧ b = 0 then 9/20 else 0
def learnerInput : Fin 5 → ℚ := ![31,16,43,tinyQ,tinyQ/10]
def learnerData (speed : ℚ) :=
  data 3 0 learnerValues learnerStart learnerTrace (2*speed) speed (1/5) 1
    (fun i ↦ i == 0 || i == 1)

theorem learner_admissible (speed : ℚ) (hs : 0 < speed) : (learnerData speed).Admissible := by
  apply data_admissible
  · positivity
  · exact hs
  · norm_num

/-- 19.56's ten-port acquired matrix, with both features and every competitor. -/
def designLinks (i j : Fin 10) : ℚ :=
  if i = 4 ∧ j = 0 then 200 else if i = 7 ∧ j = 0 then -200 else
  if i = 3 ∧ (j = 1 ∨ j = 2) then 75 else
  if i = 7 ∧ (j = 1 ∨ j = 2) then -75 else
  if i = 6 ∧ j = 3 then 100 else if i = 4 ∧ j = 3 then -100 else 0
def designStart : Fin 10 → ℚ := ![1/10,0,0,0,0,0,0,1/5,0,0]
def designTrace : Fin 10 → ℚ := ![0,1,0,0,0,0,0,0,0,0]
def designInput : Fin 10 → ℚ := ![11,11,11,1,3,4,7,42,tinyQ,tinyQ/2]
def designData (bar : ℚ) :=
  data 8 designLinks 0 designStart designTrace tinyQ (2*tinyQ) bar 20
    (fun i ↦ i == 4 || i == 5 || i == 6)

theorem design_admissible (bar : ℚ) : (designData bar).Admissible := by
  apply data_admissible <;> norm_num [tinyQ]

/-- 19.57 in priority order: signal 0, absent 1, present 2, background 3.
This reindexes the printed core vector to preserve the explicit output priority. -/
def detectionLinks (strength : ℚ) (i j : Fin 6) : ℚ :=
  if i = 2 ∧ j = 0 then 100 * strength else
  if i = 1 ∧ j = 0 then -100 * strength else 0
def detectionStart : Fin 6 → ℚ := ![0,0,0,1/2,0,0]
def detectionTrace : Fin 6 → ℚ := ![1,0,0,0,0,0]
def detectionInput (μ : ℝ) : Fin 6 → ℝ := ![100*μ+1,16,6,67-100*μ,tiny,tiny/2]
def detectionData (strength : ℚ) :=
  data 4 (detectionLinks strength) 0 detectionStart detectionTrace tinyQ (2*tinyQ)
    (9/100) 20 (fun i ↦ i == 2 || i == 1)

theorem detection_admissible (strength : ℚ) : (detectionData strength).Admissible := by
  apply data_admissible <;> norm_num [tinyQ]

end
end MindFormal.TaskPreparations
