import MindFormal.Example.A617PaperConsumers.FormationFunctions
import MindFormal.Run.ConstantAdapter

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set

abbrev Coord := CoordinateIndex (Fin 6) 2 Unit Unit

def port (b : Fin 2) : Fin 6 := ⟨3 + b.val, by omega⟩

def initialRelation (i j : Fin 6) : ℚ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then - 4
  else if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 0 ∧ j = 2) then - 2
  else 0

def initial (c : Coord) : ℚ := match c with
  | .inl (i, j) => initialRelation i j
  | _ => 0

def loading (c j : Coord) : ℚ :=
  match c with
  | .inr (.inr (.inr _)) => 0
  | _ => if j = c then 1 else 0

def base : RationalMind 6 2 Unit Unit Coord where
  horizons := [()]
  rates := [()]
  ν := 100
  σ := 1
  g := 1 / 10
  β := 99 / 100
  η := fun b ↦ if b = 0 then 1 / 10 ^ 6 else 2 / 10 ^ 6
  τ := fun _ ↦ 1
  rate := fun _ ↦ 10
  driveInput := 1
  driveFocus := 1 / 100
  residue := fun _ ↦ 1 / 1000
  presence := fun _ ↦ 1
  delivery := fun b i ↦ if i = port b then 1 else 0
  response := fun b j ↦ if b = j then 1 else 0
  gainFloor := 1
  gainWeight := fun _ _ ↦ 0
  gainCap := 1
  sensed := {0, 1, 2, 3, 4}
  primary := {port 0, port 1}
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun b _ ↦ if b = 0 then 1 else - 1
  outputs := fun i ↦ decide (i.val < 3)
  awarenessBar := 1 / 20
  attentionBar := 1 / 5
  actionBar := 3 / 20
  pause := fun _ ↦ 1 / 5
  loading := loading
  start := initial
  schedule := []

theorem base_admissible : base.Admissible := by
  refine {
    horizons_nodup := by simp [base]
    horizons_complete := fun t ↦ by cases t; simp [base]
    rates_nodup := by simp [base]
    rates_complete := fun t ↦ by cases t; simp [base]
    ν_pos := by norm_num [base]
    σ_pos := by norm_num [base]
    g_pos := by norm_num [base]
    g_lt_one := by norm_num [base]
    β_pos := by norm_num [base]
    β_lt_one := by norm_num [base]
    value_dimension := by norm_num
    η_pos := fun b ↦ by fin_cases b <;> norm_num [base]
    τ_pos := fun _ ↦ by norm_num [base]
    τ_distinct := fun _ _ _ ↦ Subsingleton.elim _ _
    rate_pos := fun _ ↦ by norm_num [base]
    rate_distinct := fun _ _ _ ↦ Subsingleton.elim _ _
    driveInput_nonneg := by norm_num [base]
    driveFocus_pos := by norm_num [base]
    presence_nonneg := fun _ ↦ by norm_num [base]
    delivery_nonneg := fun b i ↦ by simp only [base]; split_ifs <;> norm_num
    gainFloor_pos := by norm_num [base]
    gainWeight_nonneg := fun _ _ ↦ by norm_num [base]
    gainCap_nonneg := by norm_num [base]
    primary_sensed := by decide
    attention_nonneg := by norm_num [base]
    output_nonneg := by norm_num [base]
    awareness_nonneg := by norm_num [base]
    pause_pos := fun c ↦ by cases c <;> norm_num [base]
    activity_noise := fun i ↦ ⟨.inr (.inl i), by norm_num [base, loading]⟩
    relation_noise := fun i j ↦ ⟨.inl (i, j), by norm_num [base, loading]⟩
    value_noise := fun i t ↦ ⟨0, .inr (.inr (.inl (i, 0, t))), by norm_num [base, loading]⟩
    trace_noise := fun _ _ _ ↦ rfl }

def mind (ε s : ℝ) : EquationInstance 6 2 Unit Unit Coord :=
  {base.toInstance base_admissible s with drive := drive, gain := gain ε}

def constant_noise (ε s : ℝ) : ConstantInstanceNoise (mind ε s) :=
  ⟨fun c j ↦ s * loading c j, fun _ ↦ rfl⟩

end
end MindFormal.A617PaperConsumers.Formation
