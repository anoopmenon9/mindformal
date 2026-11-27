import MindFormal.Example.A617PaperConsumers.MovingFunctions
import MindFormal.Run.ConstantAdapter

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.AcquiredBank
noncomputable section
open Set

abbrev Coord := CoordinateIndex (Fin 32) 2 (Fin 2) Unit

def m : ℝ := 1 / 10 ^ 20
def ε : ℝ := 1 / 10 ^ 50

theorem m_pos : 0 < m := by norm_num [m]
theorem ε_pos : 0 < ε := by norm_num [ε]

def port (b : Fin 2) : Fin 32 := ⟨30 + b.val, by omega⟩

def loading (c j : Coord) : ℚ :=
  match c with
  | .inr (.inr (.inr _)) => 0
  | _ => if j = c then 1 else 0

def base : RationalMind 32 2 (Fin 2) Unit Coord where
  horizons := [0, 1]
  rates := [()]
  ν := 10 ^ 100
  σ := 1
  g := 4 / 10 ^ 22
  β := 1 / 2
  η := fun b ↦ if b = 0 then 1 else 2
  τ := fun t ↦ if t = 0 then 1 else 2
  rate := fun _ ↦ 10 ^ 30
  driveInput := 1
  driveFocus := 1
  residue := fun _ ↦ 0
  presence := fun _ ↦ 1
  delivery := fun b i ↦ if i = port b then 1 else 0
  response := fun b j ↦ if b = j then 1 else 0
  gainFloor := 1
  gainWeight := fun _ _ ↦ 0
  gainCap := 1
  sensed := Finset.univ
  primary := {port 0, port 1}
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun _ _ ↦ 0
  outputs := fun i ↦ decide (i.val < 6)
  awarenessBar := 1 / 10 ^ 23
  attentionBar := 1 / 10
  actionBar := 2 / 10 ^ 23
  pause := fun c ↦ if c then 1 / 10 else 1 / 10
  loading := loading
  start := fun _ ↦ 0
  schedule := []

theorem base_admissible : base.Admissible := by
  refine {
    horizons_nodup := by simp [base]
    horizons_complete := fun t ↦ by fin_cases t <;> simp [base]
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
    τ_pos := fun t ↦ by fin_cases t <;> norm_num [base]
    τ_distinct := fun t t' ↦ by fin_cases t <;> fin_cases t' <;> norm_num [base]
    rate_pos := fun _ ↦ by norm_num [base]
    rate_distinct := fun _ _ _ ↦ Subsingleton.elim _ _
    driveInput_nonneg := by norm_num [base]
    driveFocus_pos := by norm_num [base]
    presence_nonneg := fun _ ↦ by norm_num [base]
    delivery_nonneg := fun b i ↦ by simp only [base]; split_ifs <;> norm_num
    gainFloor_pos := by norm_num [base]
    gainWeight_nonneg := fun _ _ ↦ by norm_num [base]
    gainCap_nonneg := by norm_num [base]
    primary_sensed := fun _ _ ↦ Finset.mem_univ _
    attention_nonneg := by norm_num [base]
    output_nonneg := by norm_num [base]
    awareness_nonneg := by norm_num [base]
    pause_pos := fun c ↦ by cases c <;> norm_num [base]
    activity_noise := fun i ↦ ⟨.inr (.inl i), by norm_num [base, loading]⟩
    relation_noise := fun i j ↦ ⟨.inl (i, j), by norm_num [base, loading]⟩
    value_noise := fun i t ↦ ⟨0, .inr (.inr (.inl (i, 0, t))), by norm_num [base, loading]⟩
    trace_noise := fun _ _ _ ↦ rfl }

def mind (s : ℝ) : EquationInstance 32 2 (Fin 2) Unit Coord :=
  {base.toInstance base_admissible s with
    drive := drive ε
    gain := gain m ε
    reads := {(base.toInstance base_admissible s).reads with
      attention := ⟨fun z ↦ score ε z.val,
        (score_regular ε).continuous.comp continuous_subtype_val⟩
      output := ⟨fun z ↦ score ε z.val,
        (score_regular ε).continuous.comp continuous_subtype_val⟩} }

def constant_noise (s : ℝ) : ConstantInstanceNoise (mind s) :=
  ⟨fun c j ↦ s * loading c j, fun _ ↦ rfl⟩

end
end MindFormal.A617PaperConsumers.Moving.AcquiredBank
