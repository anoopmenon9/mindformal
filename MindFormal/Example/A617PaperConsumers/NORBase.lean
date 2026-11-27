import MindFormal.Example.A617PaperConsumers.MovingFunctions
import MindFormal.Run.ConstantAdapter

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.NOR
noncomputable section
open Set

abbrev Coord (N : ℕ) := CoordinateIndex (Fin N) 2 (Fin 2) Unit

def port {N : ℕ} (hN : 5 ≤ N) (b : Fin 2) : Fin N :=
  ⟨if b = 0 then 3 else 4, by split_ifs <;> omega⟩

def loading {N : ℕ} (c j : Coord N) : ℚ :=
  match c with
  | .inr (.inr (.inr _)) => 0
  | _ => if j = c then 1 else 0

def base {N : ℕ} (hN : 5 ≤ N) : RationalMind N 2 (Fin 2) Unit (Coord N) where
  horizons := [0, 1]
  rates := [()]
  ν := 100
  σ := 1
  g := 1 / 10
  β := 99 / 100
  η := fun b ↦ if b = 0 then 1 else 2
  τ := fun t ↦ if t = 0 then 1 else 2
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1
  residue := fun _ ↦ 0
  presence := fun _ ↦ 1
  delivery := fun b i ↦ if i = port hN b then 1 else 0
  response := fun b j ↦ if b = j then 1 else 0
  gainFloor := 1
  gainWeight := fun _ _ ↦ 0
  gainCap := 1
  sensed := Finset.univ
  primary := {port hN 0, port hN 1}
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun _ _ ↦ 0
  outputs := fun i ↦ decide (i.val < 3)
  awarenessBar := 1 / 5
  attentionBar := 1 / 4
  actionBar := 3 / 10
  pause := fun c ↦ if c then 1 / 10 else 1 / 5
  loading := loading
  start := fun _ ↦ 0
  schedule := []

theorem base_admissible {N : ℕ} (hN : 5 ≤ N) : (base hN).Admissible := by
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

def mind {N : ℕ} (hN : 5 ≤ N) (s : ℝ) : EquationInstance N 2 (Fin 2) Unit (Coord N) :=
  {(base hN).toInstance (base_admissible hN) s with
    drive := drive (1 / 10000)
    gain := gain ((1 / 100 : ℝ) / (2 * N ^ 2)) 1
    reads := {((base hN).toInstance (base_admissible hN) s).reads with
      attention := ⟨fun z ↦ score (1 / 10000) z.val,
        (score_regular (1 / 10000)).continuous.comp continuous_subtype_val⟩
      output := ⟨fun z ↦ score (1 / 10000) z.val,
        (score_regular (1 / 10000)).continuous.comp continuous_subtype_val⟩} }

def constant_noise {N : ℕ} (hN : 5 ≤ N) (s : ℝ) : ConstantInstanceNoise (mind hN s) :=
  ⟨fun c j ↦ s * loading c j, fun _ ↦ rfl⟩

end
end MindFormal.A617PaperConsumers.Moving.NOR
