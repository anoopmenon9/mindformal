import MindFormal.Example.RetellingSeparation.Primitives
set_option linter.style.header false

/-! S2's complete coefficient table. The rational constructor supplies
only the unchanged primitive fields; the nonlinear drive, presence, gain
and constant signed residue are admitted separately. -/
namespace MindFormal.RetellingSeparation
noncomputable section
open Set
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def data : RationalMind 15 1 Unit Unit Sources where
  horizons := [()]
  rates := [()]
  ν := 10^20
  σ := 1
  g := 1/1000
  β := 1/2
  η := fun _ ↦ 1
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1/10^20
  driveInput := 1
  driveFocus := 1
  residue := fun _ ↦ 0
  presence := fun _ ↦ 1
  delivery := fun _ _ ↦ 10^6
  response := fun _ _ ↦ 1
  gainFloor := 1
  gainWeight := fun _ _ ↦ 0
  gainCap := 1
  sensed := Finset.univ.filter (fun i ↦ i.val < 11)
  primary := {primary}
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 1/100
  outputActivity := 1
  outputValue := fun _ _ ↦ 0
  outputs := fun i ↦ i==acknowledgement || i==original || i==replacement ||
    i==highOne || i==lowOne || i==highTwo || i==lowTwo
  awarenessBar := 1/10
  attentionBar := 2/5
  actionBar := 1/1000
  pause := fun attention ↦ if attention then 1 else 100
  loading := loading
  start := fun _ ↦ 0
  schedule := []

theorem data_admissible : data.Admissible := by
  refine {
    horizons_nodup := by simp [data]
    horizons_complete := by intro t; cases t; simp [data]
    rates_nodup := by simp [data]
    rates_complete := by intro l; cases l; simp [data]
    ν_pos := by norm_num [data]
    σ_pos := by norm_num [data]
    g_pos := by norm_num [data]
    g_lt_one := by norm_num [data]
    β_pos := by norm_num [data]
    β_lt_one := by norm_num [data]
    value_dimension := by norm_num
    η_pos := by intro b; norm_num [data]
    τ_pos := by intro t; norm_num [data]
    τ_distinct := by intros; exact Subsingleton.elim _ _
    rate_pos := by intro l; norm_num [data]
    rate_distinct := by intros; exact Subsingleton.elim _ _
    driveInput_nonneg := by norm_num [data]
    driveFocus_pos := by norm_num [data]
    presence_nonneg := by intro l; norm_num [data]
    delivery_nonneg := by intros; norm_num [data]
    gainFloor_pos := by norm_num [data]
    gainWeight_nonneg := by intros; norm_num [data]
    gainCap_nonneg := by norm_num [data]
    primary_sensed := ?_
    attention_nonneg := by norm_num [data]
    output_nonneg := by norm_num [data]
    awareness_nonneg := by norm_num [data]
    pause_pos := by intro b; cases b <;> norm_num [data]
    activity_noise := ?_
    relation_noise := ?_
    value_noise := ?_
    trace_noise := by intros; simp [data, loading] }
  · intro i hi
    simp only [data, Finset.mem_singleton] at hi
    subst i
    norm_num [data, primary]
  · intro i
    exact ⟨.inr (.inl i), by simp [data, loading]⟩
  · intro i j
    exact ⟨.inl (i,j), by simp [data, loading]⟩
  · intro i t
    exact ⟨0, .inr (.inr i), by simp [data, loading]⟩

def mind (s : ℝ) : EquationInstance 15 1 Unit Unit Sources :=
  { data.toInstance data_admissible s with
    drive := drive
    residue := fun _ ↦ -1
    presence := presence
    gain := gain }

def mind_constant (s : ℝ) : ConstantInstanceNoise (mind s) :=
  ⟨fun c j ↦ s*(loading c j : ℝ), fun _ ↦ rfl⟩

theorem mind_response (s : ℝ) (z : Fin 1 → ℝ) (b : Fin 1) :
    (mind s).response z b = z 0 := by
  simp [mind, RationalMind.toInstance, data]

end
end MindFormal.RetellingSeparation
