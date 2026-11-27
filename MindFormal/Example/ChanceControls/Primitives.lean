import MindFormal.Equations.RationalMind
import MindFormal.Run.OwnBox
import MindFormal.Tools.ChanceControls.Arithmetic
set_option linter.style.header false

/-! One attribute family. The first two contents are position-following
response commands; the other six are two directed sector contrasts, a withheld prompt,
benefit, cost and numerals. Only the contrast-to-sector-response entering
link is nonzero. Every required scalar has positive original noise. -/
namespace MindFormal.ChanceControls.Native
noncomputable section
open Set
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Content := Fin 8
abbrev Coord := CoordinateIndex Content 2 Unit Unit
abbrev Preparation := Fin 4

def smallQ : ℚ := 1 / 10^100
def small : ℝ := (smallQ : ℝ)
def allowance : ℝ := 1 / 10^30
def radiusW : ℝ := 1 / 10^16
def horizon : ℝ≥0 := 5000001
def coefficientBound : ℝ := 100*small
def chiQ : Preparation → ℚ := ![1/2, 1/10, 1/2, 0]
def chi (z : Preparation) : ℝ := (chiQ z : ℝ)
def labels (z : Preparation) : Bool := decide (2 ≤ z.val)

theorem small_pos : 0 < small := by norm_num [small, smallQ]
theorem small_lt : small < 1 / 10^20 := by norm_num [small, smallQ]
theorem chi_bounds (z : Preparation) : 0 ≤ chi z ∧ chi z ≤ 1/2 := by
  fin_cases z <;> norm_num [chi, chiQ]

def loading (c j : Coord) : ℚ :=
  match c with
  | .inr (.inr (.inr _)) => 0
  | _ => if j=c then 1 else 0

def data : RationalMind 8 2 Unit Unit Coord where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 3/5
  g := 1/10
  β := 1/2
  η := fun b ↦ if b=0 then smallQ else 2*smallQ
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := smallQ
  residue := fun _ ↦ smallQ
  presence := fun _ ↦ 1
  delivery := fun b i ↦ if (b=0 ∧ i=5) ∨ (b=1 ∧ i=6) then 1 else 0
  response := fun b j ↦ if j=b then 1 else 0
  gainFloor := smallQ
  gainWeight := fun _ _ ↦ smallQ
  gainCap := 1
  sensed := Finset.univ
  primary := {5,6}
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun b _ ↦ if b=0 then smallQ else -smallQ
  outputs := fun i ↦ decide (i.val < 2)
  awarenessBar := 1/100
  attentionBar := 1/50
  actionBar := 1/20
  pause := fun attention ↦ if attention then 1/10 else 10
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
    η_pos := by intro b; fin_cases b <;> norm_num [data, smallQ]
    τ_pos := by intro t; norm_num [data]
    τ_distinct := by intros; exact Subsingleton.elim _ _
    rate_pos := by intro l; norm_num [data]
    rate_distinct := by intros; exact Subsingleton.elim _ _
    driveInput_nonneg := by norm_num [data]
    driveFocus_pos := by norm_num [data, smallQ]
    presence_nonneg := by intro l; norm_num [data]
    delivery_nonneg := by intros; dsimp [data]; split_ifs <;> norm_num
    gainFloor_pos := by norm_num [data, smallQ]
    gainWeight_nonneg := by intros; norm_num [data, smallQ]
    gainCap_nonneg := by norm_num [data]
    primary_sensed := by intro i _; exact Finset.mem_univ i
    attention_nonneg := by norm_num [data]
    output_nonneg := by norm_num [data]
    awareness_nonneg := by norm_num [data]
    pause_pos := by intro b; cases b <;> norm_num [data]
    activity_noise := fun i ↦ ⟨.inr (.inl i), by simp [data, loading]⟩
    relation_noise := fun i j ↦ ⟨.inl (i,j), by simp [data, loading]⟩
    value_noise := fun i t ↦ ⟨0, .inr (.inr (.inl (i,0,t))), by simp [data, loading]⟩
    trace_noise := by intros; simp [data, loading] }

def mind : EquationInstance 8 2 Unit Unit Coord := data.toInstance data_admissible small

theorem admission : InstanceAdmission mind := data.admission data_admissible small_pos

def preparedState (z : Preparation) : MindState Content 2 Unit Unit :=
  fun c ↦ match c with
  | .inl (i,j) => if (i=0 ∧ j=2) ∨ (i=1 ∧ j=3) then chi z else 0
  | _ => 0

def start (z : Preparation) : PhysicalState 8 2 Unit Unit :=
  ⟨preparedState z, ⟨fun _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩⟩

theorem start_arrays (z : Preparation) :
    (∀ i, mindActivity (start z).val i=0) ∧
    (∀ i j, mindRelation (start z).val i j=if (i=0 ∧ j=2) ∨ (i=1 ∧ j=3) then chi z else 0) ∧
    (∀ i b, mindValue (start z).val i b ()=0) ∧
    (∀ i, mindTrace (start z).val i ()=0) := by
  exact ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

theorem no_option_links (z : Preparation) (i j : Fin 2) :
    mindRelation (start z).val (i.castAdd 6) (j.castAdd 6)=0 := by
  fin_cases i <;> fin_cases j <;> rfl

theorem drive_eq (u q : ℝ) (v : Fin 2 → Unit → ℝ) : mind.drive u q v=u+small*q := by
  simp [mind, RationalMind.toInstance, data, small]

theorem presence_eq (r : Unit → ℝ) : mind.presence r=r () := by
  simp [mind, RationalMind.toInstance, data]

theorem residue_eq (r : Unit → ℝ) : mind.residue r=small*r () := by
  simp [mind, RationalMind.toInstance, data, small]

theorem response_eq (v : Fin 2 → ℝ) (b : Fin 2) : mind.response v b=v b := by
  fin_cases b <;> simp [mind, RationalMind.toInstance, data]

theorem gain_bound (v : Unit → Fin 2 → ℝ) (hv : 0 ≤ v) :
    |mind.gain v| ≤ 3*small := by
  have h := data.gain_range data_admissible v hv
  change small ≤ mind.gain v ∧ mind.gain v ≤ _ at h
  rw [abs_of_nonneg (small_pos.le.trans h.1)]
  convert h.2 using 1
  norm_num [data, small, Fin.sum_univ_two]
  ring

theorem gain_nonconstant :
    mind.gain (fun _ _ ↦ 0) < mind.gain (fun _ _ ↦ 1) := by
  norm_num [mind, RationalMind.toInstance, data, smallQ]

theorem loading_square (c : Coord) (s u q) :
    (∑ j, (mind.amplitude (s,u,q) c j)^2) ≤ small^2 := by
  change (∑ j, (small*(loading c j : ℝ))^2) ≤ small^2
  rcases c with c | (c | (c | c))
  all_goals simp [loading, apply_ite, sq_nonneg]

theorem value_row_positive (i : Content) (b : Fin 2) :
    0 < mind.amplitude ((start 0).val, 0, 0) (.inr (.inr (.inl (i,b,()))))
      (.inr (.inr (.inl (i,b,())))) := by
  simpa [mind, RationalMind.toInstance, data, loading] using small_pos

end
end MindFormal.ChanceControls.Native
