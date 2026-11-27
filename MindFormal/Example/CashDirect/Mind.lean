import MindFormal.Example.CashDirect.Algebra
import MindFormal.Equations.RationalMind
import MindFormal.Run.OwnBox

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CashDirect
noncomputable section
open Set
open scoped NNReal BigOperators

abbrev Content := Fin 4
abbrev Coord := CoordinateIndex Content 2 Unit Unit

def small : ℝ := 1/10000000000000000
def epsilon : ℝ := 1/10000000000000000000000000000
def allowance : ℝ := 1/1000000000000000000
def horizon : ℝ≥0 := 7/50
def queryLength : ℝ := 3/100000000

/-- One prepared primitive circuit. Every nontrace row has a distinct
positive loading; both signed II writers and both unequal III rates remain. -/
def data : RationalMind 4 2 Unit Unit Coord where
  horizons := [()]
  rates := [()]
  ν := 100000000
  σ := 1/5
  g := 1/10
  β := 1/2
  η := fun b ↦ if b = 0 then 1/9 else 1001/9000
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1/10000000000000000
  driveInput := 1
  driveFocus := 1/10000000000000000
  residue := fun _ ↦ 1/10000000000000000
  presence := fun _ ↦ 1
  delivery := fun b _ ↦ if b = 0 then 1 else 2
  response := fun b c ↦ if b = c then 1 else 0
  gainFloor := 1/1000000000000000000000000
  gainWeight := fun _ _ ↦ 1/1000000000000000000000000
  gainCap := 1
  sensed := Finset.univ
  primary := {3}
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun b _ ↦ if b = 0 then 1 else -1
  outputs := fun i ↦ decide (i < 2)
  awarenessBar := 1/20
  attentionBar := 1/20
  actionBar := 3/10
  pause := fun _ ↦ 1/100
  loading := fun c j ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => if j = c then 1 else 0
  start := fun c ↦ match c with
    | .inr (.inr (.inl (i,b,_))) =>
      if b = 0 then (if i = 0 then 1/5 else if i = 1 then 8119/39550 else 0) else 0
    | .inr (.inr (.inr (i,_))) => if i = 1 then 3 else 0
    | _ => 0
  schedule := []

set_option maxRecDepth 10000 in
theorem data_admissible : data.Admissible := by decide +kernel

def mind : EquationInstance 4 2 Unit Unit Coord := data.toInstance data_admissible epsilon

theorem epsilon_pos : 0 < epsilon := by norm_num [epsilon]
theorem admitted : InstanceAdmission mind := data.admission data_admissible epsilon_pos

def constantNoise : ConstantInstanceNoise mind :=
  ⟨fun c j ↦ epsilon*(data.loading c j : ℝ), fun _ ↦ rfl⟩

/-- D13's independently specified monetary preparation. No claim of learning
arbitrary banks from a blank state is attached to this literal preparation. -/
def start : PhysicalState 4 2 Unit Unit :=
  ⟨fun c ↦ (data.start c : ℝ), by
    constructor
    · intro i
      norm_num [data, mindActivity]
    · intro i l
      fin_cases i <;> norm_num [data, mindTrace]⟩

theorem start_arrays :
    (∀ i, mindActivity start.val i = 0) ∧
    (∀ i j, mindRelation start.val i j = 0) ∧
    (∀ i l, mindTrace start.val i l = if i = 1 then 3 else 0) ∧
    ∀ i b t, mindValue start.val i b t =
      if b = 0 then (if i = 0 then 1/5 else if i = 1 then localRead (queryAmount 1) else 0)
      else 0 := by
  refine ⟨fun _ ↦ ?_, fun _ _ ↦ ?_, fun i _ ↦ ?_, fun i b t ↦ ?_⟩
  · norm_num [start, data, mindActivity]
  · norm_num [start, data, mindRelation]
  · fin_cases i <;> norm_num [start, data, mindTrace]
  · fin_cases i <;> fin_cases b <;>
      norm_num [start, data, mindValue, localRead, baseline, scale, amountRead, queryAmount]

theorem output_read (z : PhysicalState 4 2 Unit Unit) (i : Content) :
    mind.reads.scores false z i =
      mindActivity z.val i + mindValue z.val i 0 ()-mindValue z.val i 1 () := by
  simp [mind, data, RationalMind.toInstance, RationalMind.readMap, linearRead_apply,
    PhysicalNativeReads.scores, physicalReadState, mindActivity, mindValue,
    Fin.sum_univ_succ, sub_eq_add_neg, add_assoc]

theorem presence_gradient (r : Unit → ℝ) (hr : 0 ≤ r) (l : Unit) :
    mind.drift.presenceDerivative r l = 1 := by
  change (data.drift data_admissible).presenceDerivative r l = 1
  simpa [data] using data.presenceDerivative_eq data_admissible r hr l

theorem presence_rate (z : MindState Content 2 Unit Unit) (hz : PhysicalMindState z)
    (i : Content) :
    assembledPresenceRate mind.drift z i = small*(mindActivity z i-mindTrace z i ()) := by
  simp only [assembledPresenceRate, Fintype.sum_unique,
    presence_gradient _ (fun l ↦ hz.2 i l)]
  norm_num [mind, data, RationalMind.toInstance, EquationInstance.drift, small]

theorem rates_unequal : mind.η 0 ≠ mind.η 1 := by
  norm_num [mind, data, RationalMind.toInstance]

theorem presence_eq (r : Unit → ℝ) : mind.drift.presence r = r () := by
  simp [mind, data, RationalMind.toInstance, EquationInstance.drift]

theorem drive_eq (u q : ℝ) (v : Fin 2 → Unit → ℝ) :
    mind.drift.drive u q v = u+small*q := by
  norm_num [mind, data, RationalMind.toInstance, EquationInstance.drift, small]

theorem reward_silent (u : Content → ℝ) (hu : u 3 = 0) (b : Fin 2) :
    mind.drift.reward u b = 0 := by
  change (∑ i : {i : Content // i ∈ ({3}:Finset Content)},
    (data.delivery b i.val : ℝ)*u i.val) = 0
  apply Finset.sum_eq_zero
  intro i _
  have hi : i.val = 3 := Finset.mem_singleton.mp i.property
  rw [hi,hu,mul_zero]

theorem response_eq (v : Fin 2 → ℝ) (b : Fin 2) : mind.drift.response v b = v b := by
  fin_cases b <;>
    simp [mind, data, RationalMind.toInstance, EquationInstance.drift, Fin.sum_univ_succ]

theorem gain_bound (v : Unit → Fin 2 → ℝ) (hv : 0 ≤ v) :
    |mind.drift.gain v| ≤ 3/1000000000000000000000000 := by
  have h := data.gain_range data_admissible v hv
  norm_num [data] at h
  change |(data.gainFloor:ℝ)+∑ t, ∑ b, (data.gainWeight t b:ℝ)*min (v t b) data.gainCap| ≤ _
  rw [abs_of_nonneg (by norm_num [data]; linarith [h.1])]
  simpa [data] using h.2

theorem eta_bound (b : Fin 2) : |mind.drift.η b| ≤ 1/8 := by
  fin_cases b <;> norm_num [mind, data, RationalMind.toInstance, EquationInstance.drift]

theorem loading_square (c : Coord) :
    (∑ j, (epsilon*(data.loading c j : ℝ))^2) ≤ epsilon^2 := by
  rcases c with c | (c | (c | c))
  · have he (j : Coord) : (epsilon*(data.loading (.inl c) j : ℝ))^2 =
        if j = .inl c then epsilon^2 else 0 := by
      by_cases hj : j = .inl c <;> simp [data,hj]
    simp only [he]
    simp
  · have he (j : Coord) : (epsilon*(data.loading (.inr (.inl c)) j : ℝ))^2 =
        if j = .inr (.inl c) then epsilon^2 else 0 := by
      by_cases hj : j = .inr (.inl c) <;> simp [data,hj]
    simp only [he]
    simp
  · have he (j : Coord) : (epsilon*(data.loading (.inr (.inr (.inl c))) j : ℝ))^2 =
        if j = .inr (.inr (.inl c)) then epsilon^2 else 0 := by
      by_cases hj : j = .inr (.inr (.inl c)) <;> simp [data,hj]
    simp only [he]
    simp
  · norm_num [data,sq_nonneg]

end
end MindFormal.CashDirect
