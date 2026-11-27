import MindFormal.Tools.RetellingSeparation.SmoothStep
import MindFormal.Tools.Saturation
import MindFormal.Equations.RationalMind
set_option linter.style.header false

/-! S1–S2: the fifteen named contents and the exact finite primitives.
The trace plateau is a derived function of the moving trace, not a state
constraint. Admission and the physical run are separate obligations. -/
namespace MindFormal.RetellingSeparation
noncomputable section
open Set
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Contents := Fin 15
abbrev Values := Fin 1 → Unit → ℝ
abbrev Coord := CoordinateIndex Contents 1 Unit Unit
abbrev Sources := (Contents × Contents) ⊕ (Contents ⊕ Contents)

def event : Contents := 0
def rival : Contents := 1
def cue : Contents := 2
def source : Contents := 3
def otherSource : Contents := 4
def original : Contents := 5
def replacement : Contents := 6
def primary : Contents := 7
def acknowledgement : Contents := 8
def promptOne : Contents := 9
def promptTwo : Contents := 10
def highOne : Contents := 11
def lowOne : Contents := 12
def highTwo : Contents := 13
def lowTwo : Contents := 14

def epsilon : ℝ := 1 / 10^20
def innovationAllowance : ℝ := epsilon^4
def errorBudget : ℝ := 10^12*epsilon
def questionLength : ℝ := 100*epsilon
def delay : ℝ := 100-questionLength
def horizon : ℝ≥0 := 301

theorem epsilon_pos : 0 < epsilon := by norm_num [epsilon]
theorem epsilon_lt_one : epsilon < 1 := by norm_num [epsilon]
theorem allowance_pos : 0 < innovationAllowance := pow_pos epsilon_pos _
theorem errorBudget_eq : errorBudget = 1 / 10^8 := by norm_num [errorBudget, epsilon]
theorem delay_gt : (99 : ℝ) < delay := by norm_num [delay, questionLength, epsilon]
theorem source_count : Fintype.card Sources = 255 := by decide +kernel

def presence (r : Unit → ℝ) : ℝ :=
  epsilon*step (4*r ()-1)+(1-epsilon)*step (2*r ()-3)

def drive (u q : ℝ) (v : Values) : ℝ :=
  (u+q)*(1+Saturation.magnitude (v 0 ())/10)

def gain (z : Unit → Fin 1 → ℝ) : ℝ :=
  1+Saturation.magnitude (z () 0)

def loading (c : Coord) (j : Sources) : ℚ :=
  match c with
  | .inl ij => if j = .inl ij then 1 else 0
  | .inr (.inl i) => if j = .inr (.inl i) then 1 else 0
  | .inr (.inr (.inl (i,_,_))) => if j = .inr (.inr i) then 1 else 0
  | .inr (.inr (.inr _)) => 0

def initialActivity (i : Contents) : ℝ :=
  if i=event then 3/4 else if i=original ∨ i=replacement then 3/20
  else if i=acknowledgement then 1/5 else 0

def initialTrace (i : Contents) : ℝ :=
  if i=cue then 3 else if i=original ∨ i=replacement then 1 else 0

def initialValue (i : Contents) : ℝ := if i=event then 1 else 0

def initialRelation (i j : Contents) : ℝ :=
  if i=original ∧ (j=cue ∨ j=source) then 8
  else if i=replacement ∧ (j=cue ∨ j=source) then 6
  else if (i=highOne ∨ i=highTwo) ∧ j=event then 1
  else if (i=lowOne ∨ i=lowTwo) ∧ j=rival then 1
  else if (i=highOne ∨ i=lowOne) ∧ j=promptOne then 3
  else if (i=highTwo ∨ i=lowTwo) ∧ j=promptTwo then 3 else 0

def preparedState : MindState Contents 1 Unit Unit :=
  fun c ↦ match c with
  | .inl (i,j) => initialRelation i j
  | .inr (.inl i) => initialActivity i
  | .inr (.inr (.inl (i,_,_))) => initialValue i
  | .inr (.inr (.inr (i,_))) => initialTrace i

theorem preparedState_physical : PhysicalMindState preparedState := by
  constructor
  · intro i
    change 0 ≤ initialActivity i
    unfold initialActivity
    split_ifs <;> norm_num
  · intro i l
    change 0 ≤ initialTrace i
    unfold initialTrace
    split_ifs <;> norm_num

theorem presence_zero_plateau (r : Unit → ℝ) (hr : r () ≤ 1 / 4) :
    presence r = 0 := by
  have h1 : 4*r ()-1 ≤ 0 := by linarith
  have h2 : 2*r ()-3 ≤ 0 := by linarith
  simp [presence, step_of_nonpos h1, step_of_nonpos h2]

theorem presence_middle_plateau (r : Unit → ℝ)
    (hr : r () ∈ Icc (1 / 2 : ℝ) (3 / 2)) : presence r = epsilon := by
  have h1 : 1 ≤ 4*r ()-1 := by linarith [hr.1]
  have h2 : 2*r ()-3 ≤ 0 := by linarith [hr.2]
  simp [presence, step_of_one_le h1, step_of_nonpos h2]

theorem presence_one_plateau (r : Unit → ℝ) (hr : 2 ≤ r ()) :
    presence r = 1 := by
  have h1 : 1 ≤ 4*r ()-1 := by linarith
  have h2 : 1 ≤ 2*r ()-3 := by linarith
  simp [presence, step_of_one_le h1, step_of_one_le h2]

theorem presence_bounds (r : Unit → ℝ) : 0 ≤ presence r ∧ presence r ≤ 1 := by
  have h1 := step_bounds (4*r ()-1)
  have h2 := step_bounds (2*r ()-3)
  have he := epsilon_pos
  have he1 := epsilon_lt_one
  dsimp [presence]
  constructor
  · exact add_nonneg (mul_nonneg he.le h1.1) (mul_nonneg (by linarith) h2.1)
  · nlinarith

theorem presence_monotone : Monotone presence := by
  intro r s hrs
  have h1 := step_monotone (show 4*r ()-1 ≤ 4*s ()-1 by linarith [hrs ()])
  have h2 := step_monotone (show 2*r ()-3 ≤ 2*s ()-3 by linarith [hrs ()])
  exact add_le_add (mul_le_mul_of_nonneg_left h1 epsilon_pos.le)
    (mul_le_mul_of_nonneg_left h2 (by linarith [epsilon_lt_one]))

theorem drive_bounds {u q : ℝ} (hu : 0 ≤ u) (hq : 0 ≤ q) (v : Values) :
    u+q ≤ drive u q v ∧ drive u q v ≤ (11/10)*(u+q) := by
  have h := Saturation.ratio_bounds (abs_nonneg (v 0 ()))
  change 0 ≤ Saturation.magnitude (v 0 ()) ∧ Saturation.magnitude (v 0 ()) < 1 at h
  unfold drive
  constructor <;> nlinarith

theorem gain_bounds (z : Unit → Fin 1 → ℝ) : 1 ≤ gain z ∧ gain z < 2 := by
  have h := Saturation.ratio_bounds (abs_nonneg (z () 0))
  change 0 ≤ Saturation.magnitude (z () 0) ∧ Saturation.magnitude (z () 0) < 1 at h
  unfold gain
  constructor <;> linarith

theorem loading_active (i j : Contents) : loading (.inl (i,j)) (.inl (i,j)) = 1 := by
  simp [loading]

end
end MindFormal.RetellingSeparation
