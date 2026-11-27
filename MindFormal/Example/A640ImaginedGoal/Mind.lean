import MindFormal.Tools.A640ImaginedGoal.Functions
import MindFormal.Example.A595Carried.Nonidentification
import MindFormal.Example.A595Carried.SourceReads
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640ImaginedGoal
noncomputable section
open Set
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord := CoordinateIndex (Fin 3) 2 Unit Unit
abbrev State := MindState (Fin 3) 2 Unit Unit

def withDrive {N : ℕ} {J : Type*} (I : EquationInstance N 2 Unit Unit J)
    (strength : ℝ) : EquationInstance N 2 Unit Unit J :=
  {I with drive := drive strength}

theorem withDrive_admitted {N : ℕ} {J : Type*} [Fintype J]
    (I : EquationInstance N 2 Unit Unit J) (A : InstanceAdmission I)
    {strength : ℝ} (hs : 0 < strength) : InstanceAdmission (withDrive I strength) := by
  refine {A with
    regular := {A.regular with
      drive := fun q _ ↦ lipschitzOnBalls_of_locallyLipschitz (drive_branch strength q) _
      drive_growth := ?_}
    drive_bounded_lipschitz := lipschitzOnBalls_of_locallyLipschitz (drive_joint strength) _
    drive_nonnegative := fun u hu q hq v ↦ (drive_bounds hs.le hu hq v).1
    drive_input_monotone := fun q _ v ↦ (drive_input_mono strength q v).monotoneOn _
    drive_attended := fun u _ v ↦ drive_focus hs u v
    drive_magnitude_monotone := fun u hu q hq v w hv ↦ drive_magnitude hs.le hu hq v w hv
    drive_magnitude_bounded := ?_
    drive_zero := drive_zero strength}
  · refine ⟨2 * (1 + strength), by positivity, fun u hu q hq v ↦ ?_⟩
    have hb := drive_bounds hs.le hu hq v
    change |drive strength u q v| ≤ _
    rw [abs_of_nonneg hb.1]
    exact hb.2.trans (by
      nlinarith [norm_nonneg v, mul_nonneg hs.le hu,
        mul_nonneg hs.le (norm_nonneg v)])
  · intro u hu q hq v b t
    refine ⟨2 * (u + strength), fun r ↦ ?_⟩
    have hb (w : Values) : |drive strength u q w| ≤ 2 * (u + strength) := by
      have hh := drive_bounds hs.le hu hq w
      exact (abs_of_nonneg hh.1).le.trans hh.2
    change |drive strength u q _| ≤ _
    exact hb _

/-- The two MS5 preparations share all constants and delivery maps.
Only the explicitly printed residue, bars, masks and reads differ between
the access example and the separate useful-action example. -/
def data (access : Bool) : RationalMind 3 2 Unit Unit Coord :=
  {A595Carried.Nonidentification.data with
    g := 1 / 10
    η := ![1, 3]
    residue := fun _ ↦ if access then 1 else 0
    delivery := fun b i ↦ if i = 2 then (if b = 0 then 1 else 1 / 2) else 0
    gainFloor := 1
    sensed := {1, 2}
    primary := {2}
    awarenessBar := if access then 1 / 10 else 3 / 10
    attentionBar := if access then 2 / 5 else 7 / 20
    actionBar := if access then 2 / 5 else 3 / 20
    outputValue := fun b _ ↦ if b = 0 then 1 / 10 else -(1 / 10)
    outputs := fun i ↦ decide (i = if access then 2 else 1)
    pause := fun _ ↦ 1}

theorem data_admissible (access : Bool) : (data access).Admissible := by
  cases access <;> decide +kernel

def baseMind (access : Bool) (ε strength : ℝ) : EquationInstance 3 2 Unit Unit Coord :=
  A595Carried.Source.withAttention
    (A595Carried.Source.withGain
      (withDrive ((data access).toInstance (data_admissible access) ε) strength) 0 1)
    (if access then 2 else 1 / 10)

def mind (access : Bool) (ε strength h : ℝ) : EquationInstance 3 2 Unit Unit Coord :=
  let I := if access then A595Carried.Source.withOutput (baseMind access ε strength) (1 / 10)
    else baseMind access ε strength
  {I with
    pause := fun c ↦ if access && c then h else 1
    reads := {I.reads with actionBar := if access then 2 / 5 else 3 / 20 + h / 30}}

theorem admitted (access : Bool) {ε strength h : ℝ} (hε : 0 < ε)
    (hs : 0 < strength) (hh : 0 < h) : InstanceAdmission (mind access ε strength h) := by
  have A := A595Carried.Source.withAttention_admitted _
    (A595Carried.Source.withGain_admitted _
      (withDrive_admitted _ ((data access).admission (data_admissible access) hε) hs)
      (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) < 1))
    (show 0 < (if access then 2 else 1 / 10 : ℝ) by cases access <;> norm_num)
  have AA : InstanceAdmission (if access then
      A595Carried.Source.withOutput (baseMind access ε strength) (1 / 10)
      else baseMind access ε strength) := by
    cases access
    · exact A
    · exact A595Carried.Source.withOutput_admitted _ A (by norm_num)
  refine {AA with pause_positive := ?_}
  intro c
  change 0 < (if access && c then h else 1 : ℝ)
  split_ifs <;> first | exact hh | norm_num

def before (access : Bool) : Fin 3 → ℝ :=
  if access then ![0, 1 / 5, 1 / 5] else ![0, 1, 1 / 2]
def after (access : Bool) : Fin 3 → ℝ :=
  if access then ![0, 1 / 5, 21 / 100] else ![0, 1, 3 / 5]

def initial (access : Bool) (h : ℝ) : State := fun c ↦ match c with
  | .inl (i, j) => if !access && decide (i = 1 ∧ j = 0) then 1 / 2 else 0
  | .inr (.inl i) => if access then ![1 / 10 - h / 100, 1 / 4, 1 / 2] i
      else ![2 / 5, 3 / 20, 1 / 10] i
  | .inr (.inr (.inl (i, b, _))) => if access && decide (i = 0 ∧ b = 0) then 1 else 0
  | .inr (.inr (.inr (i, _))) => if access then ![3 / 2, 1 / 4, 1 / 2] i
      else ![2 / 5, 3 / 20, 1 / 10] i

theorem initial_physical (access : Bool) {h : ℝ} (hh : h ≤ 1) :
    PhysicalMindState (initial access h) := by
  constructor
  · intro i
    cases access <;> fin_cases i <;> norm_num [mindActivity, initial]
    linarith
  · intro i l
    cases access <;> fin_cases i <;> norm_num [mindTrace, initial]

def physicalInitial (access : Bool) {h : ℝ} (hh : h ≤ 1) : PhysicalState 3 2 Unit Unit :=
  ⟨initial access h, initial_physical access hh⟩

theorem delivery_eq (access : Bool) (ε strength h : ℝ) (u : Fin 3 → ℝ) (b : Fin 2) :
    (mind access ε strength h).delivery (fun i ↦ u i.val) b =
      if b = 0 then u 2 else u 2 / 2 := by
  cases access with
  | false =>
    change (∑ i : {i : Fin 3 // i ∈ (data false).primary},
      ((data false).delivery b i.val : ℝ) * u i.val) = _
    rw [← Finset.sum_subtype (data false).primary (fun _ ↦ Iff.rfl)
      (fun i ↦ ((data false).delivery b i : ℝ) * u i)]
    fin_cases b <;> norm_num [data]
    ring
  | true =>
    change (∑ i : {i : Fin 3 // i ∈ (data true).primary},
      ((data true).delivery b i.val : ℝ) * u i.val) = _
    rw [← Finset.sum_subtype (data true).primary (fun _ ↦ Iff.rfl)
      (fun i ↦ ((data true).delivery b i : ℝ) * u i)]
    fin_cases b <;> norm_num [data]
    ring

end
end MindFormal.A640ImaginedGoal
