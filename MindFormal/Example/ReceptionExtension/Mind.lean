import MindFormal.Example.ReceptionExtension.Functions
import MindFormal.Run.UnitTransport
import MindFormal.Run.PhysicalGlobalPath

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceptionExtension
noncomputable section
open Set
open scoped NNReal BigOperators
abbrev Coord := CoordinateIndex (Fin 2) 2 Unit Unit

/-- Content 0 is the source's priority label 2; content 1 is label 1.
This permutation retains the native tie rule, rather than changing it. -/
def data : RationalMind 2 2 Unit Unit Coord where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1
  g := 1/20
  β := 1/2
  η := fun b ↦ if b=0 then 1 else 2
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1
  residue := fun _ ↦ 1/4
  presence := fun _ ↦ 1
  delivery := fun b _ ↦ if b=0 then 1 else 1/2
  response := fun b c ↦ if b=c then 1 else 0
  gainFloor := 1
  gainWeight := fun _ _ ↦ 0
  gainCap := 1
  sensed := Finset.univ
  primary := Finset.univ
  attentionActivity := 1
  attentionValue := fun b _ ↦ if b=0 then 1 else -1
  outputActivity := 1
  outputValue := fun b _ ↦ if b=0 then 1 else -1
  outputs := fun _ ↦ true
  awarenessBar := 0
  attentionBar := 1/2
  actionBar := 1/2
  pause := fun _ ↦ 1
  loading := fun c j ↦ match c with
    | .inr (.inr (.inr _)) =>  0
    | _ =>  if j=c then 1 else 0
  start := fun c ↦ match c with
    | .inl (i,_) =>  if i=0 then 2 else 0
    | .inr (.inl _) =>  1/4
    | .inr (.inr (.inl (_,b,_))) =>  if b=0 then 1 else 1/2
    | .inr (.inr (.inr _)) =>  1/4
  schedule := []

theorem data_admissible : data.Admissible := by decide +kernel

/-- The complete moving base/extension family, before its optional unit
transport. Both unequal III rates and every nontrace innovation are present. -/
def mind (γ ε h : ℝ) : EquationInstance 2 2 Unit Unit Coord :=
  {data.toInstance data_admissible ε with
    drive := drive γ
    gain := PageFamily.gain 1
    pause := fun _ ↦ 2*h}

theorem regular {γ ε h : ℝ} (hγ : 0 ≤ γ) (hε : 0 < ε) :
    PresenceIndependentRegularity (mind γ ε h).drift := by
  let A := data.admission data_admissible hε
  refine {A.regular with
    drive := fun q _ ↦ drive_branch γ q
    drive_growth := ?_
    gain := PageFamily.gain_regular 1
    gain_bound := ?_}
  · refine ⟨11/10+γ,by positivity,fun u hu q hq v ↦ ?_⟩
    have hd := drive_bounds hγ hu hq v
    change |drive γ u q v| ≤ (11/10+γ)*(1+u+‖v‖)
    rw [abs_of_nonneg hd.1]
    exact hd.2.trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg v]) (by positivity))
  · refine ⟨2,by norm_num,fun z hz ↦ ?_⟩
    have hg := PageFamily.gain_bounds (by norm_num : (0:ℝ) < 1) z hz
    change |PageFamily.gain 1 z| ≤ 2
    rw [abs_of_pos (by linarith)]
    linarith

theorem admitted {γ ε h : ℝ} (hγ : 0 ≤ γ) (hε : 0 < ε) (hh : 0 < h) :
    InstanceAdmission (mind γ ε h) := by
  let A := data.admission data_admissible hε
  refine {A with
    regular := regular hγ hε
    drive_bounded_lipschitz := drive_regular γ
    drive_nonnegative := fun u hu q hq v ↦ (drive_bounds hγ hu hq v).1
    drive_input_monotone := fun q _ v ↦ drive_input_mono hγ v
    drive_attended := fun u _ v ↦ drive_attended γ u v
    drive_magnitude_monotone := fun u hu q hq v w hm ↦ drive_magnitude_mono γ hu hq v w hm
    drive_magnitude_bounded := ?_
    drive_zero := drive_zero γ
    gain_positive := ?_
    gain_monotone := PageFamily.gain_mono (by norm_num)
    pause_positive := fun _ ↦ by dsimp [mind]; positivity}
  · intro u hu q hq v b t
    exact ⟨(11/10+γ)*(1+u),fun r ↦ by
      change |drive γ u q _| ≤ _
      rw [abs_of_nonneg (drive_bounds hγ hu hq _).1]
      exact (drive_bounds hγ hu hq _).2⟩
  · intro z hz
    have hg := (PageFamily.gain_bounds (by norm_num : (0:ℝ) < 1) z hz).1
    change 0 < PageFamily.gain 1 z
    linarith

def constant (γ ε h : ℝ) : ConstantInstanceNoise (mind γ ε h) :=
  ⟨fun c j ↦ ε*data.loading c j,fun _ ↦ rfl⟩

def start : PhysicalState 2 2 Unit Unit :=
  ⟨fun c ↦ (data.start c:ℝ),by
    constructor  <;>  intros  <;>  norm_num [mindActivity,mindTrace,data]⟩

theorem scores (γ ε h : ℝ) (s : PhysicalState 2 2 Unit Unit) (c : Bool) (i : Fin 2) :
    (mind γ ε h).reads.scores c s i=
      mindActivity s.val i+mindValue s.val i 0 ()-mindValue s.val i 1 () := by
  cases c  <;>  simp [PhysicalNativeReads.scores,mind,data,RationalMind.toInstance,
    RationalMind.readMap,linearRead_apply,Fin.sum_univ_succ,physicalReadState,
    sub_eq_add_neg,add_assoc]

theorem start_scores (γ ε h : ℝ) (c : Bool) (i : Fin 2) :
    (mind γ ε h).reads.scores c start i=3/4 := by
  rw [scores]
  norm_num [start,data,mindActivity,mindValue]

/-- RV1.2–4's scale and extension are both present, on the entire state. -/
def family (ell γ ε h : ℝ) (hell : 0 < ell) : EquationInstance 2 2 Unit Unit Coord :=
  UnitTransport.rescale (mind γ ε h) ell hell

theorem family_admitted {ell γ ε h : ℝ} (hell : 0 < ell) (hγ : 0 ≤ γ)
    (hε : 0 < ε) (hh : 0 < h) : InstanceAdmission (family ell γ ε h hell) :=
  UnitTransport.admitted (admitted hγ hε hh) ell hell

end
end MindFormal.ReceptionExtension
