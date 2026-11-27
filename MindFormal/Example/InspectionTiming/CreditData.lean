import MindFormal.Example.InspectionTiming.Records

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

/-! SF1 paragraphs 4–5: candidate credit and competing-context credit.
The two preparations differ in the content carrying prior presence. Both
value elements, both relation writers, native clocks and the returned input
remain in the original admitted instance and StateExperiment interfaces. -/
namespace MindFormal.InspectionTiming.Credit
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def tinyQ : ℚ := 1/100000000000000000000
def tiny : ℝ := tinyQ
theorem tiny_pos : 0<tiny := by norm_num [tiny,tinyQ]

/-- Two positive unequal rates and two positive delivered elements. Their
signed correction has positive reward coefficient 1-2(1/4)=1/2. -/
def data : RationalMind 4 2 Unit Unit Coord :=
  { InspectionTiming.data with
    η := fun b ↦ if b=0 then 1/100 else 2/100
    delivery := fun b _ ↦ if b=0 then 1 else 1/4
    residue := fun _ ↦ tinyQ
    gainFloor := tinyQ }

theorem data_admissible : data.Admissible := by
  constructor <;> decide +kernel

def mind : EquationInstance 4 2 Unit Unit Coord :=
  { data.toInstance data_admissible tiny with
    drive := InspectionTiming.drive
    gain := PageFamily.gain tiny }

theorem admission : InstanceAdmission mind := by
  let h := data.admission data_admissible tiny_pos
  have hregular : PresenceIndependentRegularity mind.drift := {
    h.regular with
    drive := fun q _ ↦ drive_branch_regular q
    gain := PageFamily.gain_regular tiny
    drive_growth := drive_growth
    gain_bound := ⟨2*tiny,by have := tiny_pos; positivity,fun z hz ↦ by
      have hb := PageFamily.gain_bounds tiny_pos z hz
      change |PageFamily.gain tiny z|≤2*tiny
      rw [abs_of_pos (tiny_pos.trans_le hb.1)]
      exact hb.2.le⟩ }
  refine { h with
    regular := hregular
    drive_bounded_lipschitz := drive_regular
    drive_nonnegative := fun u hu q hq v ↦ hu.trans (drive_bounds hu hq v).1
    drive_input_monotone := fun q _ v ↦ (drive_input_mono q v).monotoneOn (Ici 0)
    drive_attended := fun u _ v ↦ drive_attended u v
    drive_magnitude_monotone := fun u hu q hq v w hw ↦ drive_magnitude_mono hu hq v w hw
    drive_magnitude_bounded := ?_
    drive_zero := fun v ↦ by simp [mind,InspectionTiming.drive]
    gain_positive := fun z hz ↦ tiny_pos.trans_le (PageFamily.gain_bounds tiny_pos z hz).1
    gain_monotone := PageFamily.gain_mono tiny_pos.le }
  intro u hu q hq v b t
  have hall (w : Values) : |InspectionTiming.drive u q w|≤(u+epsilon)*(1+2*epsilon) := by
    have hb := drive_bounds hu hq w
    rw [abs_of_nonneg (hu.trans hb.1)]
    exact hb.2
  exact ⟨(u+epsilon)*(1+2*epsilon),fun _ ↦ hall _⟩

def credited (candidate : Bool) : Fin 4 := if candidate then 0 else 3

/-- The native successful branch starts qualified as explicitly allowed
by SF1 paragraph 1. The failed branch starts every output below the bar.
Both have a live primary focus and a nonzero, allocated presence trace. -/
def start (success candidate : Bool) : PhysicalState 4 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inr (.inl i) => if i=3 then 4/5 else if i=0 then (if success then 1/2 else 1/10) else 0
    | .inr (.inr (.inr (i,_))) => if i=credited candidate then 1 else 0
    | _ => 0, by
      constructor
      · intro i
        dsimp [mindActivity]
        split_ifs <;> norm_num
      · intro i l
        dsimp [mindTrace]
        split_ifs <;> norm_num⟩

@[simp] theorem start_x (success candidate : Bool) (i : Fin 4) :
    mindActivity (start success candidate).val i =
      if i=3 then 4/5 else if i=0 then (if success then 1/2 else 1/10) else 0 := rfl
@[simp] theorem start_r (success candidate : Bool) (i : Fin 4) (l : Unit) :
    mindTrace (start success candidate).val i l = if i=credited candidate then 1 else 0 := rfl
@[simp] theorem start_W (success candidate : Bool) (i j : Fin 4) :
    mindRelation (start success candidate).val i j=0 := rfl
@[simp] theorem start_v (success candidate : Bool) (i : Fin 4) (b : Fin 2) (t : Unit) :
    mindValue (start success candidate).val i b t=0 := rfl

theorem start_bounds (success candidate : Bool) :
    (∀ i, mindActivity (start success candidate).val i≤9/10) ∧
    ∀ i l, mindTrace (start success candidate).val i l≤1 := by
  constructor <;> intros <;> simp only [start_x,start_r] <;> split_ifs <;> norm_num

theorem loading (z : InstanceArguments 4 2 Unit Unit) (c j : Coord) :
    mind.amplitude z c j= match c with
      | .inr (.inr (.inr _)) => 0
      | _ => if j=c then tiny else 0 := by
  rcases c with c | (c | (c | c)) <;>
    simp [mind,data,InspectionTiming.data,RationalMind.toInstance]
  all_goals split_ifs <;> norm_num

def loadingBound (c : Coord) : ℝ := match c with
  | .inr (.inr (.inr _)) => 0
  | _ => tiny

theorem loading_square (z : InstanceArguments 4 2 Unit Unit) (c : Coord) :
    ∑ j, (mind.amplitude z c j)^2=loadingBound c^2 := by
  simp_rw [loading]
  rcases c with c | (c | (c | c)) <;> simp [loadingBound]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The same bounded action return rule, now applied to the credit
preparations. It reads the genuine first native label through strict past. -/
def world (G : EquationGround Ω Coord) : ConstructedWorld mind G where
  world := (InspectionTiming.world G true).world
  causal := (InspectionTiming.world G true).causal
  nonnegative := (InspectionTiming.world G true).nonnegative
  off_sensed := (InspectionTiming.world G true).off_sensed

def experiment (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (success candidate : Bool) : StateExperiment Ω 4 2 Unit Unit Coord where
  mind := mind
  admission := admission
  ground := G
  completed := hG
  world := world G
  start := ⟨fun _ ↦ start success candidate,measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := 1/100
  radius := 4
  radius_pos := by norm_num
  inputBound := 5
  allow := fun _ _ ↦ 1/10000000000000000
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ tiny
  bound_pos := fun _ ↦ tiny_pos
  amp_bound := by
    intro c z _ _ _
    rw [loading_square]
    rcases c with c | (c | (c | c)) <;> norm_num [loadingBound,tiny,tinyQ]

end
end MindFormal.InspectionTiming.Credit
