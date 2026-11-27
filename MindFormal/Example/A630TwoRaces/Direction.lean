import MindFormal.Example.A630TwoRaces.Probability
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Residue, attention alignment and output alignment are independently
chosen primitive data. The declared benchmark is always the first value. -/
def directionData (r y o : Bool) : RationalMind 3 2 Unit Unit RaceCoord :=
  {raceData with
    residue := fun _ ↦ if r then -(127 / 65) else 127 / 65
    attentionValue := fun b _ ↦ if b = 0 then (if y then -1 else 1) else 0
    outputValue := fun b _ ↦ if b = 0 then (if o then -1 else 1) else 0
    awarenessBar := 0
    attentionBar := 1 / 2
    actionBar := 1 / 2}

theorem direction_admissible (r y o : Bool) : (directionData r y o).Admissible := by
  cases r <;> cases y <;> cases o <;> decide +kernel

def directionMind (r y o : Bool) (noise : ℝ) :=
  (directionData r y o).toInstance (direction_admissible r y o) noise

def directionInitial : PhysicalState 3 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inr (.inr (.inl (i,b,_))) => if b = 0 then
        (if i = 0 then 2 else if i = 1 then -1 else 0) else 0
    | _ => 0,
    by constructor <;> intros <;> simp [mindActivity,mindTrace]⟩

theorem direction_residue (r y o : Bool) (noise : ℝ) :
    (directionMind r y o noise).residue (fun _ ↦ 1) =
      if r then -(127 / 65) else 127 / 65 := by
  cases r <;> norm_num [directionMind,directionData,RationalMind.toInstance]

theorem direction_amplitude (r y o : Bool) (noise : ℝ) (z : InstanceArguments 3 2 Unit Unit) :
    (directionMind r y o noise).amplitude z = PageFamily.matrix noise := by
  funext c j
  rcases c with c | (c | (c | c)) <;>
    norm_num [directionMind,directionData,RationalMind.toInstance,PageFamily.matrix,
      raceData,A595Carried.Nonidentification.data] <;> split_ifs <;> norm_num

def directionPrepared (r y o : Bool) {noise : ℝ} (hn : 0 < noise) :
    Prepared (directionMind r y o noise) where
  admission := (directionData r y o).admission (direction_admissible r y o) hn
  noise := ⟨PageFamily.matrix noise,direction_amplitude r y o noise⟩
  start := directionInitial
  input := fun _ ↦ 0
  measurable := measurable_const
  bound := 0
  bounded := by simp
  nonnegative := by simp
  off_sensed := by simp

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  [ℱ.IsRightContinuous] {B : RaceCoord → ℝ≥0 → Ω → ℝ}
  (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

abbrev directionExperiment (r y o : Bool) {noise : ℝ} (hn : 0 < noise) :=
  (directionPrepared r y o hn).experiment hB hnull

theorem direction_at_zero (r y o : Bool) {noise : ℝ} (hn : 0 < noise) {ω : Ω}
    (hs : (directionExperiment hB hnull r y o hn).observed.path () 0 ω = directionInitial.val)
    (c : Bool) (i : Fin 3) :
    (directionExperiment hB hnull r y o hn).observed.nativeGuard 1 ω () c 0 i =
      if c then min 0 ((if y then -1 else 1) * mindValue directionInitial.val i 0 () - 1 / 2)
      else if i = 2 then -1 else
        (if o then -1 else 1) * mindValue directionInitial.val i 0 () - 1 / 2 := by
  rw [CountableContinuationRepair.CorridorControl.native_guard_at c (by norm_num),
    Real.toNNReal_zero,hs]
  have hp : physicalRetract directionInitial.val = directionInitial := by
    apply Subtype.ext
    exact physicalRetract_of_physical directionInitial.property
  rw [hp]
  have hm : (directionExperiment hB hnull r y o hn).observed.member () =
      directionMind r y o noise := rfl
  rw [hm]
  cases c <;> cases y <;> cases o <;> fin_cases i <;>
    norm_num [PhysicalNativeReads.guards,directionMind,directionData,RationalMind.toInstance,
      raceData,A595Carried.Nonidentification.data,physicalReadState,RationalMind.readMap,
      linearRead_apply,Fin.sum_univ_two,directionInitial,mindValue,mindActivity]

/-- The selected labels on both clocks are actual native searches on the
constructed run. Their independent choices can agree with or oppose the
fixed benchmark order H > L, while every original noise row stays present. -/
theorem direction_native (r y o : Bool) {noise : ℝ} (hn : 0 < noise) :
    ∀ᵐ ω ∂μ,
      (firstSearch (directionExperiment hB hnull r y o hn).observed 1 ω () true rfl).event =
        some (0,if y then 1 else 0) ∧
      (firstSearch (directionExperiment hB hnull r y o hn).observed 1 ω () false rfl).event =
        some (0,if o then 1 else 0) := by
  filter_upwards [(directionPrepared r y o hn).initial hB hnull] with ω hs
  constructor
  · apply RetellingSeparation.event_at_release _ rfl (by norm_num) (if y then 1 else 0)
    · rw [direction_at_zero hB hnull r y o hn hs]
      cases y <;> norm_num [directionInitial,mindValue]
    · intro j hj hq
      rw [direction_at_zero hB hnull r y o hn hs] at hq
      cases y <;> fin_cases j <;> norm_num [directionInitial,mindValue] at hq <;> norm_num at hj
  · apply RetellingSeparation.event_at_release _ rfl (by norm_num) (if o then 1 else 0)
    · rw [direction_at_zero hB hnull r y o hn hs]
      cases o <;> norm_num [directionInitial,mindValue]
    · intro j hj hq
      rw [direction_at_zero hB hnull r y o hn hs] at hq
      cases o <;> fin_cases j <;> norm_num [directionInitial,mindValue] at hq <;> norm_num at hj

/-- Quiet deterministic drift balances, with either sign of benchmark
value. This is a drift zero set, not a constant noisy sample path. -/
def directionQuiet (v : ℝ) : PhysicalState 3 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inr (.inr (.inl (i,b,_))) => if i = 0 ∧ b = 0 then v else 0
    | _ => 0,
    by constructor <;> intros <;> simp [mindActivity,mindTrace]⟩

theorem direction_quiet (r y o : Bool) (noise v : ℝ) (hv : |v| < 1 / 2) :
    (∀ c, assembledDrift (directionMind r y o noise).drift 0 0 (directionQuiet v).val c = 0) ∧
      (∀ i, (directionMind r y o noise).reads.guards true (directionQuiet v) i < 0) ∧
      (∀ i, (directionMind r y o noise).reads.guards false (directionQuiet v) i < 0) ∧
      mindValue (directionQuiet v).val 0 0 () = v := by
  have hv' := abs_lt.mp hv
  refine ⟨?_,?_,?_,by simp [directionQuiet,mindValue]⟩
  · intro c
    rcases c with ⟨i,j⟩ | (i | (⟨i,b,t⟩ | ⟨i,l⟩)) <;>
      norm_num [assembledDrift,assembledInputs,rawInput,normalizedTarget,pool,
        directionMind,directionData,RationalMind.toInstance,raceData,
        A595Carried.Nonidentification.data,EquationInstance.drift,
        directionQuiet,mindActivity,mindTrace,mindRelation,mindValue,
        positivePartTransform,Fin.sum_univ_two,Fin.sum_univ_succ,oneContentDriftData]
  · intro i
    cases y <;> fin_cases i <;>
      simp [PhysicalNativeReads.guards,directionMind,directionData,RationalMind.toInstance,
        raceData,A595Carried.Nonidentification.data,physicalReadState,RationalMind.readMap,
        linearRead_apply,Fin.sum_univ_two,directionQuiet,mindValue,mindActivity] <;> linarith
  · intro i
    cases o <;> fin_cases i <;>
      simp [PhysicalNativeReads.guards,directionMind,directionData,RationalMind.toInstance,
        raceData,A595Carried.Nonidentification.data,physicalReadState,RationalMind.readMap,
        linearRead_apply,Fin.sum_univ_two,directionQuiet,mindValue,mindActivity] <;> linarith

/-- A nonzero drift balance for one residue orientation, with every
relation row and value equation solved and both native clocks quiet. -/
def directionBalance : PhysicalState 3 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl (i,j) => if i = 0 ∧ j = 0 then 1 / 5 else 0
    | .inr (.inl i) => if i = 0 then 1 / 4 else 0
    | .inr (.inr (.inr (i,_))) => if i = 0 then 1 / 4 else 0
    | _ => 0,
    by constructor <;> intros <;> simp [mindActivity,mindTrace] <;> split_ifs <;> norm_num⟩

set_option maxHeartbeats 800000 in
-- Checking all complete II/III coordinates of the rational three-content balance.
theorem direction_balance (y o : Bool) (noise : ℝ) :
    (∀ c, assembledDrift (directionMind false y o noise).drift 0 0 directionBalance.val c = 0) ∧
      assembledDrift (directionMind true y o noise).drift 0 0 directionBalance.val
        (.inr (.inl 0)) = -(1 / 4) ∧
      (∀ i, (directionMind false y o noise).reads.guards true directionBalance i < 0) ∧
      (∀ i, (directionMind false y o noise).reads.guards false directionBalance i < 0) := by
  have hd (b : Fin 2) : (directionMind false y o noise).delivery 0 b = 0 := by
    change (∑ i : {i : Fin 3 // i ∈ (directionData false y o).primary},
      ((directionData false y o).delivery b i.val : ℝ) * (0 : ℝ)) = 0
    simp
  refine ⟨?_,?_,?_,?_⟩
  · intro c
    rcases c with ⟨i,j⟩ | (i | (⟨i,b,t⟩ | ⟨i,l⟩))
    all_goals fin_cases i
    all_goals first | fin_cases j | fin_cases b | skip
    all_goals norm_num [assembledDrift,assembledInputs,rawInput,normalizedTarget,pool,
      directionMind,directionData,RationalMind.toInstance,raceData,
      A595Carried.Nonidentification.data,EquationInstance.drift,
      directionBalance,mindActivity,mindTrace,mindRelation,mindValue,
      positivePartTransform,oneContentDriftData,assembledResidual,assembledPresenceRate,
      Fin.sum_univ_two,Fin.sum_univ_succ,hd]
    all_goals exact Or.inr (hd _)
  · norm_num [assembledDrift,assembledInputs,rawInput,normalizedTarget,pool,
      directionMind,directionData,RationalMind.toInstance,raceData,
      A595Carried.Nonidentification.data,EquationInstance.drift,
      directionBalance,mindActivity,mindTrace,mindRelation,mindValue,
      positivePartTransform,oneContentDriftData,Fin.sum_univ_two,Fin.sum_univ_succ]
  · intro i
    fin_cases i <;>
      norm_num [PhysicalNativeReads.guards,directionMind,directionData,RationalMind.toInstance,
        raceData,A595Carried.Nonidentification.data,physicalReadState,RationalMind.readMap,
        linearRead_apply,Fin.sum_univ_two,directionBalance,mindValue,mindActivity]
  · intro i
    fin_cases i <;>
      norm_num [PhysicalNativeReads.guards,directionMind,directionData,RationalMind.toInstance,
        raceData,A595Carried.Nonidentification.data,physicalReadState,RationalMind.readMap,
        linearRead_apply,Fin.sum_univ_two,directionBalance,mindValue,mindActivity]

end
end MindFormal.A630TwoRaces
