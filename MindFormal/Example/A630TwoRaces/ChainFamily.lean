import MindFormal.Example.A630TwoRaces.Bounds
import MindFormal.Tools.A630TwoRaces.D8
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- A concrete interior member of D8. The analytic D8 result above allows
arbitrary A,B,g; here A=1 / 10, B=1 / 5, u=2 / 5 and w=6. -/
def chainParameters : ChainParameters :=
  ⟨1 / 10,1 / 5,1 / 10,by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem chain_constants : chainParameters.u = 2 / 5 ∧ chainParameters.w = 6 ∧
    chainParameters.gate = 7 / 270 ∧ chainParameters.headTarget 0 = 13 / 70 := by
  norm_num [chainParameters,ChainParameters.u,ChainParameters.w,ChainParameters.pool,
    ChainParameters.gate,ChainParameters.headTarget]

/-- P4's linear drive, positive residue and both complete positive writers.
The coefficient a is selected once, independently of the varying noise. -/
def chainData (a : ℚ) : RationalMind 3 2 Unit Unit RaceCoord :=
  {raceData with
    η := fun _ ↦ a
    driveFocus := 1
    residue := fun _ ↦ a
    gainFloor := a
    gainWeight := fun _ _ ↦ 0
    delivery := fun b i ↦ if b = 0 ∧ i = 2 then 1 else 0
    attentionActivity := 1
    outputActivity := 1
    attentionValue := fun _ _ ↦ 0
    outputValue := fun _ _ ↦ 0
    awarenessBar := 0
    attentionBar := 11 / 10
    actionBar := 1 / 4000}

theorem chainData_one : (chainData 1).Admissible := by decide +kernel

theorem chainData_admissible {a : ℚ} (ha : 0 < a) : (chainData a).Admissible :=
  {chainData_one with η_pos := fun _ ↦ ha, gainFloor_pos := ha}

def chainMind (a : ℚ) (ha : 0 < a) (noise : ℝ) :=
  (chainData a).toInstance (chainData_admissible ha) noise

theorem chain_amplitude (a : ℚ) (ha : 0 < a) (noise : ℝ)
    (z : InstanceArguments 3 2 Unit Unit) :
    (chainMind a ha noise).amplitude z = PageFamily.matrix noise := by
  funext c j
  rcases c with c | (c | (c | c)) <;>
    norm_num [chainMind,chainData,RationalMind.toInstance,PageFamily.matrix,
      raceData,A595Carried.Nonidentification.data] <;> split_ifs <;> norm_num

def chainInitial : PhysicalState 3 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl (i,j) => if i = 1 ∧ j = 0 then 6 else 0
    | _ => 0,
    by constructor <;> intros <;> simp [mindActivity,mindTrace]⟩

def chainInput (_ : ℝ≥0) : Fin 3 → ℝ := ![2 / 5,0,0]

def chainPrepared (a : ℚ) (ha : 0 < a) {noise : ℝ} (hn : 0 < noise) :
    Prepared (chainMind a ha noise) where
  admission := (chainData a).admission (chainData_admissible ha) hn
  noise := ⟨PageFamily.matrix noise,chain_amplitude a ha noise⟩
  start := chainInitial
  input := chainInput
  measurable := measurable_const
  bound := 1
  bounded := by
    intro t
    norm_num only [Nat.cast_one,NNReal.coe_one]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
    intro i
    fin_cases i <;> norm_num [chainInput]
  nonnegative := by intro t i; fin_cases i <;> norm_num [chainInput]
  off_sensed := by intro t i hi; exact False.elim (hi (Finset.mem_univ i))

theorem chain_activity (a : ℚ) (ha : 0 < a) (noise : ℝ) :
    (chainMind a ha noise).activity.ν = 1 ∧
      (chainMind a ha noise).activity.σ = 1 ∧
      (chainMind a ha noise).activity.g = 1 / 10 := by
  norm_num [chainMind,chainData,RationalMind.toInstance,raceData,
    A595Carried.Nonidentification.data]

theorem chain_drive (a : ℚ) (ha : 0 < a) (noise u q : ℝ) (v : RaceValues) :
    (chainMind a ha noise).drive u q v = u + q := by
  norm_num [chainMind,chainData,RationalMind.toInstance,raceData,
    A595Carried.Nonidentification.data]

theorem chain_residue (a : ℚ) (ha : 0 < a) (noise : ℝ) (r : Unit → ℝ) :
    (chainMind a ha noise).residue r = (a : ℝ) * r () := by
  simp [chainMind,chainData,RationalMind.toInstance]

theorem chain_presence (a : ℚ) (ha : 0 < a) (noise : ℝ) (r : Unit → ℝ) :
    (chainMind a ha noise).presence r = r () := by
  simp [chainMind,chainData,RationalMind.toInstance,raceData,
    A595Carried.Nonidentification.data]

theorem chain_gain (a : ℚ) (ha : 0 < a) (noise : ℝ) (z : Unit → Fin 2 → ℝ) :
    (chainMind a ha noise).gain z = (a : ℝ) := by
  simp [chainMind,chainData,RationalMind.toInstance]

theorem chain_reads (a : ℚ) (ha : 0 < a) (noise : ℝ) (z : NativeReadState 2 Unit) :
    (chainMind a ha noise).reads.attention z = z.val.1 ∧
      (chainMind a ha noise).reads.output z = z.val.1 := by
  norm_num [chainMind,chainData,RationalMind.toInstance,RationalMind.readMap,linearRead_apply]

theorem chain_beta (a : ℚ) (ha : 0 < a) (noise : ℝ) :
    (chainMind a ha noise).β = 1 / 2 := by
  norm_num [chainMind,chainData,RationalMind.toInstance,raceData,
    A595Carried.Nonidentification.data]

theorem chain_response (a : ℚ) (ha : 0 < a) (noise : ℝ) (z : Fin 2 → ℝ) (b : Fin 2) :
    (chainMind a ha noise).response z b = z b := by
  fin_cases b <;> norm_num [chainMind,chainData,RationalMind.toInstance,raceData,
    A595Carried.Nonidentification.data,Fin.sum_univ_two]

theorem chain_eta (a : ℚ) (ha : 0 < a) (noise : ℝ) (b : Fin 2) :
    (chainMind a ha noise).η b = (a : ℝ) := rfl

theorem chain_rate (a : ℚ) (ha : 0 < a) (noise : ℝ) (l : Unit) :
    (chainMind a ha noise).rate l = 1 := by
  norm_num [chainMind,chainData,RationalMind.toInstance,raceData,
    A595Carried.Nonidentification.data]

theorem chain_tau (a : ℚ) (ha : 0 < a) (noise : ℝ) (l : Unit) :
    (chainMind a ha noise).τ l = 1 := by
  norm_num [chainMind,chainData,RationalMind.toInstance,raceData,
    A595Carried.Nonidentification.data]

theorem chain_initial_relation (i j : Fin 3) :
    |mindRelation chainInitial.val i j| ≤ 6 := by
  fin_cases i <;> fin_cases j <;> norm_num [chainInitial,mindRelation]

theorem chain_thresholds (a : ℚ) (ha : 0 < a) (noise : ℝ) :
    (chainMind a ha noise).reads.awarenessBar = 0 ∧
      (chainMind a ha noise).reads.attentionBar = 11 / 10 ∧
      (chainMind a ha noise).reads.actionBar = 1 / 4000 ∧
      (chainMind a ha noise).reads.outputs = (fun i ↦ decide (i ≠ 2)) := by
  norm_num [chainMind,chainData,RationalMind.toInstance,raceData]

end
end MindFormal.A630TwoRaces
