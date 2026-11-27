import MindFormal.Example.A695LearningValue.HoldingReads
import MindFormal.Run.AccessibleOutcome.Coordinates
import MindFormal.Run.A695LearningValue.NativePulseBudget
import MindFormal.Run.ResponsivePerturbation.Reference
import MindFormal.Run.ActualWriting

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Helpful
noncomputable section
open Set MeasureTheory AccessibleOutcome
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord := CoordinateIndex (Fin 2) 2 Unit Unit
abbrev Sources := Noisy 2 2 Unit

def data : RationalMind 2 2 Unit Unit Sources where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1
  g := 1/100
  β := 99/100
  η := fun _ ↦ 1
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 9/16
  residue := fun _ ↦ 0
  presence := fun _ ↦ 1
  delivery := fun _ i ↦ if i=0 then 1 else 0
  response := fun b c ↦ if b=c then 1 else 0
  gainFloor := 100
  gainWeight := fun _ _ ↦ 0
  gainCap := 0
  sensed := Finset.univ
  primary := {0}
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun _ _ ↦ 0
  outputs := fun _ ↦ true
  awarenessBar := 1/10
  attentionBar := 0
  actionBar := 2
  pause := fun c ↦ if c then 1/100 else 1
  loading := fun c j ↦ if noisyIndex j=c then 1 else 0
  start := fun _ ↦ 0
  schedule := []

theorem data_admissible : data.Admissible := by decide +kernel

def translation (t : ℝ) : ℝ := 2*(1-Real.exp (-(5/176)*t))
def clock (l : Fin 11) : ℝ := translation ((l:ℕ)/100)
def choose (l : Fin 11) : Fin 2 := ⟨l.val%2,Nat.mod_lt _ (by norm_num)⟩

def mind (eps : ℝ) : EquationInstance 2 2 Unit Unit Sources :=
  Holding.withClock (data.toInstance data_admissible eps) 10 10 (1/7040) (1/100) (-28)
    clock choose

theorem admitted {eps : ℝ} (heps : 0 < eps) : InstanceAdmission (mind eps) :=
  Holding.withClock_admitted _ (data.admission data_admissible heps)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _

def constant (eps : ℝ) : ConstantInstanceNoise (mind eps) :=
  ⟨fun c j ↦ eps*data.loading c j,fun _ ↦ rfl⟩

def initialState : MindState (Fin 2) 2 Unit Unit
  | .inl _ => 0
  | .inr (.inl _) => 3/10
  | .inr (.inr (.inl (i,b,_))) =>
      -2+(if b=0 then HoldingClock.offset i else -HoldingClock.offset i)
  | .inr (.inr (.inr _)) => 3/10

theorem initial_physical : PhysicalMindState initialState := by
  constructor <;> intros <;> norm_num [mindActivity,mindTrace,initialState]

def initial : PhysicalState 2 2 Unit Unit := ⟨initialState,initial_physical⟩

def R (eps : ℝ) : PhysicalGlobalData 2 2 Unit Unit where
  data := (mind eps).drift
  regular := canonicalPresence_regular_of_primitives _
    (admitted (eps := 1) (by norm_num)).regular (Holding.presence_derivative_regular 10 10)
  rate_nonneg := fun _ ↦ by
    norm_num [mind,Holding.withClock,data,RationalMind.toInstance,EquationInstance.drift]
  start := initial
  driver := 0
  driver_zero := rfl
  driver_trace := fun _ _ _ ↦ rfl
  read := fun _ _ ↦ 0
  measurable := fun _ _ ↦ measurable_const
  nonnegative := fun _ _ _ _ ↦ le_rfl
  bounded := fun _ _ _ _ ↦ ⟨0,le_rfl,fun _ _ ↦ by simp⟩
  pause := fun c ↦ if c then 1/100 else 1
  pause_pos := by intro c; cases c <;> norm_num
  reads := (mind eps).reads

theorem R_initial (eps : ℝ) : (R eps).state 0=initialState := physicalGlobal_state_zero _
theorem R_input (eps t : ℝ) : (R eps).input t=0 := rfl

abbrev ref (eps : ℝ) (H : ℝ≥0) := ResponsivePerturbation.reference (R eps) rfl H

def x (eps : ℝ) (i : Fin 2) (t : ℝ) : ℝ := mindActivity ((R eps).state t) i
def r (eps : ℝ) (i : Fin 2) (t : ℝ) : ℝ := mindTrace ((R eps).state t) i ()
def w (eps : ℝ) (i j : Fin 2) (t : ℝ) : ℝ := mindRelation ((R eps).state t) i j
def v (eps : ℝ) (i : Fin 2) (b : Fin 2) (t : ℝ) : ℝ :=
  mindValue ((R eps).state t) i b ()

def target (eps : ℝ) (i : Fin 2) (t : ℝ) : ℝ :=
  normalizedTarget 1 (1/100) (assembledInputs (R eps).data ((R eps).input t)
    ((R eps).pulse t) ((R eps).state t)) i

@[simp] theorem data_nu (eps : ℝ) : (R eps).data.activity.ν=1 := by
  norm_num [R,mind,Holding.withClock,data,RationalMind.toInstance,EquationInstance.drift]
@[simp] theorem data_sigma (eps : ℝ) : (R eps).data.activity.σ=1 := by
  norm_num [R,mind,Holding.withClock,data,RationalMind.toInstance,EquationInstance.drift]
@[simp] theorem data_g (eps : ℝ) : (R eps).data.activity.g=1/100 := by
  norm_num [R,mind,Holding.withClock,data,RationalMind.toInstance,EquationInstance.drift]
@[simp] theorem data_rate (eps : ℝ) : (R eps).data.rate ()=1 := by
  norm_num [R,mind,Holding.withClock,data,RationalMind.toInstance,EquationInstance.drift]

theorem initial_x (eps : ℝ) (i : Fin 2) : x eps i 0=3/10 := by
  rw [x,R_initial]
  rfl
theorem initial_r (eps : ℝ) (i : Fin 2) : r eps i 0=3/10 := by
  rw [r,R_initial]
  rfl
theorem initial_w (eps : ℝ) (i j : Fin 2) : w eps i j 0=0 := by
  rw [w,R_initial]
  rfl

theorem ref_target (eps : ℝ) (H : ℝ≥0) (i : Fin 2) {t : ℝ}
    (ht : t ∈ Icc 0 (H : ℝ)) : (ref eps H).target i t=target eps i t := by
  unfold LearningReference.target
  rw [ResponsivePerturbation.reference_state _ rfl H t ht,
    (ResponsivePerturbation.reference_input_mode _ rfl H t ht).1,
    (ResponsivePerturbation.reference_input_mode _ rfl H t ht).2]
  simp only [data_sigma,data_g,target]

end
end MindFormal.A695LearningValue.Helpful
