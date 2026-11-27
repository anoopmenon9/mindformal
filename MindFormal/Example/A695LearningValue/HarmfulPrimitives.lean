import MindFormal.Example.A695LearningValue.HoldingReads
import MindFormal.Run.AccessibleOutcome.Coordinates
import MindFormal.Run.A695LearningValue.NativePulseBudget
import MindFormal.Run.ResponsivePerturbation.Reference
import MindFormal.Run.ActualWriting

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Harmful
noncomputable section
open Set MeasureTheory AccessibleOutcome
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord := CoordinateIndex (Fin 3) 2 Unit Unit
abbrev Sources := Noisy 3 2 Unit
abbrev SmallPause := {ρ : ℝ // 0 < ρ ∧ ρ ≤ 1/1000}

def data : RationalMind 3 2 Unit Unit Sources where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1
  g := 1/20
  β := 99/100
  η := fun _ ↦ 1
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1
  residue := fun _ ↦ 0
  presence := fun _ ↦ 1
  delivery := fun _ i ↦ if i=0 then 1 else 0
  response := fun b c ↦ if b=c then 1 else 0
  gainFloor := 1
  gainWeight := fun _ _ ↦ 0
  gainCap := 0
  sensed := Finset.univ
  primary := {0}
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun _ _ ↦ 0
  outputs := fun _ ↦ true
  awarenessBar := 1/40
  attentionBar := 0
  actionBar := 2
  pause := fun _ ↦ 1
  loading := fun c j ↦ if noisyIndex j=c then 1 else 0
  start := fun _ ↦ 0
  schedule := []

theorem data_admissible : data.Admissible := by decide +kernel

def eta (ρ : SmallPause) : ℝ := 1/(144*(1+3*(ρ:ℝ)))
def translation (ρ : SmallPause) (t : ℝ) : ℝ := 3*(1-Real.exp (-3*eta ρ*t))
def clock (ρ : SmallPause) (l : Fin 4) : ℝ := translation ρ ((l:ℕ)*(ρ:ℝ))
def choose (l : Fin 4) : Fin 3 := ⟨l.val%2,(Nat.mod_lt _ (by norm_num)).trans (by norm_num)⟩

def mind (eps : ℝ) (ρ : SmallPause) : EquationInstance 3 2 Unit Unit Sources :=
  Holding.withClock (data.toInstance data_admissible eps) 1 100 (eta ρ) ρ (-7)
    (clock ρ) choose

theorem eta_positive (ρ : SmallPause) : 0 < eta ρ := by
  unfold eta
  have hh := ρ.property.1
  positivity

theorem admitted {eps : ℝ} (heps : 0 < eps) (ρ : SmallPause) :
    InstanceAdmission (mind eps ρ) :=
  Holding.withClock_admitted _ (data.admission data_admissible heps)
    (by norm_num) (by norm_num) (eta_positive ρ) ρ.property.1 _ _ _

def constant (eps : ℝ) (ρ : SmallPause) : ConstantInstanceNoise (mind eps ρ) :=
  ⟨fun c j ↦ eps*data.loading c j,fun _ ↦ rfl⟩

def trough (ρ : SmallPause) : ℝ := (3/20)/(Real.exp (ρ:ℝ)+1)
def itemStart (ρ : SmallPause) : ℝ := Real.exp (ρ:ℝ)*trough ρ
def startActivity (ρ : SmallPause) (i : Fin 3) : ℝ := if i=2 then 1/2 else itemStart ρ
def input : Fin 3 → ℝ := fun i ↦ if i=2 then 3 else 0

theorem trough_positive (ρ : SmallPause) : 0 < trough ρ :=
  div_pos (by norm_num) (by linarith [Real.exp_pos (ρ:ℝ)])
theorem itemStart_positive (ρ : SmallPause) : 0 < itemStart ρ :=
  mul_pos (Real.exp_pos _) (trough_positive ρ)

def initialState (ρ : SmallPause) : MindState (Fin 3) 2 Unit Unit
  | .inl _ => 0
  | .inr (.inl i) => startActivity ρ i
  | .inr (.inr (.inl (i,b,_))) =>
      -3+(if b=0 then HoldingClock.offset i else -HoldingClock.offset i)
  | .inr (.inr (.inr (i,_))) => startActivity ρ i

theorem initial_physical (ρ : SmallPause) : PhysicalMindState (initialState ρ) := by
  have hh (i : Fin 3) : 0 ≤ startActivity ρ i := by
    unfold startActivity
    split_ifs
    · norm_num
    · exact (itemStart_positive ρ).le
  exact ⟨fun i ↦ hh i,fun i _ ↦ hh i⟩

def initial (ρ : SmallPause) : PhysicalState 3 2 Unit Unit :=
  ⟨initialState ρ,initial_physical ρ⟩

def R (eps : ℝ) (ρ : SmallPause) : PhysicalGlobalData 3 2 Unit Unit where
  data := (mind eps ρ).drift
  regular := canonicalPresence_regular_of_primitives _
    (admitted (eps := 1) (by norm_num) ρ).regular (Holding.presence_derivative_regular 1 100)
  rate_nonneg := fun _ ↦ by
    norm_num [mind,Holding.withClock,data,RationalMind.toInstance,EquationInstance.drift]
  start := initial ρ
  driver := 0
  driver_zero := rfl
  driver_trace := fun _ _ _ ↦ rfl
  read := fun _ _ ↦ input
  measurable := fun _ _ ↦ measurable_const
  nonnegative := fun _ _ _ _ i ↦ by simp [input]; split_ifs <;> norm_num
  bounded := fun _ _ _ _ ↦ ⟨3,by norm_num,fun _ _ ↦ by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    simp [input]
    split_ifs <;> norm_num⟩
  pause := fun c ↦ if c then (ρ:ℝ) else 1
  pause_pos := by
    intro c
    cases c
    · norm_num
    · exact ρ.property.1
  reads := (mind eps ρ).reads

theorem R_initial (eps : ℝ) (ρ : SmallPause) : (R eps ρ).state 0=initialState ρ :=
  physicalGlobal_state_zero _
theorem R_input (eps t : ℝ) (ρ : SmallPause) : (R eps ρ).input t=input := rfl

abbrev ref (eps : ℝ) (ρ : SmallPause) (H : ℝ≥0) :=
  ResponsivePerturbation.reference (R eps ρ) rfl H

def x (eps : ℝ) (ρ : SmallPause) (i : Fin 3) (t : ℝ) : ℝ :=
  mindActivity ((R eps ρ).state t) i
def r (eps : ℝ) (ρ : SmallPause) (i : Fin 3) (t : ℝ) : ℝ :=
  mindTrace ((R eps ρ).state t) i ()
def w (eps : ℝ) (ρ : SmallPause) (i j : Fin 3) (t : ℝ) : ℝ :=
  mindRelation ((R eps ρ).state t) i j
def v (eps : ℝ) (ρ : SmallPause) (i : Fin 3) (b : Fin 2) (t : ℝ) : ℝ :=
  mindValue ((R eps ρ).state t) i b ()

def target (eps : ℝ) (ρ : SmallPause) (i : Fin 3) (t : ℝ) : ℝ :=
  normalizedTarget 1 (1/20) (assembledInputs (R eps ρ).data ((R eps ρ).input t)
    ((R eps ρ).pulse t) ((R eps ρ).state t)) i

@[simp] theorem data_nu (eps : ℝ) (ρ : SmallPause) : (R eps ρ).data.activity.ν=1 := by
  norm_num [R,mind,Holding.withClock,data,RationalMind.toInstance,EquationInstance.drift]
@[simp] theorem data_sigma (eps : ℝ) (ρ : SmallPause) : (R eps ρ).data.activity.σ=1 := by
  norm_num [R,mind,Holding.withClock,data,RationalMind.toInstance,EquationInstance.drift]
@[simp] theorem data_g (eps : ℝ) (ρ : SmallPause) : (R eps ρ).data.activity.g=1/20 := by
  norm_num [R,mind,Holding.withClock,data,RationalMind.toInstance,EquationInstance.drift]
@[simp] theorem data_rate (eps : ℝ) (ρ : SmallPause) : (R eps ρ).data.rate ()=1 := by
  norm_num [R,mind,Holding.withClock,data,RationalMind.toInstance,EquationInstance.drift]

theorem initial_x (eps : ℝ) (ρ : SmallPause) (i : Fin 3) : x eps ρ i 0=startActivity ρ i := by
  rw [x,R_initial]
  rfl
theorem initial_r (eps : ℝ) (ρ : SmallPause) (i : Fin 3) : r eps ρ i 0=startActivity ρ i := by
  rw [r,R_initial]
  rfl
theorem initial_w (eps : ℝ) (ρ : SmallPause) (i j : Fin 3) : w eps ρ i j 0=0 := by
  rw [w,R_initial]
  rfl

end
end MindFormal.A695LearningValue.Harmful
