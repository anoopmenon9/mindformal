import MindFormal.Example.ReceiptTiming.Mind
import MindFormal.Run.ReceiptTiming.World

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory

inductive Arm where
  | lateGood | lateBad | steady
  deriving DecidableEq

instance : Fintype Arm where
  elems := {.lateGood,.lateBad,.steady}
  complete := by intro x; cases x <;> simp

attribute [local instance] Classical.decEq Classical.propDecidable

structure Preparation where
  nb : ℕ
  nw : ℕ
  na : ℕ
  nb_pos : 0 < nb
  nw_pos : 0 < nw
  na_pos : 0 < na

def Preparation.Hb (P : Preparation) : ℝ := 10*P.nb
def Preparation.Hw (P : Preparation) : ℝ := 10*P.nw
def Preparation.Ha (P : Preparation) : ℝ := 10*P.na
def Preparation.S (P : Preparation) : ℝ := P.Hb+P.Hw+P.Ha
/-- The horizon includes the endpoint act and its half-unit returned packet. -/
def Preparation.H (P : Preparation) : ℝ := P.S+11

def trainingReward : ℝ := 2/5*Real.exp (7/25)

theorem trainingReward_pos : 0 < trainingReward := by unfold trainingReward; positivity

def mainReward (arm : Arm) (t : ℝ) : ℝ :=
  match arm with
  | .lateGood => if t<5 then 1/5 else 4/5
  | .lateBad => if t<5 then 4/5 else 1/5
  | .steady => 1/2

theorem mainReward_measurable (arm : Arm) : Measurable (mainReward arm) := by
  cases arm
  · exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const
  · exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const
  · exact measurable_const

theorem mainReward_bounds (arm : Arm) (t : ℝ) :
    0 < mainReward arm t ∧ mainReward arm t ≤ 1 := by
  cases arm <;> simp only [mainReward] <;> first | (split_ifs <;> norm_num) | norm_num

def preparationReward (P : Preparation) (γ t : ℝ) : ℝ :=
  if t<P.Hb then trainingReward else if P.Hb+P.Hw≤t then 8/25 else γ

def preparationCue (P : Preparation) (t : ℝ) (i : Content) : ℝ :=
  if t<P.Hb then (if i=b then 1 else 0)
  else if P.Hb+P.Hw≤t then (if i=a then 1 else 0) else 0

def demonstration (P : Preparation) (p : ℝ × FiniteActionHistory Content) : Prop :=
  0 ≤ p.1 ∧ p.1 < P.S ∧ ConditionalRoutes.windowLabel 0 0 b p.2

def mainWindow (P : Preparation) (p : ℝ × FiniteActionHistory Content) : Prop :=
  P.S ≤ p.1 ∧ p.1 < P.S+10

def ownUse (P : Preparation) (p : ℝ × FiniteActionHistory Content) : Prop :=
  ConditionalRoutes.windowLabel P.S P.S a p.2

def endpointReturn (P : Preparation) (i : Content)
    (p : ℝ × FiniteActionHistory Content) : Prop :=
  P.S+10 < p.1 ∧ p.1 < P.S+10+1/2 ∧
    ConditionalRoutes.windowLabel (P.S+10) (P.S+10) i p.2

theorem demonstration_measurable (P : Preparation) : MeasurableSet {p | demonstration P p} :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_const).inter
      ((ConditionalRoutes.windowLabel_measurable 0 0 b).preimage measurable_snd))

theorem mainWindow_measurable (P : Preparation) : MeasurableSet {p | mainWindow P p} :=
  (measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_const)

theorem ownUse_measurable (P : Preparation) : MeasurableSet {p | ownUse P p} :=
  (ConditionalRoutes.windowLabel_measurable P.S P.S a).preimage measurable_snd

theorem endpointReturn_measurable (P : Preparation) (i : Content) :
    MeasurableSet {p | endpointReturn P i p} :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_const).inter
      ((ConditionalRoutes.windowLabel_measurable (P.S+10) (P.S+10) i).preimage measurable_snd))

def receiptReward (P : Preparation) (arm : Arm) (γ : ℝ)
    (p : ℝ × FiniteActionHistory Content) : ℝ :=
  if demonstration P p then preparationReward P γ p.1
  else if mainWindow P p ∧ ownUse P p then mainReward arm (p.1-P.S) else γ

def receiptCost (P : Preparation) (γ : ℝ) (p : ℝ × FiniteActionHistory Content) : ℝ :=
  if mainWindow P p ∧ ownUse P p then 1/100 else γ

def receiptCue (P : Preparation) (p : ℝ × FiniteActionHistory Content) (i : Content) : ℝ :=
  if demonstration P p then preparationCue P p.1 i
  else if mainWindow P p then
    (if ownUse P p then (if i=a then 1 else 0) else (if i=b then 1 else 0)) else 0

/-- The literal received stream. Primary activities receive εK while III
receives K through κ. Preparation and endpoint labels have distinct returns. -/
def receivedInput (P : Preparation) (arm : Arm) (ε γ : ℝ)
    (p : ℝ × FiniteActionHistory Content) (i : Content) : ℝ :=
  if i=2 then ε*receiptReward P arm γ p
  else if i=3 then ε*receiptCost P γ p
  else receiptCue P p i+preparationPacket ε P.S p i+
    (if endpointReturn P i p then ε^2 else 0)

theorem preparationReward_measurable (P : Preparation) (γ : ℝ) :
    Measurable (preparationReward P γ) :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_const measurable_id)
      measurable_const measurable_const)

theorem preparationCue_measurable (P : Preparation) (i : Content) :
    Measurable (fun t ↦ preparationCue P t i) :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_const measurable_id)
      measurable_const measurable_const)

theorem receiptReward_measurable (P : Preparation) (arm : Arm) (γ : ℝ) :
    Measurable (receiptReward P arm γ) :=
  Measurable.ite (demonstration_measurable P)
    ((preparationReward_measurable P γ).comp measurable_fst)
    (Measurable.ite ((mainWindow_measurable P).inter (ownUse_measurable P))
      ((mainReward_measurable arm).comp (measurable_fst.sub_const P.S)) measurable_const)

theorem receiptCost_measurable (P : Preparation) (γ : ℝ) :
    Measurable (receiptCost P γ) :=
  Measurable.ite ((mainWindow_measurable P).inter (ownUse_measurable P))
    measurable_const measurable_const

theorem receiptCue_measurable (P : Preparation) (i : Content) :
    Measurable (fun p ↦ receiptCue P p i) :=
  Measurable.ite (demonstration_measurable P)
    ((preparationCue_measurable P i).comp measurable_fst)
    (Measurable.ite (mainWindow_measurable P)
      (Measurable.ite (ownUse_measurable P) measurable_const measurable_const)
      measurable_const)

theorem receivedInput_measurable (P : Preparation) (arm : Arm) (ε γ : ℝ) :
    Measurable (receivedInput P arm ε γ) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i=2
  · simpa only [receivedInput,hi,ite_true] using
      (receiptReward_measurable P arm γ).const_mul ε
  by_cases hj : i=3
  · simpa only [receivedInput,ite_eq_right hi,ite_eq_left hj] using
      (receiptCost_measurable P γ).const_mul ε
  · have hend : Measurable (fun p : ℝ × FiniteActionHistory Content ↦
        if endpointReturn P i p then ε^2 else 0) :=
      Measurable.ite (endpointReturn_measurable P i) measurable_const measurable_const
    have hm := ((receiptCue_measurable P i).add
        ((measurable_pi_apply i).comp (preparationPacket_measurable ε P.S))).add
          hend
    convert hm using 1
    funext p
    simp only [receivedInput,ite_eq_right hi,ite_eq_right hj,
      Pi.add_apply,Function.comp_apply]

theorem receiptReward_bounds (P : Preparation) (arm : Arm) {γ : ℝ} (hγ : 0 ≤ γ)
    (p : ℝ × FiniteActionHistory Content) :
    0 ≤ receiptReward P arm γ p ∧ receiptReward P arm γ p ≤ trainingReward+1+γ := by
  have ht := trainingReward_pos
  have hm := mainReward_bounds arm (p.1-P.S)
  unfold receiptReward preparationReward
  split_ifs <;> constructor <;> linarith

theorem receiptCost_bounds (P : Preparation) {γ : ℝ} (hγ : 0 ≤ γ)
    (p : ℝ × FiniteActionHistory Content) :
    0 ≤ receiptCost P γ p ∧ receiptCost P γ p ≤ 1+γ := by
  unfold receiptCost
  split_ifs <;> constructor <;> linarith

theorem receiptCue_bounds (P : Preparation) (p : ℝ × FiniteActionHistory Content) (i : Content) :
    0 ≤ receiptCue P p i ∧ receiptCue P p i ≤ 1 := by
  unfold receiptCue preparationCue
  split_ifs <;> norm_num

def inputCap (ε γ : ℝ) : ℝ := 2+ε*(trainingReward+1+γ)+2*ε^2

theorem receivedInput_bounds (P : Preparation) (arm : Arm) {ε γ : ℝ}
    (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (p : ℝ × FiniteActionHistory Content) (i : Content) :
    0 ≤ receivedInput P arm ε γ p i ∧ receivedInput P arm ε γ p i ≤ inputCap ε γ := by
  have hr := receiptReward_bounds P arm hγ p
  have hc := receiptCost_bounds P hγ p
  have hq := receiptCue_bounds P p i
  have hp := preparationPacket_bounds ε P.S p i
  have ht := trainingReward_pos
  unfold receivedInput inputCap
  split_ifs <;> constructor <;> nlinarith [sq_nonneg ε,
    mul_nonneg hε hr.1,mul_nonneg hε hc.1,
    mul_nonneg hε (sub_nonneg.mpr hr.2),
    mul_nonneg hε (sub_nonneg.mpr hc.2)]

variable {Ω : Type*} [MeasurableSpace Ω]

def world (P : Preparation) (arm : Arm) {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ)
    (G : EquationGround Ω Source) : ConstructedWorld (mind ε) G :=
  boundedHistoryWorld (mind ε) G rfl (receivedInput P arm ε γ)
    (receivedInput_measurable P arm ε γ) (inputCap ε γ)
    (by unfold inputCap; have := trainingReward_pos; positivity)
    (receivedInput_bounds P arm hε.le hγ.le)

end
end MindFormal.ReceiptTiming
