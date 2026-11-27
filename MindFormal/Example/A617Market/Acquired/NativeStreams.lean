import MindFormal.Example.A617Market.Acquired.ActualNative
import MindFormal.Example.A617Market.Acquired.PreparationReference

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A617Market.Acquired
noncomputable section
open Set MeasureTheory MindFormal.ReceiptTiming
attribute [local instance] Classical.decEq Classical.propDecidable

def streamK (P : Preparation) (arm : Arm) (γ : ℝ)
    (p : ℝ × FiniteActionHistory Content) : Fin 2 → ℝ :=
  fun d ↦ if d=0 then receiptReward P arm γ p else receiptCost P γ p

def streamU (P : Preparation) (ε : ℝ)
    (p : ℝ × FiniteActionHistory Content) : Content → ℝ :=
  fun i ↦ receiptCue P p i+preparationPacket ε P.S p i+
    if endpointReturn P i p then ε^2 else 0

def inputPast (h : FiniteActionHistory Content) (t : ℝ) :
    ℝ × FiniteActionHistory Content := (max t 0,actionPast (max t 0) h)

theorem received_factored (P : Preparation) (arm : Arm) (ε γ : ℝ)
    (p : ℝ × FiniteActionHistory Content) :
    receivedInput P arm ε γ p=factoredInput ε (streamK P arm γ p) (streamU P ε p) := by
  ext i
  fin_cases i <;> simp [receivedInput,factoredInput,streamK,streamU]

theorem streamK_bound (P : Preparation) (arm : Arm) {γ : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (p : ℝ × FiniteActionHistory Content) :
    ‖streamK P arm γ p‖ ≤ 3+trainingReward := by
  have hr := receiptReward_bounds P arm hγ p
  have hc := receiptCost_bounds P hγ p
  apply (pi_norm_le_iff_of_nonneg (by have := trainingReward_pos; positivity)).mpr
  intro d
  rw [Real.norm_eq_abs]
  unfold streamK
  split_ifs
  · rw [abs_of_nonneg hr.1]; linarith
  · rw [abs_of_nonneg hc.1]; linarith [trainingReward_pos]

theorem streamU_bound (P : Preparation) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (p : ℝ × FiniteActionHistory Content) : ‖streamU P ε p‖ ≤ 3+trainingReward := by
  apply (pi_norm_le_iff_of_nonneg (by have := trainingReward_pos; positivity)).mpr
  intro i
  have hc := receiptCue_bounds P p i
  have hp := preparationPacket_bounds ε P.S p i
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  unfold streamU
  split_ifs <;> constructor <;> nlinarith [trainingReward_pos]

theorem first_opens_demonstration (P : Preparation) (h : FiniteActionHistory Content)
    (he : h.val 0=(0,Sum.inl b)) {t : ℝ} (ht : 0 < t) (htS : t < P.S) :
    demonstration P (inputPast h t) := by
  have hp : (actionPast t h).val 0=(0,Sum.inl b) := by
    simp only [actionPast,he,ht,ite_true]
  refine ⟨by simpa only [inputPast,max_eq_left ht.le] using ht.le,
    by simpa only [inputPast,max_eq_left ht.le] using htS,0,?_,?_⟩ <;>
    simp only [inputPast,max_eq_left ht.le,hp,mem_Icc,le_refl,and_self]

variable {Ω : Type*} [MeasurableSpace Ω]

theorem actual_first_slot (P : Preparation) (arm : Arm) {ε γ : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (G : EquationGround Ω Source)
    (hG : CompletedEquationGround G) (ω : Ω) :
    ((actualFinite P arm hε hγ G hG ω).coupledHistory false).val.val 0=(0,Sum.inl b) := by
  exact ((experiment P arm hε hγ G hG).support_record_event_iff
    ⟨P.H,P.horizon_positive.le⟩ false 0 ω 0 b).mpr
      (actual_first_b P arm hε hγ G hG ω)

theorem actual_input_factored (P : Preparation) (arm : Arm) {ε γ : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (G : EquationGround Ω Source)
    (hG : CompletedEquationGround G) (ω : Ω)
    (hgood : (experiment P arm hε hγ G hG).own.data.toPhysicalNoiseData.Good ω) (t : ℝ) :
    let D := actualFinite P arm hε hγ G hG ω
    D.world.input (D.coupledHistory false).val t=
      factoredInput ε (streamK P arm γ (inputPast (D.coupledHistory false).val t))
        (streamU P ε (inputPast (D.coupledHistory false).val t)) := by
  let D := actualFinite P arm hε hγ G hG ω
  change (if (experiment P arm hε hγ G hG).own.data.toPhysicalNoiseData.Good ω
    then receivedInput P arm ε γ (inputPast (D.coupledHistory false).val t) else 0)=_
  rw [ite_eq_left hgood]
  exact received_factored P arm ε γ _

end
end MindFormal.A617Market.Acquired
