import MindFormal.Example.A617Market.Prepared.EnclosureCoefficients
import MindFormal.Example.ReceiptTiming.MainReference

set_option linter.style.header false

namespace MindFormal.CompanionExchange
noncomputable section
open Set ReceiptTiming

/-- W2.1's action read omits activity. -/
def outputRead : C(NativeReadState 2 Unit, ℝ) :=
  RationalMind.readMap 0 (fun d _ ↦ if d = 0 then 1 else -1)

/-- All physical coefficients and all 28 original sources are retained. -/
def exchangeMind (ε : ℝ) : EquationInstance 4 2 Unit Unit Source :=
  { ReceiptTiming.mind ε with
    reads := { (ReceiptTiming.mind ε).reads with output := outputRead, actionBar := 1/2 } }

theorem exchangeAdmission {ε : ℝ} (hε : 0 < ε) : InstanceAdmission (exchangeMind ε) := by
  have h := RationalMind.readMap_properties (0 : ℚ)
    (fun d : Fin 2 ↦ fun _ : Unit ↦ if d = 0 then (1 : ℚ) else -1) (by norm_num)
  refine { ReceiptTiming.admission hε with
    output_bounded_lipschitz := fun _ _ ↦ ⟨_, h.1.lipschitzOnWith⟩
    output_lipschitz := h.1.locallyLipschitz
    output_growth := h.2.1
    output_activity_monotone := h.2.2.1
    output_value_monotone := h.2.2.2 }

def exchangeNoise (ε : ℝ) : ConstantInstanceNoise (exchangeMind ε) :=
  ⟨(ReceiptTiming.constantNoise ε).matrix, fun _ ↦ rfl⟩

def enteringValue (d : Fin 2) : ℝ := if d = 0 then 2 else 0

/-- The preparation is a declared entering state, not a training result. -/
def entering : PhysicalState 4 2 Unit Unit :=
  ⟨ReceiptTiming.heldState (fun _ ↦ enteringValue) 0, by
    constructor
    · intro i
      simp only [ReceiptTiming.heldState, referenceState, mindActivity, Sum.elim_inr,
        Sum.elim_inl]
      split_ifs <;> norm_num
    · intro i l
      simp only [ReceiptTiming.heldState, referenceState, mindTrace, Sum.elim_inr]
      split_ifs <;> norm_num⟩

theorem exchangeDrift (ε : ℝ) : (exchangeMind ε).drift = (ReceiptTiming.mind ε).drift := rfl

def output (s : MindState Content 2 Unit Unit) (i : Content) : ℝ :=
  mindValue s i 0 () - mindValue s i 1 ()

theorem outputRead_eq (ε : ℝ) (s : PhysicalState 4 2 Unit Unit) (i : Content) :
    (exchangeMind ε).reads.scores false s i = output s.val i := by
  simp [PhysicalNativeReads.scores, physicalReadState, exchangeMind, outputRead,
    RationalMind.readMap, linearRead_apply, Fin.sum_univ_two, output, sub_eq_add_neg]

end
end MindFormal.CompanionExchange
