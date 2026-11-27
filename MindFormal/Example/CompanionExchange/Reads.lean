import MindFormal.Example.CompanionExchange.Pair

set_option linter.style.header false

namespace MindFormal.CompanionExchange
noncomputable section
open Set ReceiptTiming

theorem pair_action_score (j : Fin 2) (ε : ℝ)
    (z : MindState Content 2 Unit Unit) (hz : PhysicalMindState z) (i : Content) :
    (pairMind j ε).reads.scores false (physicalRetract z) i = output z i := by
  rw [show (pairMind j ε).reads = (exchangeMind ε).reads from rfl,
    outputRead_eq, physicalRetract_of_physical hz]

theorem pair_action_guard (j : Fin 2) (ε : ℝ)
    (z : MindState Content 2 Unit Unit) (hz : PhysicalMindState z) (i : Content) :
    (pairMind j ε).reads.guards false (physicalRetract z) i =
      if i < 2 then output z i - 1/2 else -1 := by
  change (if decide (i < 2) then
    (pairMind j ε).reads.scores false (physicalRetract z) i - (1/2 : ℝ) else -1) = _
  rw [pair_action_score j ε z hz]
  simp

theorem pair_focus_score (j : Fin 2) (ε : ℝ)
    (z : MindState Content 2 Unit Unit) (hz : PhysicalMindState z) (i : Content) :
    (pairMind j ε).reads.scores true (physicalRetract z) i = mindActivity z i := by
  simp [PhysicalNativeReads.scores, physicalReadState, pairMind, exchangeMind,
    ReceiptTiming.mind, RationalMind.toInstance, ReceiptTiming.data, RationalMind.readMap,
    linearRead_apply, physicalRetract_of_physical hz]

theorem pair_focus_guard (j : Fin 2) (ε : ℝ)
    (z : MindState Content 2 Unit Unit) (hz : PhysicalMindState z) (i : Content) :
    (pairMind j ε).reads.guards true (physicalRetract z) i =
      min (mindActivity z i - 1/5) (mindActivity z i - 3/10) := by
  change min (mindActivity (physicalRetract z).val i - ((1/5 : ℚ) : ℝ))
    ((pairMind j ε).reads.scores true (physicalRetract z) i - ((3/10 : ℚ) : ℝ)) = _
  rw [pair_focus_score j ε z hz, physicalRetract_of_physical hz]
  norm_num

theorem entering_output (i : Content) :
    output entering.val i = if i = a then 2 else if i = b then 1 else 0 := by
  fin_cases i <;> norm_num [output, entering, ReceiptTiming.heldState,
    referenceState, enteringValue, mindValue, a, b]

theorem entering_activity (i : Content) :
    mindActivity entering.val i = if i = a then 2/5 else 0 := by
  fin_cases i <;> norm_num [entering, ReceiptTiming.heldState,
    referenceState, mindActivity, a, b]

end
end MindFormal.CompanionExchange
