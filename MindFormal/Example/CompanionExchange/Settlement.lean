import MindFormal.Example.CompanionExchange.Initial

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionExchange
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ReceiptTiming RetainedClock
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {ε : ℝ} {K : Fin 2 → ℝ} {hε : 0 < ε} {hε1 : ε ≤ 1}
  {hK : ∀ j, K j ∈ Icc (0 : ℝ) 1}
  {B : PairSource → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {r : PrimitiveGroup.NativeContinuation (exchangeGroup hε hε1 hK) hB}
  {L : r.Regulator} {ω : Ω}

/-- Settlement reads both actual requests. The result includes compatible
returns, compatible retention and each orientation of an unmatched pair. -/
theorem allocation_after_test (P : ∀ j, NativeSample L ω j) (w : Fin 2 → Content)
    (hm : ∀ j, ((completeExchange L).observed.records 11 ω j false).val.val 1 =
      (10, Sum.inl (w j))) {t : ℝ} (ht : t ∈ Ioc 10 (11 : ℝ)) :
    allocation (fun j ↦ actionPast t (r.records 11 ω j false).val) =
      if w 0 = a ∧ w 1 = a then true
      else if w 0 = b ∧ w 1 = b then false else true := by
  let : DecidableEq Content := fun i k ↦ Classical.propDecidable (i = k)
  let E := completeExchange L
  let h : Requests := fun j ↦ actionPast t (E.observed.records 11 ω j false).val
  have h0 (j : Fin 2) : (h j).val 0 = (0, Sum.inl a) := by
    change (if ((E.observed.records 11 ω j false).val.val 0).1 < t then
      (E.observed.records 11 ω j false).val.val 0 else emptyActionSlot Content) = _
    rw [(P j).initial_act false]
    simp only [show (0 : ℝ) < t by linarith [ht.1], ite_true]
  have h1 (j : Fin 2) : (h j).val 1 = (10, Sum.inl (w j)) := by
    change (if ((E.observed.records 11 ω j false).val.val 1).1 < t then
      (E.observed.records 11 ω j false).val.val 1 else emptyActionSlot Content) = _
    rw [hm j]
    simp only [ht.1, ite_true]
  have h2 (j : Fin 2) : ((h j).val 2).2 = Sum.inr () := by
    have hr := A678NativeEncounter.release_next E 11 ω j false 1 10 (w j) (hm j)
    change E.observed.nativeRelease 11 ω j false 2 = 10 + ((10 : ℚ) : ℝ) at hr
    norm_num at hr
    change (if ((E.observed.records 11 ω j false).val.val 2).1 < t then
      (E.observed.records 11 ω j false).val.val 2 else emptyActionSlot Content).2 = _
    rw [E.observed.native_record_slot]
    cases he : (E.observed.nativeSearch 11 ω j false 2).event with
    | none => simp [emptyActionSlot]
    | some p =>
      have ha := (E.observed.nativeSearch 11 ω j false 2).attained p.1 p.2 he
      rw [hr] at ha
      have hn : ¬p.1 < t := by linarith [ht.2, ha.1]
      simp only [hn, ite_false, emptyActionSlot]
  have hn (j : Fin 2) : nextIndex (h j) = 2 := by
    have hle : nextIndex (h j) ≤ 2 := by
      unfold nextIndex
      exact Nat.find_min' _ (h2 j)
    have ha : ((h j).val (nextIndex (h j))).2 = Sum.inr () := by
      unfold nextIndex
      exact Nat.find_spec (exists_empty (h j))
    have hz : nextIndex (h j) ≠ 0 := by
      intro hz
      rw [hz, h0 j] at ha
      cases ha
    have ho : nextIndex (h j) ≠ 1 := by
      intro ho
      rw [ho, h1 j] at ha
      cases ha
    omega
  change allocation h = _
  simp [allocation, hn, allocationAfter, h0, h1, a, b]

end
end MindFormal.CompanionExchange
