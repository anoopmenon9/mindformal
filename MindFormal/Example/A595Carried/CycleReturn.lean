import MindFormal.Example.A595Carried.CycleWorld

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Cycle
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem reference_pause (b : Bool) : reference.pause b=1 := by
  norm_num [reference,InputProgram.nativeReference,mind,base,Source.withAttention,
    Source.withGain,Source.withDrive,data,RationalMind.toInstance]

theorem reference_event_complete (H : ℝ≥0) (k : ℕ) :
    ((reference.native H false).search k).event=
      if (k:ℝ)≤ H then some ((k:ℝ),0) else none := by
  split_ifs with hk
  · exact reference_actions H k hk
  · cases he : ((reference.native H false).search k).event with
    | none => rfl
    | some p =>
      have hl := native_event_time_lower (reference.native H false) k p.1 p.2 he
      rw [reference_pause,mul_one] at hl
      have ht := ((reference.native H false).search k).attained p.1 p.2 he
      exact False.elim (hk (hl.trans ht.2.1))

theorem reference_record_complete (H : ℝ≥0) (k : ℕ) :
    (nativeActionHistory (reference.native H false)).val k=
      if (k:ℝ)≤ H then ((k:ℝ),Sum.inl 0) else emptyActionSlot _ := by
  simp only [nativeActionHistory,reference_event_complete]
  split_ifs <;> rfl

theorem reference_past_slot {H : ℝ≥0} {t : ℝ} (ht : t∈Icc (0:ℝ) H) (k : ℕ) :
    (actionPast t (nativeActionHistory (reference.native H false))).val k=
      if (k:ℝ)<t then ((k:ℝ),Sum.inl 0) else emptyActionSlot _ := by
  change (if ((nativeActionHistory (reference.native H false)).val k).1<t
    then (nativeActionHistory (reference.native H false)).val k else emptyActionSlot _) = _
  rw [reference_record_complete]
  by_cases hkt : (k:ℝ)<t
  · have hkH := hkt.le.trans ht.2
    simp only [ite_eq_left hkH,ite_eq_left hkt]
  · by_cases hkH : (k:ℝ)≤ H
    · simp only [ite_eq_left hkH,ite_eq_right hkt]
    · simp only [ite_eq_right hkH,ite_eq_right hkt]
      split_ifs <;> rfl

/-- The deterministic input phases are consequences of the actual
strict-past native action record. Events at the interval endpoints keep
the old input; they have no effect on the ordinary drift integral. -/
theorem reference_input_phase (k : ℕ) {t : ℝ}
    (ht : t∈Ioo (k:ℝ) (k+1:ℝ)) :
    reference.input t=if Even k then ![101,100] else ![100,100] := by
  let H : ℝ≥0 := ⟨k+1,by positivity⟩
  have htH : t∈Icc (0:ℝ) H := ⟨(Nat.cast_nonneg k).trans ht.1.le,ht.2.le⟩
  let h := actionPast t (nativeActionHistory (reference.native H false))
  have occupied (l : ℕ) : (h.val l).2=Sum.inl 0 ↔ (l:ℝ)<t := by
    dsimp only [h]
    rw [reference_past_slot htH]
    split_ifs <;> simp_all [emptyActionSlot]
  have absent (l : ℕ) : (h.val l).2=Sum.inr () ↔ t≤ (l:ℝ) := by
    dsimp only [h]
    rw [reference_past_slot htH]
    split_ifs <;> simp_all [emptyActionSlot]
  have hh : high h ↔ Even k := by
    constructor
    · rintro ⟨l,hl,ho,ha⟩
      have hlr := (occupied l).mp ho
      have har := (absent (l+1)).mp ha
      have hlk : l<k+1 := by exact_mod_cast (hlr.trans ht.2)
      have hkl : k<l+1 := by exact_mod_cast (ht.1.trans_le har)
      have heq : l=k := by omega
      simpa only [heq] using hl
    · intro hk
      exact ⟨k,hk,(occupied k).mpr ht.1,(absent (k+1)).mpr (by exact_mod_cast ht.2.le)⟩
  rw [physicalGlobal_input_eq reference H t htH]
  change returned (actionPast (max t 0) ((reference.toFinite H).coupledHistory false).val)=_
  rw [max_eq_left htH.1,finite_history_native]
  change returned h=_
  simp only [returned,hh]

end
end MindFormal.A595Carried.Cycle
