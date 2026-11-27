import MindFormal.Example.LeadConfidence.NativeContact
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set

/-- A common-qualified answer cannot exceed its bar before the existing first
native slot, even if a different output wins that slot. This is the activity
cap used while closing the full writer box. -/
theorem native_prequalification {N : ℕ} {guard score : ℝ → Fin N → ℝ}
    {release H a : ℝ} (S : NativeSearch guard score release H) (i : Fin N)
    (x : ℝ → ℝ) (hc : ContinuousOn x (Icc release H))
    (read : ∀ t ∈ Icc release H, 0 ≤ guard t i ↔ a ≤ x t)
    (start : x release < a) :
    ∀ t ∈ Icc release (S.event.elim H Prod.fst), x t ≤ a := by
  intro t ht
  cases he : S.event with
  | none =>
    simp only [he,Option.elim_none] at ht
    exact (lt_of_not_ge fun hx ↦ not_le_of_gt (S.deferred he t ht i) ((read t ht).mpr hx)).le
  | some p =>
    obtain ⟨hr,hh,_⟩ := S.attained p.1 p.2 he
    simp only [he,Option.elim_some] at ht
    rcases ht.2.lt_or_eq with hbefore | hcontact
    · exact (lt_of_not_ge fun hx ↦ not_le_of_gt (S.earliest p.1 p.2 he t ht.1 hbefore i)
        ((read t ⟨ht.1,hbefore.le.trans hh⟩).mpr hx)).le
    · have ht' : t=p.1 := hcontact
      subst t
      by_cases hx : a ≤ x p.1
      · have hz := firstContact_eq_zero hr (G := fun s ↦ x s-a)
          ((hc.mono (Icc_subset_Icc le_rfl hh)).sub continuousOn_const) (sub_neg.mpr start)
          (sub_nonneg.mpr hx) (fun s hs hsp ↦
            sub_neg.mpr (lt_of_not_ge fun hx' ↦ not_le_of_gt
              (S.earliest p.1 p.2 he s hs hsp i) ((read s ⟨hs,hsp.le.trans hh⟩).mpr hx')))
        exact (sub_eq_zero.mp hz).le
      · exact (not_le.mp hx).le

/-- The stop read from the existing slot is within the native search interval. -/
theorem native_cap_mem {N : ℕ} {guard score : ℝ → Fin N → ℝ}
    {release H : ℝ} (S : NativeSearch guard score release H) (hr : release ≤ H) :
    S.event.elim H Prod.fst ∈ Icc release H := by
  cases he : S.event with
  | none => exact ⟨hr,le_rfl⟩
  | some p => exact ⟨(S.attained p.1 p.2 he).1,(S.attained p.1 p.2 he).2.1⟩

end
end MindFormal.LeadConfidence
