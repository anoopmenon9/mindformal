import MindFormal.Equations.FiniteRaceTransfer

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CashDirect
noncomputable section
open Set

/-- A raised-bar deadline supplies a binary hit without any strict pair gap.
In particular an error-band query cannot be interpreted as a timeout. -/
theorem delayed_binary {N : ℕ} (mask : Fin N → Bool) (bar ν D e a r H : ℝ)
    (targets needs : Fin N → ℝ) (score : ℝ → Fin N → ℝ)
    (S : NativeSearch (fun t i ↦ if mask i then score t i-bar else -1) score r H)
    (hra : r ≤ a) (hH : a+D ≤ H)
    (before : ∀ t, r≤t → t<a → ∀ i, mask i=true → score t i<bar)
    (enc : ∀ t ∈ Icc a (a+D), ∀ i, mask i=true →
      |score t i-(referenceActivity ν (targets i) 0 (t-a)+bar-needs i)|≤e)
    (w : Fin N) (hw : mask w=true) (hD : 0≤D)
    (deadline : needs w+e≤referenceActivity ν (targets w) 0 D) :
    ∃ t ∈ Icc a (a+D), ∃ j, mask j=true ∧ S.event=some (t,j) := by
  have hq : 0≤(if mask w then score (a+D) w-bar else -1) := by
    rw [ite_eq_left hw]
    have hh := (abs_le.mp (enc (a+D) ⟨by linarith,le_rfl⟩ w hw)).1
    rw [add_sub_cancel_left] at hh
    linarith
  obtain ⟨t,j,hit,htD⟩ := native_qualified_by S ⟨by linarith,hH⟩ w hq
  obtain ⟨hrt,_,hj⟩ := S.attained t j hit
  have hjm : mask j=true := by
    split_ifs at hj with hm
    · exact hm
    · norm_num at hj
  rw [ite_eq_left hjm] at hj
  have hat : a≤t := by
    by_contra hh
    linarith [before t hrt (lt_of_not_ge hh) j hjm]
  exact ⟨t,⟨hat,htD⟩,j,hjm,hit⟩

/-- The whole raised/lowered race after a quiet delay. Its release is the
actual preceding event's release; every enabled rival is tested. -/
theorem delayed_first {N : ℕ} (mask : Fin N → Bool) (bar ν D e a r H : ℝ)
    (targets needs : Fin N → ℝ) (score : ℝ → Fin N → ℝ)
    (S : NativeSearch (fun t i ↦ if mask i then score t i-bar else -1) score r H)
    (hra : r ≤ a) (hH : a+D ≤ H) (hν : 0<ν) (he : 0≤e)
    (hn : ∀ i, mask i=true → e<needs i)
    (before : ∀ t, r≤t → t<a → ∀ i, mask i=true → score t i<bar)
    (enc : ∀ t ∈ Icc a (a+D), ∀ i, mask i=true →
      |score t i-(referenceActivity ν (targets i) 0 (t-a)+bar-needs i)|≤e)
    (w : Fin N) (hw : mask w=true) (hD : 0≤D)
    (deadline : needs w+e≤referenceActivity ν (targets w) 0 D)
    (pairs : ∀ j, j≠w → mask j=true → 0<targets j →
      (needs w+e)*targets j<(needs j-e)*targets w) :
    ∃ t ∈ Icc a (a+D), S.event=some (t,w) := by
  have hnw : 0<needs w+e := by linarith [hn w hw]
  have hreach : needs w+e<targets w := by
    by_contra h
    exact (not_lt_of_ge deadline) (unreachable_reference hν hnw (le_of_not_gt h) hD)
  have hT := hnw.trans hreach
  let U := passageTime ν (targets w) 0 (needs w+e)
  have hU0 : 0≤U := (passageTime_pos hν hnw hreach).le
  have hUD : U≤D := (qualification_iff hν hnw hreach).mp deadline
  have hwin : referenceActivity ν (targets w) 0 U=needs w+e :=
    referenceActivity_at_passage hν hnw hreach
  have hq : 0≤(if mask w then score (a+U) w-bar else -1) := by
    rw [ite_eq_left hw]
    have hh := (abs_le.mp (enc (a+U) ⟨by linarith,by linarith⟩ w hw)).1
    rw [add_sub_cancel_left,hwin] at hh
    linarith
  obtain ⟨t,j,hit,htU⟩ := native_qualified_by S
    ⟨by linarith,by linarith⟩ w hq
  obtain ⟨hrt,htH,hj⟩ := S.attained t j hit
  have hjm : mask j=true := by
    split_ifs at hj with hm
    · exact hm
    · norm_num at hj
  rw [ite_eq_left hjm] at hj
  have hat : a≤t := by
    by_contra hh
    linarith [before t hrt (lt_of_not_ge hh) j hjm]
  have hjw : j=w := by
    by_contra hne
    have href : referenceActivity ν (targets j) 0 (t-a)<needs j-e := by
      by_cases hTj : 0<targets j
      · have hcross : referenceActivity ν (targets j) 0 U*targets w=
            (needs w+e)*targets j := by
          rw [←hwin]
          unfold referenceActivity
          ring
        have hp := pairs j hne hjm hTj
        have hu : referenceActivity ν (targets j) 0 U<needs j-e := by nlinarith
        exact ((referenceActivity_strictMono hν hTj).monotone (by linarith)).trans_lt hu
      · exact unreachable_reference hν (sub_pos.mpr (hn j hjm))
          ((le_of_not_gt hTj).trans (sub_pos.mpr (hn j hjm)).le) (by linarith)
    have hh := (abs_le.mp (enc t ⟨hat,by linarith⟩ j hjm)).2
    linarith
  subst j
  exact ⟨t,⟨hat,by linarith⟩,hit⟩

end
end MindFormal.CashDirect
