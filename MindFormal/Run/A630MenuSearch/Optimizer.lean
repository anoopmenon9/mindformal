import MindFormal.Run.A630MenuSearch.PathTests
import MindFormal.Equations.FirstCrossing
set_option linter.style.header false

namespace MindFormal.A630MenuSearch
noncomputable section
open Set
variable {N : ℕ} {g f : ℝ → Fin N → ℝ} {H : ℝ}

/-- Continuity makes every qualifying guard equal zero at an initially
unqualified first hit. This is proved from the paths, not assumed as a
winner or an enclosure. -/
theorem guard_eq_zero_at_first (S : NativeSearch g f 0 H)
    (initial : ∀ i, g 0 i < 0) {t : ℝ} (ht : t ∈ Icc 0 H)
    (before : ∀ s, 0 ≤ s → s < t → ∀ i, g s i < 0)
    (i : Fin N) (qual : 0 ≤ g t i) : g t i = 0 := by
  apply le_antisymm _ qual
  by_contra hn
  have hp : 0 < g t i := lt_of_not_ge hn
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc ht.1
    ((S.continuous_guard i).mono (Icc_subset_Icc le_rfl ht.2))
    ⟨(initial i).le, hp.le⟩
  have hst : s < t := lt_of_le_of_ne hs.2 (by
    intro h; subst s; exact hp.ne' he)
  exact (before s hs.1 hst i).ne he

def MaskedFractionWinner (mask : Fin N → Bool) (T z need : Fin N → ℝ)
    (i : Fin N) : Prop :=
  mask i = true ∧ need i < T i ∧
    (∀ j, mask j = true → need j < T j →
      climbFraction (T i) (z i) (need i) ≤ climbFraction (T j) (z j) (need j)) ∧
    (∀ j, mask j = true → need j < T j →
      climbFraction (T i) (z i) (need i) = climbFraction (T j) (z j) (need j) → i ≤ j)

/-- SF1.2's time/priority form follows from the native current-score rule
when every output starts strictly below the bar. -/
theorem initial_priority_path_iff (mask : Fin N → Bool) (bar : ℝ)
    (S : NativeSearch (fun t i ↦ if mask i then f t i - bar else -1) f 0 H)
    (initial : ∀ i, mask i = true → f 0 i < bar) (i : Fin N) :
    nativeChoice S = some i ↔ ∃ t ∈ Icc 0 H, mask i = true ∧ bar ≤ f t i ∧
      (∀ s, 0 ≤ s → s < t → ∀ j, mask j = true → f s j < bar) ∧
      (∀ j, mask j = true → bar ≤ f t j → i ≤ j) := by
  have init (j) : (if mask j then f 0 j - bar else -1) < 0 := by
    cases hm : mask j with
    | false => norm_num
    | true => simpa only [ite_true, sub_neg] using initial j hm
  have qualifies (t) (j) : 0 ≤ (if mask j then f t j - bar else -1) ↔
      mask j = true ∧ bar ≤ f t j := by cases hm : mask j <;> simp [sub_nonneg]
  have equal (t) (ht : t ∈ Icc 0 H)
      (before : ∀ s, 0 ≤ s → s < t → ∀ j,
        (if mask j then f s j - bar else -1) < 0) (j)
      (hq : 0 ≤ (if mask j then f t j - bar else -1)) : f t j = bar := by
    have hm := ((qualifies t j).mp hq).1
    have he := guard_eq_zero_at_first S init ht before j hq
    simpa only [hm, ite_true, sub_eq_zero] using he
  constructor
  · intro h
    obtain ⟨t, he⟩ := (nativeChoice_some_iff S i).mp h
    obtain ⟨ht0, htH, hq⟩ := S.attained t i he
    obtain ⟨hi, hqi⟩ := (qualifies t i).mp hq
    refine ⟨t, ⟨ht0, htH⟩, hi, hqi, ?_, ?_⟩
    · intro s hs hst j hj
      have hh := S.earliest t i he s hs hst j
      simpa only [hj, ite_true, sub_neg] using hh
    · intro j hj hqj
      have hgj := (qualifies t j).mpr ⟨hj, hqj⟩
      exact S.priority t i he j hgj
        ((equal t ⟨ht0, htH⟩ (S.earliest t i he) j hgj).trans
          (equal t ⟨ht0, htH⟩ (S.earliest t i he) i hq).symm)
  · rintro ⟨t, ht, hi, hqi, before, priority⟩
    have hq := (qualifies t i).mpr ⟨hi, hqi⟩
    have hb (s) (hs : 0 ≤ s) (hst : s < t) (j) :
        (if mask j then f s j - bar else -1) < 0 := by
      cases hm : mask j with
      | false => norm_num
      | true => simpa only [ite_true, sub_neg] using before s hs hst j hm
    apply (nativeChoice_some_iff S i).mpr
    refine ⟨t, (native_event_iff S i).mpr ⟨ht.1, ht.2, hq, hb, ?_, ?_⟩⟩
    · intro j hj
      rw [equal t ht hb j hj, equal t ht hb i hq]
    · intro j hj _
      exact priority j ((qualifies t j).mp hj).1 ((qualifies t j).mp hj).2

/-- SF1.7 on its expressly held branch. Complete targets are fixed, but
unreachable rivals and non-output pool contents are retained. The scalar
read is only required to have its stated finite activity requirement.
The finite horizon is explicit; an attained limiting equality is never
invented. Initially qualified/released cases use `choice_path_iff`. -/
theorem held_fraction_choice_iff (mask : Fin N → Bool) (bar ν : ℝ)
    (T z need : Fin N → ℝ) (hν : 0 < ν)
    (hs : ∀ i, mask i = true → z i < need i)
    (S : NativeSearch (fun t i ↦ if mask i then f t i - bar else -1) f 0 H)
    (calibration : ∀ t ∈ Icc 0 H, ∀ i, mask i = true →
      (bar ≤ f t i ↔ need i ≤ referenceActivity ν (T i) (z i) t))
    (i : Fin N) :
    nativeChoice S = some i ↔ MaskedFractionWinner mask T z need i ∧
      passageTime ν (T i) (z i) (need i) ≤ H := by
  have qual (t : ℝ) (ht : t ∈ Icc 0 H) (j : Fin N) :
      0 ≤ (if mask j then f t j - bar else -1) ↔
        mask j = true ∧ need j ≤ referenceActivity ν (T j) (z j) t := by
    cases hm : mask j with
    | false => simp
    | true => simp only [ite_true, sub_nonneg, true_and, calibration t ht j hm]
  have initial (hH : 0 ≤ H) (j : Fin N) :
      (if mask j then f 0 j - bar else -1) < 0 := by
    apply lt_of_not_ge
    intro h
    obtain ⟨hm, hq⟩ := (qual 0 ⟨le_rfl, hH⟩ j).mp h
    rw [referenceActivity_zero] at hq
    exact (hs j hm).not_ge hq
  have scores (t : ℝ) (ht : t ∈ Icc 0 H)
      (before : ∀ s, 0 ≤ s → s < t → ∀ j,
        (if mask j then f s j - bar else -1) < 0) (j : Fin N)
      (hq : 0 ≤ (if mask j then f t j - bar else -1)) : f t j = bar := by
    have hm := ((qual t ht j).mp hq).1
    have he := guard_eq_zero_at_first S (initial (ht.1.trans ht.2)) ht before j hq
    simpa only [hm, ite_true, sub_eq_zero] using he
  constructor
  · intro hit
    obtain ⟨t, he⟩ := (nativeChoice_some_iff S i).mp hit
    obtain ⟨ht0, htH, hq⟩ := S.attained t i he
    obtain ⟨hi, hqi⟩ := (qual t ⟨ht0, htH⟩ i).mp hq
    have reach : need i < T i := by
      by_contra hn
      exact (unreachable_reference hν (hs i hi) (le_of_not_gt hn) ht0).not_ge hqi
    have time : t = passageTime ν (T i) (z i) (need i) := by
      apply le_antisymm _ ((qualification_iff hν (hs i hi) reach).mp hqi)
      by_contra hn
      have hp := (passageTime_pos hν (hs i hi) reach).le
      have hpt := lt_of_not_ge hn
      have hq' := (qual _ ⟨hp, hpt.le.trans htH⟩ i).mpr
        ⟨hi, (referenceActivity_at_passage hν (hs i hi) reach).ge⟩
      exact (S.earliest t i he _ hp hpt i).not_ge hq'
    have least (j : Fin N) (hj : mask j = true) (hr : need j < T j) :
        passageTime ν (T i) (z i) (need i) ≤ passageTime ν (T j) (z j) (need j) := by
      by_contra hn
      have hp := (passageTime_pos hν (hs j hj) hr).le
      have hpt : passageTime ν (T j) (z j) (need j) < t := by rw [time]; exact lt_of_not_ge hn
      have hq' := (qual _ ⟨hp, hpt.le.trans htH⟩ j).mpr
        ⟨hj, (referenceActivity_at_passage hν (hs j hj) hr).ge⟩
      exact (S.earliest t i he _ hp hpt j).not_ge hq'
    refine ⟨⟨hi, reach, fun j hj hr ↦
      (passageTime_le_iff_fraction hν (hs i hi) reach (hs j hj) hr).mp (least j hj hr), ?_⟩,
      time ▸ htH⟩
    intro j hj hr hf
    have hqt : need j ≤ referenceActivity ν (T j) (z j) t := by
      apply (qualification_iff hν (hs j hj) hr).mpr
      rw [time]
      exact (passageTime_le_iff_fraction hν (hs j hj) hr (hs i hi) reach).mpr hf.ge
    have hqj := (qual t ⟨ht0, htH⟩ j).mpr ⟨hj, hqt⟩
    exact S.priority t i he j hqj
      ((scores t ⟨ht0, htH⟩ (S.earliest t i he) j hqj).trans
        (scores t ⟨ht0, htH⟩ (S.earliest t i he) i hq).symm)
  · rintro ⟨⟨hi, reach, least, priority⟩, hH⟩
    let t := passageTime ν (T i) (z i) (need i)
    have ht : t ∈ Icc 0 H := ⟨(passageTime_pos hν (hs i hi) reach).le, hH⟩
    have hqi := (qual t ht i).mpr ⟨hi, (referenceActivity_at_passage hν (hs i hi) reach).ge⟩
    have before : ∀ s, 0 ≤ s → s < t → ∀ j,
        (if mask j then f s j - bar else -1) < 0 := by
      intro s hs0 hst j
      apply lt_of_not_ge
      intro hq
      obtain ⟨hj, hjq⟩ := (qual s ⟨hs0, hst.le.trans ht.2⟩ j).mp hq
      by_cases hr : need j < T j
      · have ho := (passageTime_le_iff_fraction hν (hs i hi) reach (hs j hj) hr).mpr
          (least j hj hr)
        exact hst.not_ge (ho.trans ((qualification_iff hν (hs j hj) hr).mp hjq))
      · exact (unreachable_reference hν (hs j hj) (le_of_not_gt hr) hs0).not_ge hjq
    apply (nativeChoice_some_iff S i).mpr
    refine ⟨t, (native_event_iff S i).mpr ⟨ht.1, ht.2, hqi, before, ?_, ?_⟩⟩
    · intro j hqj
      rw [scores t ht before j hqj, scores t ht before i hqi]
    · intro j hqj _
      obtain ⟨hj, hjq⟩ := (qual t ht j).mp hqj
      have hr : need j < T j := by
        by_contra hn
        exact (unreachable_reference hν (hs j hj) (le_of_not_gt hn) ht.1).not_ge hjq
      apply priority j hj hr
      apply le_antisymm (least j hj hr)
      exact (passageTime_le_iff_fraction hν (hs j hj) hr (hs i hi) reach).mp
        ((qualification_iff hν (hs j hj) hr).mp hjq)

theorem held_optimizer_iff (mask : Fin N → Bool) (bar ν : ℝ)
    (T z need U : Fin N → ℝ) (hν : 0 < ν)
    (hs : ∀ i, mask i = true → z i < need i)
    (S : NativeSearch (fun t i ↦ if mask i then f t i - bar else -1) f 0 H)
    (calibration : ∀ t ∈ Icc 0 H, ∀ i, mask i = true →
      (bar ≤ f t i ↔ need i ≤ referenceActivity ν (T i) (z i) t)) :
    (∃ i, nativeChoice S = some i ∧ ∀ j, mask j = true → U j ≤ U i) ↔
      ∃ i, MaskedFractionWinner mask T z need i ∧
        passageTime ν (T i) (z i) (need i) ≤ H ∧
        ∀ j, mask j = true → U j ≤ U i := by
  simp_rw [held_fraction_choice_iff mask bar ν T z need hν hs S calibration]
  constructor
  · rintro ⟨i, ⟨hw, ht⟩, hu⟩
    exact ⟨i, hw, ht, hu⟩
  · rintro ⟨i, hw, ht, hu⟩
    exact ⟨i, ⟨hw, ht⟩, hu⟩

end
end MindFormal.A630MenuSearch
