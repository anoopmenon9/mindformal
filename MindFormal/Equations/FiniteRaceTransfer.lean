import MindFormal.Equations.NativeComparison
import MindFormal.Equations.FirstCrossing
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set

/-- The finite raised/lowered inner test with one computed score error per port.
Scores need only be enclosed by the independently computed held curves on the whole search window.
The native event is derived, with all masked outputs tested. -/
theorem native_finite_inner_coordinates {N : ℕ} (mask : Fin N → Bool) (bar ν H : ℝ)
    (e target need : Fin N → ℝ) (score : ℝ → Fin N → ℝ)
    {r : ℝ} (S : NativeSearch (fun t i ↦ if mask i then score t i - bar else -1) score r H)
    (hr : r = 0)
    (hν : 0 < ν) (hH : 0 ≤ H) (he : ∀ j, 0 ≤ e j) (hn : ∀ j, e j < need j)
    (enclosure : ∀ t ∈ Icc (0 : ℝ) H, ∀ j,
      |score t j - (referenceActivity ν (target j) 0 t + bar - need j)| ≤ e j)
    (w : Fin N) (hw : mask w = true)
    (deadline : need w + e w ≤ referenceActivity ν (target w) 0 H)
    (pairs : ∀ j, j ≠ w → mask j = true → 0 < target j →
      (need w + e w) * target j < (need j - e j) * target w) :
    ∃ t ∈ Icc (0 : ℝ) H, S.event = some (t, w) := by
  subst r
  have hnw : 0 < need w + e w := by linarith [hn w, he w]
  have hreach : need w + e w < target w := by
    by_contra hh
    exact (not_lt_of_ge deadline) (unreachable_reference hν hnw (le_of_not_gt hh) hH)
  have hT : 0 < target w := hnw.trans hreach
  let U := passageTime ν (target w) 0 (need w + e w)
  have hU0 : 0 ≤ U := (passageTime_pos hν hnw hreach).le
  have hUH : U ≤ H := (qualification_iff hν hnw hreach).mp deadline
  have hwin : referenceActivity ν (target w) 0 U = need w + e w :=
    referenceActivity_at_passage hν hnw hreach
  have hq : 0 ≤ (if mask w then score U w - bar else -1) := by
    rw [ite_eq_left hw]
    have hh := (abs_le.mp (enclosure U ⟨hU0,hUH⟩ w)).1
    rw [hwin] at hh
    linarith
  obtain ⟨t,j,hit,htU⟩ := native_qualified_by S ⟨hU0,hUH⟩ w hq
  obtain ⟨ht0,htH,hj⟩ := S.attained t j hit
  have hjmask : mask j = true := by
    split_ifs at hj with hm
    · exact hm
    · norm_num at hj
  rw [ite_eq_left hjmask] at hj
  have hjw : j = w := by
    by_contra hne
    have href : referenceActivity ν (target j) 0 t < need j - e j := by
      by_cases hTj : 0 < target j
      · have hcross : referenceActivity ν (target j) 0 U * target w =
            (need w + e w) * target j := by
          rw [← hwin]
          unfold referenceActivity
          ring
        have hp := pairs j hne hjmask hTj
        have hbound : referenceActivity ν (target j) 0 U < need j - e j := by nlinarith
        exact ((referenceActivity_strictMono hν hTj).monotone htU).trans_lt hbound
      · exact unreachable_reference hν (sub_pos.mpr (hn j))
          ((le_of_not_gt hTj).trans (sub_pos.mpr (hn j)).le) ht0
    have hh := (abs_le.mp (enclosure t ⟨ht0,htH⟩ j)).2
    linarith
  subst j
  exact ⟨t,⟨ht0,htH⟩,hit⟩

/-- RT1.7's finite raised/lowered inner test. Scores need only be enclosed
by the independently computed held curves on the whole search window.
The native event is derived, with all masked outputs tested. -/
theorem native_finite_inner {N : ℕ} (mask : Fin N → Bool) (bar ν H e : ℝ)
    (target need : Fin N → ℝ) (score : ℝ → Fin N → ℝ)
    (S : NativeSearch (fun t i ↦ if mask i then score t i - bar else -1) score 0 H)
    (hν : 0 < ν) (hH : 0 ≤ H) (he : 0 ≤ e) (hn : ∀ j, e < need j)
    (enclosure : ∀ t ∈ Icc (0 : ℝ) H, ∀ j,
      |score t j - (referenceActivity ν (target j) 0 t + bar - need j)| ≤ e)
    (w : Fin N) (hw : mask w = true)
    (deadline : need w + e ≤ referenceActivity ν (target w) 0 H)
    (pairs : ∀ j, j ≠ w → mask j = true → 0 < target j →
      (need w + e) * target j < (need j - e) * target w) :
    ∃ t ∈ Icc (0 : ℝ) H, S.event = some (t, w) := by
  exact native_finite_inner_coordinates mask bar ν H (fun _ ↦ e) target need score S rfl
    hν hH (fun _ ↦ he) hn enclosure w hw deadline pairs

/-- The weak outer test with one computed score error per port.
An actual winner must pass its lowered deadline and its lowered-versus-raised
cross-product inequalities. Initial
strict nonqualification follows from e < need, so release overshoots are not
mistaken for first contacts. -/
theorem native_finite_outer_coordinates {N : ℕ} (mask : Fin N → Bool) (bar ν H : ℝ)
    (e target need : Fin N → ℝ) (score : ℝ → Fin N → ℝ)
    {r : ℝ} (S : NativeSearch (fun t i ↦ if mask i then score t i - bar else -1) score r H)
    (hr : r = 0)
    (hν : 0 < ν) (hn : ∀ j, e j < need j)
    (enclosure : ∀ t ∈ Icc (0 : ℝ) H, ∀ j,
      |score t j - (referenceActivity ν (target j) 0 t + bar - need j)| ≤ e j)
    {t : ℝ} {w : Fin N} (hit : S.event = some (t, w)) :
    need w - e w ≤ referenceActivity ν (target w) 0 H ∧
    ∀ j, mask j = true → 0 < target j →
      (need w - e w) * target j ≤ (need j + e j) * target w := by
  subst r
  obtain ⟨ht0,htH,hq⟩ := S.attained t w hit
  have hw : mask w = true := by
    split_ifs at hq with hm
    · exact hm
    · norm_num at hq
  rw [ite_eq_left hw] at hq
  have hlow := (abs_le.mp (enclosure t ⟨ht0,htH⟩ w)).2
  have hwref : need w - e w ≤ referenceActivity ν (target w) 0 t := by linarith
  have hreach : need w - e w < target w := by
    by_contra hh
    exact (not_lt_of_ge hwref) (unreachable_reference hν (sub_pos.mpr (hn w))
      (le_of_not_gt hh) ht0)
  have hT : 0 < target w := (sub_pos.mpr (hn w)).trans hreach
  have hstart : ∀ j, (if mask j then score 0 j - bar else -1) < 0 := by
    intro j
    split_ifs
    · have hh := (abs_le.mp (enclosure 0 ⟨le_rfl,ht0.trans htH⟩ j)).2
      rw [referenceActivity_zero] at hh
      linarith [hn j]
    · norm_num
  have hc := (native_guard_contact S w hit hstart).2
  refine ⟨hwref.trans ((referenceActivity_strictMono hν hT).monotone htH),?_⟩
  intro j hj hTj
  have hscore := hc j
  rw [ite_eq_left hj] at hscore
  have hhi := (abs_le.mp (enclosure t ⟨ht0,htH⟩ j)).1
  have hjref : referenceActivity ν (target j) 0 t ≤ need j + e j := by linarith
  have hcross : referenceActivity ν (target j) 0 t * target w =
      referenceActivity ν (target w) 0 t * target j := by unfold referenceActivity; ring
  nlinarith [mul_le_mul_of_nonneg_right hwref hTj.le,
    mul_le_mul_of_nonneg_right hjref hT.le]

/-- RT1.7's weak outer test. An actual winner must pass its lowered
deadline and its lowered-versus-raised cross-product inequalities. Initial
strict nonqualification follows from e < need, so release overshoots are not
mistaken for first contacts. -/
theorem native_finite_outer {N : ℕ} (mask : Fin N → Bool) (bar ν H e : ℝ)
    (target need : Fin N → ℝ) (score : ℝ → Fin N → ℝ)
    (S : NativeSearch (fun t i ↦ if mask i then score t i - bar else -1) score 0 H)
    (hν : 0 < ν) (hn : ∀ j, e < need j)
    (enclosure : ∀ t ∈ Icc (0 : ℝ) H, ∀ j,
      |score t j - (referenceActivity ν (target j) 0 t + bar - need j)| ≤ e)
    {t : ℝ} {w : Fin N} (hit : S.event = some (t, w)) :
    need w - e ≤ referenceActivity ν (target w) 0 H ∧
    ∀ j, mask j = true → 0 < target j →
      (need w - e) * target j ≤ (need j + e) * target w := by
  exact native_finite_outer_coordinates mask bar ν H (fun _ ↦ e) target need score S rfl
    hν hn enclosure hit

/-- The finite deferral test checks every enabled output at the horizon.
Nonpositive targets stay unreachable; positive targets are increasing. -/
theorem native_finite_deferral {N : ℕ} (mask : Fin N → Bool) (bar ν H e : ℝ)
    (target need : Fin N → ℝ) (score : ℝ → Fin N → ℝ)
    (S : NativeSearch (fun t i ↦ if mask i then score t i - bar else -1) score 0 H)
    (hν : 0 < ν) (hn : ∀ j, e < need j)
    (enclosure : ∀ t ∈ Icc (0 : ℝ) H, ∀ j,
      |score t j - (referenceActivity ν (target j) 0 t + bar - need j)| ≤ e)
    (deadline : ∀ j, mask j = true → referenceActivity ν (target j) 0 H + e < need j) :
    S.event = none := by
  apply (native_none_iff S).mpr
  intro t ht j
  split_ifs with hj
  · have hh := (abs_le.mp (enclosure t ht j)).2
    have href : referenceActivity ν (target j) 0 t < need j - e := by
      by_cases hT : 0 < target j
      · have hm := (referenceActivity_strictMono hν hT).monotone ht.2
        linarith [deadline j hj]
      · exact unreachable_reference hν (sub_pos.mpr (hn j))
          ((le_of_not_gt hT).trans (sub_pos.mpr (hn j)).le) ht.1
    linarith
  · norm_num

end
end MindFormal
