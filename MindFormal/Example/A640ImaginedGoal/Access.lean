import MindFormal.Example.A640ImaginedGoal.Clocks
import MindFormal.Example.A640ImaginedGoal.Signals
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640ImaginedGoal
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Coord → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {ε h : ℝ} {hε : 0 < ε} {hh : 0 < h} {hh1 : h ≤ 1}
  {k : Fin 2} {r : Native true hε (arm_bounds k).1 hh hh1 hB}

theorem access_first_field (L : r.Regulator) {ω : Ω}
    (R : SharpRealization (complete L) () ω) (he : r.path () 0 ω = initial true h)
    (H : ℝ≥0) {t : ℝ} (htH : t ≤ H) (ht : t ∈ Ioo 0 h) :
    assembledDrift R.path.data (R.path.input t) (R.path.pulse t) (R.path.state t) =
      field true (arm k) (after true) (onlyPulse 2) (R.path.state t) := by
  have htNN := Real.toNNReal_le_iff_le_coe.mpr htH
  have hf := initial_focus L H ω R he
  have ha := initial_action L H ω R he rfl
  have hu := input_after_action L H ω ha htNN
    (by rw [Real.toNNReal_of_nonneg ht.1.le]; change (0 : ℝ) < t; exact ht.1)
  have hm := mode_during_focus L H ω hf htNN t.toNNReal.coe_nonneg
    (by change (t.toNNReal : ℝ) < 0 + h
        rw [Real.toNNReal_of_nonneg ht.1.le]
        change t < 0 + h
        linarith [ht.2])
  rw [sharp_field L R t, R.input, R.mode, hu, hm]
  simp only [ite_true]

theorem access_second_field (L : r.Regulator) {ω : Ω}
    (R : SharpRealization (complete L) () ω) (he : r.path () 0 ω = initial true h)
    (H : ℝ≥0)
    (hg : (((complete L).observed.nativeSchedule H ω () true).search 1).event = some (h, 0))
    {t : ℝ} (htH : t ≤ H) (ht : t ∈ Ico h (2 * h)) :
    assembledDrift R.path.data (R.path.input t) (R.path.pulse t) (R.path.state t) =
      field true (arm k) (after true) (onlyPulse 0) (R.path.state t) := by
  have ht0 : 0 ≤ t := hh.le.trans ht.1
  have htNN := Real.toNNReal_le_iff_le_coe.mpr htH
  have ha := initial_action L H ω R he rfl
  have hu := input_after_action L H ω ha htNN
    (by rw [Real.toNNReal_of_nonneg ht0]; change (0 : ℝ) < t; linarith [ht.1])
  have hm := mode_during_focus L H ω hg htNN
    (by rw [Real.toNNReal_of_nonneg ht0]; change h ≤ t; exact ht.1)
    (by change (t.toNNReal : ℝ) < h + h
        rw [Real.toNNReal_of_nonneg ht0]
        change t < h + h
        linarith [ht.2])
  rw [sharp_field L R t, R.input, R.mode, hu, hm]

theorem access_next_release (L : r.Regulator) (H : ℝ≥0) (ω : Ω)
    {j : ℕ} {a : ℝ} {i : Fin 3}
    (he : (((complete L).observed.nativeSchedule H ω () true).search j).event = some (a, i))
    (ha : 0 ≤ a) : (complete L).observed.nativeRelease H ω () true (j + 1) = a + h := by
  unfold ObservedContinuation.nativeRelease
  rw [((complete L).observed.nativeSchedule H ω () true).next_release j a i he]
  change max (a + h) 0 = a + h
  exact max_eq_left (by linarith)

theorem access_goal_at_release (L : r.Regulator) {ω : Ω}
    (R : SharpRealization (complete L) () ω) (H : ℝ≥0) {j : ℕ} {a : ℝ}
    (ha : a ∈ Icc 0 (H : ℝ))
    (hrel : (complete L).observed.nativeRelease H ω () true j = a)
    (haw : 1 / 10 ≤ mindActivity (R.path.state a) 0) (hsafe : AccessSafe (R.path.state a)) :
    (((complete L).observed.nativeSchedule H ω () true).search j).event = some (a, 0) := by
  change ((complete L).observed.nativeSearch H ω () true j).event = _
  apply RetellingSeparation.event_at_release _ hrel ha.2 0
  · rw [native_focus_guard L H ω R ha]
    apply le_min (sub_nonneg.mpr haw)
    have hY := hsafe.2.2.2.2.2.1
    norm_num only [ite_true]
    linarith
  · intro i hi _
    rw [native_focus_score L H ω R ha, native_focus_score L H ω R ha]
    have hY := hsafe.2.2.2.2.2.1
    fin_cases i
    · exact False.elim (hi rfl)
    · change attentionScore true (R.path.state a) 1 < attentionScore true (R.path.state a) 0
      linarith [hsafe.2.2.2.2.2.2.1]
    · change attentionScore true (R.path.state a) 2 < attentionScore true (R.path.state a) 0
      linarith [hsafe.2.2.2.2.2.2.2]

theorem access_pre_drift {s : State} (hs : AccessSafe s) (k : Fin 2) :
    19 / 1000 ≤ mindActivity (field true (arm k) (after true) (onlyPulse 2) s) 0 := by
  have hx := hs.2.2.2.2.1
  fin_cases k
  · change 19 / 1000 ≤ target true 1 (after true) (onlyPulse 2) s 0 - mindActivity s 0
    linarith [hs.1]
  · change 19 / 1000 ≤ target true 3 (after true) (onlyPulse 2) s 0 - mindActivity s 0
    linarith [hs.2.1]

theorem access_hold_drift {s : State} (hs : AccessSafe s) (k : Fin 2) :
    19 / 1000 ≤ mindActivity (field true (arm k) (after true) (onlyPulse 0) s) 0 := by
  have hx := hs.2.2.2.2.1
  fin_cases k
  · change 19 / 1000 ≤ target true 1 (after true) (onlyPulse 0) s 0 - mindActivity s 0
    linarith [hs.2.2.1]
  · change 19 / 1000 ≤ target true 3 (after true) (onlyPulse 0) s 0 - mindActivity s 0
    linarith [hs.2.2.2.1]

theorem access_growth_before (L : r.Regulator) {ω : Ω}
    (R : SharpRealization (complete L) () ω) (he : r.path () 0 ω = initial true h)
    (H : ℝ≥0) (hH : (H : ℝ) = 2 * h) (hsmall : h ≤ 1 / 20000)
    (hbox : ∀ t ≤ H, (complete L).observed.path () t ω ∈ box)
    (hn : ∀ c (t : ℝ≥0), t ≤ H → |R.path.driver t c| ≤ h / 10000)
    (hsafe : ∀ t ∈ Icc 0 (H : ℝ), AccessSafe (R.path.state t)) :
    1 / 10 + 8 * h / 1000 < mindActivity (R.path.state h) 0 := by
  have hH' : (H : ℝ) ≤ 1 / 10000 := by linarith
  have hb : h / 10000 ≤ 1 / 10000 := by linarith
  have ht : h ∈ Icc 0 (H : ℝ) := by constructor <;> linarith
  have hg := coordinate_between L R (arm_bounds k).2 he H hH' (h / 10000) hb hbox hn ht
    (.inr (.inl 0)) (lo := 19 / 1000) (hi := 200) (by
      intro s hs
      have hsH : s ∈ Icc 0 (H : ℝ) := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have hcoarse := (abs_le.mp (sharp_bound L R (arm_bounds k).2 H hbox s hsH
        (.inr (.inl 0)))).2
      have hs0 := hsafe s hsH
      rw [access_first_field L R he H hsH.2 hs] at hcoarse ⊢
      exact ⟨access_pre_drift hs0 k, hcoarse⟩)
  rw [sharp_initial L R he] at hg
  have hgl := hg.1
  change 1 / 10 - h / 100 + 19 / 1000 * h - h / 10000 ≤
    mindActivity (R.path.state h) 0 at hgl
  linarith

theorem access_growth_after (L : r.Regulator) {ω : Ω}
    (R : SharpRealization (complete L) () ω) (he : r.path () 0 ω = initial true h)
    (H : ℝ≥0) (hH : (H : ℝ) = 2 * h) (hsmall : h ≤ 1 / 20000)
    (hbox : ∀ t ≤ H, (complete L).observed.path () t ω ∈ box)
    (hn : ∀ c (t : ℝ≥0), t ≤ H → |R.path.driver t c| ≤ h / 10000)
    (hsafe : ∀ t ∈ Icc 0 (H : ℝ), AccessSafe (R.path.state t))
    (hgoal : (((complete L).observed.nativeSchedule H ω () true).search 1).event = some (h, 0))
    {t : ℝ} (ht : t ∈ Icc h (2 * h)) : 1 / 10 < mindActivity (R.path.state t) 0 := by
  have hH' : (H : ℝ) ≤ 1 / 10000 := by linarith
  have hb : h / 10000 ≤ 1 / 10000 := by linarith
  have htH : t ∈ Icc 0 (H : ℝ) := by constructor <;> linarith [ht.1, ht.2]
  have hg := coordinate_between L R (arm_bounds k).2 he H hH' (h / 10000) hb hbox hn htH
    (.inr (.inl 0)) (lo := 19 / 1000) (hi := 200) (by
      intro s hs
      have hsH : s ∈ Icc 0 (H : ℝ) := ⟨hs.1.le, hs.2.le.trans htH.2⟩
      have hcoarse := (abs_le.mp (sharp_bound L R (arm_bounds k).2 H hbox s hsH
        (.inr (.inl 0)))).2
      have hs0 := hsafe s hsH
      by_cases hsh : s < h
      · rw [access_first_field L R he H hsH.2 ⟨hs.1, hsh⟩] at hcoarse ⊢
        exact ⟨access_pre_drift hs0 k, hcoarse⟩
      · have hs2 : s ∈ Ico h (2 * h) := ⟨not_lt.mp hsh, by linarith [hs.2, ht.2]⟩
        rw [access_second_field L R he H hgoal hsH.2 hs2] at hcoarse ⊢
        exact ⟨access_hold_drift hs0 k, hcoarse⟩)
  rw [sharp_initial L R he] at hg
  have hgl := hg.1
  change 1 / 10 - h / 100 + 19 / 1000 * t - h / 10000 ≤
    mindActivity (R.path.state t) 0 at hgl
  linarith [ht.1]

end
end MindFormal.A640ImaginedGoal
