import MindFormal.Example.CompanionNativeSupport.ReleaseBounds
import MindFormal.Equations.CompanionNativeSupport.ReleaseClock
set_option linter.style.header false

namespace MindFormal.CompanionNativeSupport.ReleaseDeadline
noncomputable section
open Set A705SupportPrograms
open A617PaperConsumers.Formation (Billed billedRow)
attribute [local instance] Classical.decEq Classical.propDecidable

variable (R : PhysicalGlobalData 6 2 Unit Unit)
  (hd : R.data = canonicalPresenceData (Shared.mind Shared.amplitude).drift)
  (hs : R.state 0 = A617PaperConsumers.Formation.start.val)
  (hr : R.reads = (Shared.mind Shared.amplitude).reads)
  (hu : ∀ t ∈ Icc (0 : ℝ) horizon, R.input t = cue)
  (hn : ∀ t ∈ Icc (0 : ℝ) horizon, ∀ d : Billed, |R.driver t.toNNReal (billedRow d)| ≤ radius)

include hr in
theorem focus_guard (t : ℝ) (i : Fin 6) :
    R.reads.guards true (R.realPath t) i = R.x t i-1/5 := by
  rw [hr]
  norm_num [Shared.mind, Shared.base, A617PaperConsumers.Formation.base,
    RationalMind.toInstance, PhysicalNativeReads.guards, RationalMind.readMap,
    physicalReadState, linearForm_apply, linearRead_apply, PhysicalGlobalData.x,
    PhysicalGlobalData.state, PhysicalGlobalData.realPath, Fin.sum_univ_succ]
  linarith

include hd hs hu hn in
theorem cue_rival_activity {t : ℝ} (ht : t ∈ Icc (0 : ℝ) horizon)
    (i : Fin 6) (hi : i ≠ 2) : R.x t i ≤ 2*radius := by
  have hh := R.activity_from_bounds i le_rfl ht.1 (lo := 0) (hi := 0)
    (b := radius) (by norm_num) (by norm_num) le_rfl (by norm_num [radius])
    (fun s hs' ↦ by
      rw [(cue_targets R hd hs hu hn ⟨hs'.1.le,hs'.2.trans ht.2⟩).2 i hi]
      exact ⟨le_rfl,le_rfl⟩)
    (fun s hs' ↦ by
      simpa only [Real.toNNReal_zero,R.driver_zero,Pi.zero_apply,sub_zero,billedRow]
        using hn s ⟨hs'.1,hs'.2.trans ht.2⟩ (.inr (.inl i)))
  have hx0 : mindActivity (R.state 0) i = 0 := Shared.start_activity R hs i
  rw [hx0] at hh
  change mindActivity (R.state t) i ≤ 2*radius
  simpa [referenceActivity] using hh.2

include hd hs hu hn in
theorem cue_C_activity {t : ℝ} (ht : t ∈ Icc (1 / 100 : ℝ) horizon) :
    35/100 < R.x t 2 := by
  have hh := R.activity_from_bounds 2 le_rfl (by linarith [ht.1])
    (lo := 3/5) (hi := 1) (b := radius)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [radius])
    (fun s hs' ↦ ⟨(cue_targets R hd hs hu hn ⟨hs'.1.le,hs'.2.trans ht.2⟩).1,
      ((assembledTarget_bounds R.data (R.input s) (R.pulse s) (R.state s) 2).2).le.trans
        (by linarith [R.data.activity.g_pos])⟩)
    (fun s hs' ↦ by
      simpa only [Real.toNNReal_zero,R.driver_zero,Pi.zero_apply,sub_zero,billedRow]
        using hn s ⟨hs'.1,hs'.2.trans ht.2⟩ (.inr (.inl 2)))
  have he : Real.exp (-100*t) ≤ 2/5 := by
    apply (Real.exp_le_exp.mpr (show -100*t ≤ -1 by linarith [ht.1])).trans
    rw [Real.exp_neg,inv_eq_one_div]
    apply (div_le_iff₀ (Real.exp_pos 1)).mpr
    nlinarith [Real.exp_one_gt_d9]
  have hx0 : mindActivity (R.state 0) 2 = 0 := Shared.start_activity R hs 2
  rw [(Shared.physical_constants R hd).1,hx0] at hh
  norm_num [referenceActivity,radius] at hh
  change 35/100 < mindActivity (R.state t) 2
  rw [neg_mul] at he
  nlinarith [hh.1]

include hd hs hr hu hn in
theorem cue_native_guards (c : Bool) :
    (∀ i, R.reads.guards c (R.realPath 0) i < 0) ∧
    (∀ t ∈ Icc (0 : ℝ) horizon, ∀ i, i ≠ 2 → R.reads.guards c (R.realPath t) i < 0) ∧
    (∀ t ∈ Icc (1 / 100 : ℝ) horizon, 0 ≤ R.reads.guards c (R.realPath t) 2) := by
  cases c
  · simp only [Shared.action_guard R hr]
    refine ⟨?_,?_,?_⟩
    · intro i
      rw [Shared.start_activity R hs i,Shared.start_value R hs i 0,
        Shared.start_value R hs i 1]
      split_ifs <;> norm_num
    · intro t ht i hi
      have hx := cue_rival_activity R hd hs hu hn ht i hi
      have hp := abs_le.mp (cue_values R hd hs hu hn ht i 0)
      have hm := abs_le.mp (cue_values R hd hs hu hn ht i 1)
      split_ifs <;> norm_num [radius] at hx ⊢
      linarith
    · intro t ht
      have hx := cue_C_activity R hd hs hu hn ht
      have ht0 : t ∈ Icc (0 : ℝ) horizon := ⟨by linarith [ht.1],ht.2⟩
      have hp := abs_le.mp (cue_values R hd hs hu hn ht0 2 0)
      have hm := abs_le.mp (cue_values R hd hs hu hn ht0 2 1)
      norm_num
      linarith
  · simp only [focus_guard R hr]
    refine ⟨?_,?_,?_⟩
    · intro i
      rw [Shared.start_activity R hs i]
      norm_num
    · intro t ht i hi
      have hh := cue_rival_activity R hd hs hu hn ht i hi
      norm_num [radius] at hh ⊢
      linarith
    · intro t ht
      have hh := cue_C_activity R hd hs hu hn ht
      linarith

include hd hs hr hu hn in
/-- Both actual native races have precisely two C events; the second is
the first plus its own pause. Complete physical inequalities prove this pattern. -/
theorem cue_two_native_events (hp : ∀ c, R.pause c = 1 / 5) (c : Bool) :
    ∃ t, 0 < t ∧ t ≤ 1/100 ∧
      ((R.native horizon c).search 0).event = some (t,2) ∧
      ((R.native horizon c).search 1).event = some (t+1/5,2) ∧
      ∀ k, 2 ≤ k → ((R.native horizon c).search k).event = none := by
  have hg := cue_native_guards R hd hs hr hu hn c
  exact two_immediate_releases (R.native horizon c) (hp c) hg.1 hg.2.1 hg.2.2

end
end MindFormal.CompanionNativeSupport.ReleaseDeadline
