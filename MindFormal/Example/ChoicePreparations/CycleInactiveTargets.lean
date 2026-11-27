import MindFormal.Example.ChoicePreparations.CycleInactive

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Cycle
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

theorem inputs_eq (u q : Fin 6 → ℝ) (s : MindState (Fin 6) 2 Unit Unit) (i : Fin 6) :
    assembledInputs mind.drift u q s i =
      max (drive (u i) (q i) (mindValue s i) + mindTrace s i ()/1000 +
        ∑ j, mindRelation s i j * mindActivity s j) 0 := by
  simp [assembledInputs, rawInput, mind, EquationInstance.drift, data,
    RationalMind.toInstance, positivePartTransform, oneContentDriftData, div_eq_mul_inv, mul_comm]

theorem relation_upper {s : MindState (Fin 6) 2 Unit Unit} (hs : InBox s) (i j : Fin 6) :
    mindRelation s i j ≤ (initialLink i j : ℝ)+1/50 := by
  have h := (abs_le.mp (hs.2.2.1 i j)).2
  rw [start_arrays.2.2.2] at h
  linarith

/-- An unoffered cyclic row has two inhibitory entries, and each of
P/N/Z has its derived .003 row bound. Every input and pulse mode remains. -/
theorem unoffered_support {s : MindState (Fin 6) 2 Unit Unit} (hs : InBox s)
    (m : Fin 3) (q : Fin 6 → ℝ) (hq : ∀ i, q i ∈ ({0,1}:Set ℝ))
    (hother : ∀ i j : Fin 6, 3 ≤ i.val → |mindRelation s i j| ≤ 3/1000)
    (i : Fin 6) (hi : i ∉ offered m) :
    assembledInputs mind.drift (input m) q s i ≤ 1/10 := by
  have hu : input m i = 0 := by simp [input, hi]
  have hd := (drive_bounds (u := 0) (hq i) (mindValue s i)).2
  have hr := (hs.2.1 i ()).2
  have hp : (∑ j, mindRelation s i j * mindActivity s j) ≤ 73/1000 := by
    by_cases hi3 : 3 ≤ i.val
    · calc
        _ ≤ ∑ _j : Fin 6, (3/1000:ℝ)*(901/1000) := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul ((le_abs_self _).trans (hother i j hi3)) (hs.1 j).2
            (hs.1 j).1 (by norm_num)
        _ ≤ _ := by norm_num
    · calc
        _ ≤ ∑ j : Fin 6, max ((initialLink i j:ℝ)+1/50) 0 * (901/1000) := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul ((relation_upper hs i j).trans (le_max_left _ _))
            (hs.1 j).2 (hs.1 j).1 (le_max_right _ _)
        _ ≤ _ := by
          fin_cases i <;> norm_num [initialLink, Fin.sum_univ_succ] at *
  rw [inputs_eq, hu]
  apply max_le
  · linarith
  · norm_num

theorem unoffered_target {s : MindState (Fin 6) 2 Unit Unit} (hs : InBox s)
    (m : Fin 3) (q : Fin 6 → ℝ) (hq : ∀ i, q i ∈ ({0,1}:Set ℝ))
    (hother : ∀ i j : Fin 6, 3 ≤ i.val → |mindRelation s i j| ≤ 3/1000)
    (i : Fin 6) (hi : i ∉ offered m) :
    normalizedTarget 1 (1/10) (assembledInputs mind.drift (input m) q s) i = 0 := by
  let J := assembledInputs mind.drift (input m) q s
  have hJ (j : Fin 6) : 0 ≤ J j := by rw [show J j = _ from inputs_eq _ _ _ j]; positivity
  have hpool : 1 ≤ pool 1 J := by
    unfold pool
    linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) ↦ hJ j)]
  have hsup : J i ≤ 1/10 := unoffered_support hs m q hq hother i hi
  have hfrac : J i / pool 1 J ≤ 1/10 := by
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hpool)).mpr
    nlinarith
  exact max_eq_right (sub_nonpos.mpr hfrac)

variable {Ω : Type*} [MeasurableSpace Ω]
variable (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (m : Fin 3)
variable {z : Ω} (hz : (experiment G hG m).own.data.toPhysicalNoiseData.Good z)
variable (hb : ∀ t ∈ Icc (0:ℝ) (3/10), InBox (((experiment G hG m).supportHistory z).state t))
variable (hn : ∀ t ∈ Icc (0:ℝ) (3/10), ∀ c,
      |((experiment G hG m).supportHistory z).driver t.toNNReal c| < allowance c)

include hz hb hn

theorem inactive_target {t : ℝ} (ht : t ∈ Icc (0:ℝ) (3/10)) (i : Fin 6)
    (hi : i ∉ offered m) : ((experiment G hG m).supportHistory z).target i t = 0 := by
  let D := (experiment G hG m).supportHistory z
  have hother (j k : Fin 6) (hj : 3 ≤ j.val) :=
    (other_row_bound G hG m hz hb hn ht j k hj).le
  change normalizedTarget mind.drift.activity.σ mind.drift.activity.g
    (assembledInputs mind.drift (D.input t) (D.pulse t) (D.state t)) i = 0
  rw [run_input G hG m hz]
  have hσ : mind.drift.activity.σ = 1 := by
    norm_num [mind, EquationInstance.drift, data, RationalMind.toInstance]
  have hg : mind.drift.activity.g = 1/10 := by
    norm_num [mind, EquationInstance.drift, data, RationalMind.toInstance]
  rw [hσ, hg]
  exact unoffered_target (hb t ht) m (D.pulse t) (D.pulse_mem t) hother i hi

/-- The full reflected activity, not its expectation, is small for every
unoffered content on the common event. -/
theorem inactive_activity {t : ℝ} (ht : t ∈ Icc (0:ℝ) (3/10)) (i : Fin 6)
    (hi : i ∉ offered m) :
    ((experiment G hG m).supportHistory z).x t i ≤ 6/10000000 := by
  let D := (experiment G hG m).supportHistory z
  have hc : D.targetConv i t = 0 := by
    unfold PhysicalGlobalData.targetConv
    rw [physicalGlobal_state_zero D]
    change expConv _ (mindActivity start.val i) (D.target i) t = 0
    rw [start_arrays.1, expConv_eq]
    have hi0 : (∫ w in (0:ℝ)..t, Real.exp (-D.data.activity.ν*(t-w))*D.target i w) = 0 := by
      calc
        _ = ∫ _w in (0:ℝ)..t, (0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro w hw
          rw [uIcc_of_le ht.1] at hw
          have hzT : D.target i w = 0 :=
            inactive_target G hG m hz hb hn ⟨hw.1, hw.2.trans ht.2⟩ i hi
          dsimp only
          rw [hzT, mul_zero]
        _ = 0 := by simp
    rw [hi0]
    ring
  have he := D.activity_near_targetConv i (ϖ := 3/10000000) (t1 := 3/10)
    (fun s hs ↦ (hn s hs (.inr (.inl i))).le) t ht
  rw [hc, sub_zero] at he
  change mindActivity (D.state t) i ≤ _
  linarith [le_abs_self (mindActivity (D.state t) i)]

/-- Native IV cannot create an unoffered pulse: its awareness guard is
strictly negative throughout the same prefix. -/
theorem inactive_focus {t : ℝ} (ht : t ∈ Icc (0:ℝ) (3/10)) (i : Fin 6)
    (hi : i ∉ offered m) : ((experiment G hG m).supportHistory z).pulse t i = 0 := by
  let D := (experiment G hG m).supportHistory z
  change nativeFocusPulse (D.native t true) t i = 0
  unfold nativeFocusPulse
  split_ifs with he
  · obtain ⟨k, s, hs, hst, _⟩ := he
    have ha := ((D.native t true).search k).attained s i hs
    have h0 : 0 ≤ s := (mul_nonneg (Nat.cast_nonneg k)
      (D.native t true).positive_pause.le).trans (native_event_time_lower _ k s i hs)
    have hx := inactive_activity G hG m hz hb hn ⟨h0, hst.trans ht.2⟩ i hi
    have hg := ha.2.2
    change 0 ≤ PhysicalNativeReads.guards mind.reads true (D.realPath s) i at hg
    simp only [PhysicalNativeReads.guards, ContinuousMap.coe_mk, ite_true, le_min_iff,
      sub_nonneg] at hg
    have haw := hg.1
    change (data.awarenessBar:ℝ) ≤ D.x s i at haw
    norm_num [data] at haw
    linarith
  · rfl

end
end MindFormal.ChoicePreparations.Cycle
