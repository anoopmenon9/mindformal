import MindFormal.Example.A705SupportPrograms.PageBlank

set_option linter.style.header false
set_option linter.style.longLine false

/-! 25.7 part 2, `(PG3.3b)`: the blank silences every content, and at the probe the complete pool
drives the offered content between `.074` and `.21` and the taught address above the act bar by
the deadline, while the other address stays silent. -/
namespace MindFormal.A705SupportPrograms.Page
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

theorem sum_three {k k' : Fin 3} (hk : k ≠ 0) (hk' : k' ≠ 0) (hkk : k ≠ k') (f : Fin 3 → ℝ) :
    ∑ j, f j = f 0 + f k + f k' := by
  fin_cases k <;> fin_cases k' <;> simp_all [Fin.sum_univ_three]; all_goals ring

theorem exp_neg_three_lt : Real.exp (-3) < 498 / 10000 := by
  have h := PageBank.exp_neg_one_bound
  have he : Real.exp (-3) = Real.exp (-1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [he]
  have := pow_le_pow_left₀ (Real.exp_pos (-1)).le h.le 3
  exact this.trans_lt (by norm_num)

theorem exp_neg_seven_lt : Real.exp (-7) < 913 / 1000000 := by
  have h := PageBank.exp_neg_one_bound
  have he : Real.exp (-7) = Real.exp (-1) ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
  rw [he]
  have := pow_le_pow_left₀ (Real.exp_pos (-1)).le h.le 7
  exact this.trans_lt (by norm_num)

theorem exp_neg_five_lt : Real.exp (-5) < 68 / 10000 := by
  have h := PageBank.exp_neg_one_bound
  have he : Real.exp (-5) = Real.exp (-1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  rw [he]
  have := pow_le_pow_left₀ (Real.exp_pos (-1)).le h.le 5
  exact this.trans_lt (by norm_num)

variable {Ω : Type*} [MeasurableSpace Ω] (ς : ℝ) (hς : 0 < ς)
  (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G) (H : ℝ≥0)
  (W : ConstructedWorld (PageFamily.mind (PageBank.parameters ς hς)) G) (ω : Ω)

local notation "run" => StateExperiment.supportHistory
  (PageBank.experimentWorld noProgram ς hς G hG H W) ω

variable {k k' : Fin 3}

/-- The run's transformed inputs at `r`. -/
abbrev Jin (r : ℝ) : Fin 3 → ℝ :=
  assembledInputs (run).data ((run).input r) ((run).pulse r) ((run).state r)

theorem target_eq_J (i : Fin 3) (r : ℝ) :
    (run).target i r = normalizedTarget 1 (1 / 10) (Jin ς hς G hG H W ω r) i := rfl

theorem Jin_nonneg (r : ℝ) : 0 ≤ Jin ς hς G hG H W ω r := fun _ ↦ le_max_right _ _

/-- The late window's transformed inputs, entry by entry: each content's received input plus its
own row's prediction, with the late envelopes. -/
theorem late_inputs {T : ℝ} (h : LateHyp ς hς G hG H W ω k k' T) {r : ℝ} (hr : r ∈ Ioc tBlank T) :
    let x := fun i ↦ mindActivity ((run).state r) i
    let J := Jin ς hς G hG H W ω r
    J k' ≤ 148 / 10000 ∧
    J 0 ≤ (run).input r 0 + 4 / 1000 + 75 / 1000 * x 0 + 37 / 10000 * (x k + x k') ∧
    (run).input r 0 - (75 / 1000 * x 0 + 37 / 10000 * (x k + x k')) ≤ J 0 ∧
    2182 / 100 * x 0 - 85 / 10000 * (x k + x k') ≤ J k ∧
    J k ≤ 5 / 1000 + 4468 / 100 * x 0 + 85 / 10000 * (x k + x k') := by
  intro x J
  have hP := h.pulse
  have hr3 : r ∈ Icc tBlank T := ⟨hr.1.le, hr.2⟩
  have hr' := late_mem h.hTd hr3
  have hz := ((run).realPath r).property
  have htr i := (trace_le' ς hς G hG H W ω hP.noise hr' i).trans (show (901 / 1000 : ℝ) ≤ 1 by norm_num)
  have hraw i := raw_bounds hς ((run).state r) hz htr ((run).input r) ((run).pulse r)
    (fun j ↦ (run).input_nonneg r j) ((run).pulse_mem r) i
  have hx i : 0 ≤ x i := act_nonneg ς hς G hG H W ω r i
  have hx9 i : x i ≤ 901 / 1000 := act_le' ς hς G hG H W ω hP.noise hr' i
  have hrows l := late_rows ς hς G hG H W ω h hr3 l
  have hsm j hj := late_small ς hς G hG H W ω h hr3 j hj
  have hlrn := late_learned ς hς G hG H W ω h hr3
  have hs i := sum_three hP.hk hP.hk' hP.hkk (fun j ↦ mindRelation ((run).state r) i j * x j)
  have hab (i j : Fin 3) {B : ℝ} (hB : |mindRelation ((run).state r) i j| ≤ B) :
      |mindRelation ((run).state r) i j * x j| ≤ B * x j := by
    rw [abs_mul, abs_of_nonneg (hx j)]; exact mul_le_mul_of_nonneg_right hB (hx j)
  have hin := h.input r hr
  have hu0 (i : Fin 3) : (0 : ℝ) ≤ (run).input r i := (run).input_nonneg r i
  have hJe (i : Fin 3) : J i = max (corridorRaw (bankData ς hς) ((run).input r) ((run).pulse r)
      ((run).state r) i) 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hJe]; apply max_le _ (by norm_num)
    have h1 := (raw_bounds hς ((run).state r) hz htr ((run).input r) ((run).pulse r)
      (fun j ↦ (run).input_nonneg r j) ((run).pulse_mem r) k').2
    have hp := pred_le ((run).state r) hz k' (fun l ↦ (hrows l).2.2) hx9
    have := (abs_le.mp hp).2
    have := hin.1 k' hP.hk'
    linarith
  · rw [hJe]; apply max_le _ (by linarith [hu0 0, hx 0, hx k, hx k'])
    have h1 := (hraw 0).2
    rw [hs 0] at h1
    have a0 := (abs_le.mp (hab 0 0 (hrows 0).2.1)).2
    have a1 := (abs_le.mp (hab 0 k (hsm k hP.hk).2)).2
    have a2 := (abs_le.mp (hab 0 k' (hsm k' hP.hk').2)).2
    linarith
  · rw [hJe]; refine le_trans ?_ (le_max_left _ _)
    have h1 := (hraw 0).1
    rw [hs 0] at h1
    have a0 := (abs_le.mp (hab 0 0 (hrows 0).2.1)).1
    have a1 := (abs_le.mp (hab 0 k (hsm k hP.hk).2)).1
    have a2 := (abs_le.mp (hab 0 k' (hsm k' hP.hk').2)).1
    linarith
  · rw [hJe]; refine le_trans ?_ (le_max_left _ _)
    have h1 := (hraw k).1
    rw [hs k] at h1
    have a1 := (abs_le.mp (hab k k (hsm k hP.hk).1)).1
    have a2 := (abs_le.mp (hab k k' (hsm k' hP.hk').1)).1
    have a0 : 2182 / 100 * x 0 ≤ mindRelation ((run).state r) k 0 * x 0 :=
      mul_le_mul_of_nonneg_right hlrn (hx 0)
    linarith [hu0 k]
  · rw [hJe]; apply max_le _ (by linarith [hx 0, hx k, hx k'])
    have h1 := (hraw k).2
    rw [hs k] at h1
    have a0 := (abs_le.mp (hab k 0 (hrows 0).1)).2
    have a1 := (abs_le.mp (hab k k (hsm k hP.hk).1)).2
    have a2 := (abs_le.mp (hab k k' (hsm k' hP.hk').1)).2
    have := hin.1 k hP.hk
    linarith

theorem pool_three {T : ℝ} (h : LateHyp ς hς G hG H W ω k k' T) (r : ℝ) :
    ∑ j, Jin ς hς G hG H W ω r j =
      Jin ς hς G hG H W ω r 0 + Jin ς hς G hG H W ω r k + Jin ς hς G hG H W ω r k' :=
  sum_three h.pulse.hk h.pulse.hk' h.pulse.hkk _

/-- The other address keeps zero target throughout the late window. -/
theorem late_other_zero {T : ℝ} (h : LateHyp ς hς G hG H W ω k k' T) {r : ℝ}
    (hr : r ∈ Ioc tBlank T) : (run).target k' r = 0 := by
  rw [target_eq_J]
  apply target_zero_of _ (Jin_nonneg ς hς G hG H W ω r) k'
  have h1 := (late_inputs ς hς G hG H W ω h hr).1
  have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ Jin_nonneg ς hς G hG H W ω r j
  linarith

/-- The offered content has zero target through the blank. -/
theorem blank_offered_zero {T : ℝ} (h : LateHyp ς hς G hG H W ω k k' T) {r : ℝ}
    (hr : r ∈ Ioc tBlank T) (hrp : r ≤ tProbe) : (run).target 0 r = 0 := by
  rw [target_eq_J]
  apply target_zero_of _ (Jin_nonneg ς hς G hG H W ω r) 0
  have hr' := late_mem h.hTd ⟨hr.1.le, hr.2⟩
  have h1 := (late_inputs ς hς G hG H W ω h hr).2.1
  have hu := (h.input r hr).2.2.1 hrp
  have hx i := act_le' ς hς G hG H W ω h.pulse.noise hr' i
  have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ Jin_nonneg ς hς G hG H W ω r j
  have hx0 := act_nonneg ς hς G hG H W ω r 0
  have hxk := act_nonneg ς hς G hG H W ω r k
  have hxk' := act_nonneg ς hς G hG H W ω r k'
  nlinarith [hx 0, hx k, hx k']

/-- The offered content's activity through the blank, from the pulse's end. -/
theorem blank_offered_decay {T : ℝ} (h : LateHyp ς hς G hG H W ω k k' T) {t : ℝ}
    (ht : t ∈ Icc tBlank T) (htp : t ≤ tProbe) :
    mindActivity ((run).state t) 0 ≤ 901 / 1000 * Real.exp (-100 * (t - tBlank)) + 4 * bPrep := by
  have hd := act_decay ς hς G hG H W ω h.pulse.noise tBlank_mem ht.1 (late_mem h.hTd ht).2 0
    (fun r hr ↦ blank_offered_zero ς hς G hG H W ω h ⟨hr.1, hr.2.trans ht.2⟩ (hr.2.trans htp))
  have := act_le' ς hς G hG H W ω h.pulse.noise tBlank_mem 0
  have he := Real.exp_pos (-100 * (t - tBlank))
  nlinarith

/-- From blank age `.07` the taught address also has zero target. -/
theorem blank_taught_zero {T : ℝ} (h : LateHyp ς hς G hG H W ω k k' T) {r : ℝ}
    (hr : r ∈ Ioc (tBlank + 7 / 100) T) (hrp : r ≤ tProbe) : (run).target k r = 0 := by
  have hr1 : r ∈ Ioc tBlank T := ⟨by linarith [hr.1], hr.2⟩
  rw [target_eq_J]
  apply target_zero_of _ (Jin_nonneg ς hς G hG H W ω r) k
  have hr' := late_mem h.hTd ⟨hr1.1.le, hr1.2⟩
  have h1 := (late_inputs ς hς G hG H W ω h hr1).2.2.2.2
  have hxA := blank_offered_decay ς hς G hG H W ω h ⟨hr1.1.le, hr1.2⟩ hrp
  have he : Real.exp (-100 * (r - tBlank)) ≤ Real.exp (-7) := Real.exp_le_exp.mpr (by linarith [hr.1])
  have he7 := exp_neg_seven_lt
  have hb : bPrep = 1 / 10 ^ 9 := rfl
  have hx i := act_le' ς hς G hG H W ω h.pulse.noise hr' i
  have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ Jin_nonneg ς hς G hG H W ω r j
  have hxA' : mindActivity ((run).state r) 0 ≤ 83 / 100000 := by rw [hb] at hxA; nlinarith
  nlinarith [hx k, hx k']

/-- From blank age `.1` to the probe's opening every activity stays below `.045`, and at the
opening below `10⁻⁷`. -/
theorem blank_quiet {T : ℝ} (h : LateHyp ς hς G hG H W ω k k' T) {t : ℝ}
    (ht : t ∈ Icc (tBlank + 1 / 10) T) (htp : t ≤ tProbe) (i : Fin 3) :
    mindActivity ((run).state t) i ≤ 45 / 1000 ∧
      (t = tProbe → mindActivity ((run).state t) i ≤ 1 / 10 ^ 7) := by
  have hP := h.pulse
  have ht1 : t ∈ Icc tBlank T := ⟨by linarith [ht.1], ht.2⟩
  have hb : bPrep = 1 / 10 ^ 9 := rfl
  have h20 := PageBank.exp_neg_twenty_bound
  have h3 := exp_neg_three_lt
  have hcases := fin3_cases hP.hk hP.hk' hP.hkk i
  -- the taught address decays from blank age `.07`
  have hk7 : mindActivity ((run).state t) k ≤
      901 / 1000 * Real.exp (-100 * (t - (tBlank + 7 / 100))) + 4 * bPrep := by
    have hm : tBlank + 7 / 100 ∈ Icc (0 : ℝ) (3 / 2) :=
      late_mem h.hTd ⟨by linarith, by linarith [ht.1, ht.2]⟩
    have hd := act_decay ς hς G hG H W ω hP.noise hm (by linarith [ht.1]) (late_mem h.hTd ht1).2 k
      (fun r hr ↦ blank_taught_zero ς hς G hG H W ω h ⟨hr.1, hr.2.trans ht.2⟩ (hr.2.trans htp))
    have := act_le' ς hς G hG H W ω hP.noise hm k
    have he := Real.exp_pos (-100 * (t - (tBlank + 7 / 100)))
    nlinarith
  have hk'd : mindActivity ((run).state t) k' ≤
      901 / 1000 * Real.exp (-100 * (t - tBlank)) + 4 * bPrep := by
    have hd := act_decay ς hς G hG H W ω hP.noise tBlank_mem ht1.1 (late_mem h.hTd ht1).2 k'
      (fun r hr ↦ late_other_zero ς hς G hG H W ω h ⟨hr.1, hr.2.trans ht.2⟩)
    have := act_le' ς hς G hG H W ω hP.noise tBlank_mem k'
    have he := Real.exp_pos (-100 * (t - tBlank))
    nlinarith
  have hA := blank_offered_decay ς hς G hG H W ω h ht1 htp
  have e1 : Real.exp (-100 * (t - tBlank)) ≤ Real.exp (-10) := Real.exp_le_exp.mpr (by linarith [ht.1])
  have e2 : Real.exp (-100 * (t - (tBlank + 7 / 100))) ≤ Real.exp (-3) :=
    Real.exp_le_exp.mpr (by linarith [ht.1])
  have h10 : Real.exp (-10) < 1 / 20000 := PageBank.exp_neg_ten_bound
  refine ⟨?_, fun hte ↦ ?_⟩
  · rcases hcases with rfl | rfl | rfl
    · rw [hb] at hA; nlinarith
    · rw [hb] at hk7; nlinarith
    · rw [hb] at hk'd; nlinarith
  · have hpe : tProbe - tBlank = 3 / 10 := by rw [tProbe_eq]; ring
    have f1 : Real.exp (-100 * (t - tBlank)) ≤ Real.exp (-20) :=
      Real.exp_le_exp.mpr (by rw [hte, hpe]; norm_num)
    have f2 : Real.exp (-100 * (t - (tBlank + 7 / 100))) ≤ Real.exp (-20) :=
      Real.exp_le_exp.mpr (by rw [hte]; nlinarith [hpe])
    rcases hcases with rfl | rfl | rfl
    · rw [hb] at hA; nlinarith
    · rw [hb] at hk7; nlinarith
    · rw [hb] at hk'd; nlinarith

theorem tProbe_mem_late {T : ℝ} (hpT : tProbe ≤ T) :
    tProbe ∈ Icc (tBlank + 1 / 10) T := ⟨by rw [tProbe_eq]; linarith, hpT⟩

/-- At the probe the other address stays below `1.1·10⁻⁷`. -/
theorem probe_other {T : ℝ} (h : LateHyp ς hς G hG H W ω k k' T) (hpT : tProbe ≤ T) {t : ℝ}
    (ht : t ∈ Icc tProbe T) : mindActivity ((run).state t) k' ≤ 11 / 10 ^ 8 := by
  have hp := tProbe_mem_late hpT
  have hq := (blank_quiet ς hς G hG H W ω h hp le_rfl k').2 rfl
  have hpm := late_mem h.hTd (show tProbe ∈ Icc tBlank T from ⟨by linarith [hp.1], hpT⟩)
  have hd := act_decay ς hς G hG H W ω h.pulse.noise hpm ht.1 (ht.2.trans (h.hTd.trans tDead_lt.le)) k'
    (fun r hr ↦ late_other_zero ς hς G hG H W ω h ⟨by linarith [hp.1, hr.1], hr.2.trans ht.2⟩)
  have he : Real.exp (-100 * (t - tProbe)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
  have hx0 := act_nonneg ς hς G hG H W ω tProbe k'
  have hb : bPrep = 1 / 10 ^ 9 := rfl
  rw [hb] at hd
  nlinarith

/-- At the probe the offered content never rises above `.21 + 4𝔟`. -/
theorem probe_offered_upper {T : ℝ} (h : LateHyp ς hς G hG H W ω k k' T) (hpT : tProbe ≤ T)
    {t : ℝ} (ht : t ∈ Icc tProbe T) : mindActivity ((run).state t) 0 ≤ 21 / 100 + 4 * bPrep := by
  have hp := tProbe_mem_late hpT
  have hq := (blank_quiet ς hς G hG H W ω h hp le_rfl 0).2 rfl
  have hpm := late_mem h.hTd (show tProbe ∈ Icc tBlank T from ⟨by linarith [hp.1], hpT⟩)
  refine act_barrier_upper ς hς G hG H W ω h.pulse.noise hpm (h.hTd.trans tDead_lt.le) 0
    (by norm_num) (hq.trans (by norm_num)) (fun r hr hgt ↦ ?_) t ht
  have hr1 : r ∈ Ioc tBlank T := ⟨by linarith [hp.1, hr.1], hr.2⟩
  have hr' := late_mem h.hTd ⟨hr1.1.le, hr1.2⟩
  have hJ := late_inputs ς hς G hG H W ω h hr1
  have hx i := act_le' ς hς G hG H W ω h.pulse.noise hr' i
  have hxn i := act_nonneg ς hς G hG H W ω r i
  have hu := (h.input r hr1).2.1
  rw [target_eq_J]
  have hle := target_le_of (Jin ς hς G hG H W ω r) (Jin_nonneg ς hς G hG H W ω r) 0
    (hi := 1001 / 1000 + 4 / 1000 + 75 / 1000 * (901 / 1000) + 37 / 10000 * (2 * (901 / 1000)))
    (R := 2182 / 100 * (21 / 100) - 85 / 10000 * (2 * (901 / 1000))) (by norm_num)
    (by nlinarith [hJ.2.1, hx 0, hx k, hx k'])
    (by
      rw [pool_three ς hς G hG H W ω h r]
      have : (0 : ℝ) ≤ Jin ς hς G hG H W ω r k' := Jin_nonneg ς hς G hG H W ω r k'
      nlinarith [hJ.2.2.2.1, hx k, hx k', hxn k, hxn k'])
    (by norm_num)
  refine hle.trans (max_le (by norm_num) (by norm_num))

/-- At the probe the offered content has reached `.074` by age `.03` and stays above `.074 - 4𝔟`. -/
theorem probe_offered_lower {T : ℝ} (h : LateHyp ς hς G hG H W ω k k' T) (hpT : tProbe ≤ T)
    {t : ℝ} (ht : t ∈ Icc (tProbe + 3 / 100) T) :
    74 / 1000 - 4 * bPrep ≤ mindActivity ((run).state t) 0 := by
  have hp := tProbe_mem_late hpT
  have hpm := late_mem h.hTd (show tProbe ∈ Icc tBlank T from ⟨by linarith [hp.1], hpT⟩)
  have hT32 := h.hTd.trans tDead_lt.le
  have hfloor : ∀ r ∈ Ioc tProbe T, mindActivity ((run).state r) 0 < 74 / 1000 →
      8 / 100 ≤ (run).target 0 r := by
    intro r hr hlt
    have hr1 : r ∈ Ioc tBlank T := ⟨by linarith [hp.1, hr.1], hr.2⟩
    have hr' := late_mem h.hTd ⟨hr1.1.le, hr1.2⟩
    have hJ := late_inputs ς hς G hG H W ω h hr1
    have hx i := act_le' ς hς G hG H W ω h.pulse.noise hr' i
    have hxn i := act_nonneg ς hς G hG H W ω r i
    have hu := (h.input r hr1).2.2.2 hr.1
    rw [target_eq_J]
    have hge := target_ge_of (Jin ς hς G hG H W ω r) (Jin_nonneg ς hς G hG H W ω r) 0
      (lo := 1 - (75 / 1000 * (74 / 1000) + 37 / 10000 * (2 * (901 / 1000))))
      (R := 5 / 1000 + 4468 / 100 * (74 / 1000) + 85 / 10000 * (2 * (901 / 1000)) + 148 / 10000)
      (by norm_num) (by nlinarith [hJ.2.2.1, hx k, hx k'])
      (by
        rw [pool_three ς hς G hG H W ω h r]
        nlinarith [hJ.2.2.2.2, hJ.1, hx k, hx k', hxn 0])
    exact le_trans (by norm_num) hge
  apply act_barrier_lower ς hς G hG H W ω h.pulse.noise hpm hT32 0 (lo := 8 / 100) (by norm_num)
    (by norm_num) (by norm_num) hfloor t ⟨by linarith [ht.1], ht.2⟩
  by_contra hn
  push Not at hn
  have hb := (act_between ς hς G hG H W ω h.pulse.noise hpm (by linarith [ht.1]) (ht.2.trans hT32) 0
    (lo := 8 / 100) (hi := 9 / 10) (by norm_num) (by norm_num) (fun r hr ↦
      ⟨hfloor r ⟨hr.1, hr.2.trans ht.2⟩ (hn r ⟨hr.1.le, hr.2⟩),
        (target_lt ς hς G hG H W ω 0 r).2.le⟩)).1
  have he : Real.exp (-100 * (t - tProbe)) ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith [ht.1])
  have h3 := exp_neg_three_lt
  have hx0 := act_nonneg ς hς G hG H W ω tProbe 0
  have hb0 : bPrep = 1 / 10 ^ 9 := rfl
  have := hn t ⟨by linarith [ht.1], le_rfl⟩
  rw [hb0] at hb
  nlinarith [Real.exp_pos (-100 * (t - tProbe))]

/-- At the probe the taught address rises toward its target above `.32` from age `.03`. -/
theorem probe_taught {T : ℝ} (h : LateHyp ς hς G hG H W ω k k' T) (hpT : tProbe ≤ T)
    {t : ℝ} (ht : t ∈ Icc (tProbe + 3 / 100) T) :
    32 / 100 * (1 - Real.exp (-100 * (t - (tProbe + 3 / 100)))) - 4 * bPrep ≤
      mindActivity ((run).state t) k := by
  have hp := tProbe_mem_late hpT
  have hT32 := h.hTd.trans tDead_lt.le
  have ha : tProbe + 3 / 100 ∈ Icc (0 : ℝ) (3 / 2) := ⟨by linarith [hp.1, tBlank_mem.1], by linarith [ht.1, ht.2]⟩
  have hb := (act_between ς hς G hG H W ω h.pulse.noise ha ht.1 (ht.2.trans hT32) k
    (lo := 32 / 100) (hi := 9 / 10) (by norm_num) (by norm_num) (fun r hr ↦ ⟨?_,
      (target_lt ς hς G hG H W ω k r).2.le⟩)).1
  · have hx0 := act_nonneg ς hς G hG H W ω (tProbe + 3 / 100) k
    have he := Real.exp_pos (-100 * (t - (tProbe + 3 / 100)))
    nlinarith
  · have hr1 : r ∈ Ioc tBlank T := ⟨by linarith [hp.1, hr.1], hr.2.trans ht.2⟩
    have hr' := late_mem h.hTd ⟨hr1.1.le, hr1.2⟩
    have hJ := late_inputs ς hς G hG H W ω h hr1
    have hx i := act_le' ς hς G hG H W ω h.pulse.noise hr' i
    have hxn i := act_nonneg ς hς G hG H W ω r i
    have hlow := probe_offered_lower ς hς G hG H W ω h hpT ⟨hr.1.le, hr.2.trans ht.2⟩
    have hup := probe_offered_upper ς hς G hG H W ω h hpT ⟨by linarith [hr.1], hr.2.trans ht.2⟩
    have hb0 : bPrep = 1 / 10 ^ 9 := rfl
    rw [hb0] at hlow hup
    rw [target_eq_J]
    have hge := target_ge_of (Jin ς hς G hG H W ω r) (Jin_nonneg ς hς G hG H W ω r) k
      (lo := 2182 / 100 * (74 / 1000 - 4 * (1 / 10 ^ 9)) - 85 / 10000 * (2 * (901 / 1000)))
      (R := 1001 / 1000 + 4 / 1000 + 75 / 1000 * (21 / 100 + 4 * (1 / 10 ^ 9)) +
        37 / 10000 * (2 * (901 / 1000)) + 148 / 10000)
      (by norm_num) (by nlinarith [hJ.2.2.2.1, hx k, hx k'])
      (by
        rw [pool_three ς hς G hG H W ω h r]
        have hu := (h.input r hr1).2.1
        nlinarith [hJ.2.1, hJ.1, hx k, hx k', hxn k, hxn k'])
    exact le_trans (by norm_num) hge

/-- At the probe the offered content's and the other address's action scores stay below `.3`. -/
theorem probe_wrong_scores {T : ℝ} (h : LateHyp ς hς G hG H W ω k k' T) (hpT : tProbe ≤ T)
    {t : ℝ} (ht : t ∈ Icc tProbe T) :
    (run).reads.output (physicalReadState 0 ((run).realPath t)) < 3 / 10 ∧
      (run).reads.output (physicalReadState k' ((run).realPath t)) < 3 / 10 := by
  have h0 := (abs_lt.mp (PageBank.native_score_error noProgram ς hς G hG H W ω t 0).2).2
  have h1 := (abs_lt.mp (PageBank.native_score_error noProgram ς hς G hG H W ω t k').2).2
  have hA := probe_offered_upper ς hς G hG H W ω h hpT ht
  have hO := probe_other ς hς G hG H W ω h hpT ht
  have hb0 : bPrep = 1 / 10 ^ 9 := rfl
  rw [hb0] at hA
  constructor <;> linarith

/-- At the deadline the taught address's action score exceeds `.3158`. -/
theorem probe_deadline_score (h : LateHyp ς hς G hG H W ω k k' tDead) :
    (3158 / 10000 : ℝ) < (run).reads.output (physicalReadState k ((run).realPath tDead)) := by
  have hpT : tProbe ≤ tDead := by unfold tDead; linarith
  have hk := probe_taught ς hς G hG H W ω h hpT ⟨by unfold tDead; linarith, le_rfl⟩
  have he : tDead - (tProbe + 3 / 100) = 5 / 100 := by unfold tDead; ring
  rw [he, show -100 * (5 / 100 : ℝ) = -5 by norm_num] at hk
  have h5 := exp_neg_five_lt
  have hs := (abs_lt.mp (PageBank.native_score_error noProgram ς hς G hG H W ω tDead k).2).1
  have hb0 : bPrep = 1 / 10 ^ 9 := rfl
  rw [hb0] at hk
  linarith

/-- From blank age `.1` to the probe's opening every action score stays below `.3`. -/
theorem blank_scores {T : ℝ} (h : LateHyp ς hς G hG H W ω k k' T) {t : ℝ}
    (ht : t ∈ Icc (tBlank + 1 / 10) T) (htp : t ≤ tProbe) (i : Fin 3) :
    (run).reads.output (physicalReadState i ((run).realPath t)) < 3 / 10 := by
  have hq := (blank_quiet ς hς G hG H W ω h ht htp i).1
  have hs := (abs_lt.mp (PageBank.native_score_error noProgram ς hς G hG H W ω t i).2).2
  linarith

end
end MindFormal.A705SupportPrograms.Page
