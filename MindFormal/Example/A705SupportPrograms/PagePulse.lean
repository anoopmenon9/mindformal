import MindFormal.Example.A705SupportPrograms.PageRows

set_option linter.style.header false
set_option linter.style.longLine false

/-! 25.7 part 2, the teaching pulse `(PG3.2)–(PG3.3a)`: for `10⁻⁸` the taught address receives
`U_teach`; its relation from the offered content is written to between `21.99` and `44.50` by II's
prediction term at the actual presence (between `.358` and `.362`) and the full nonconstant gain,
while every other relation stays below `10⁻⁶`, and the offered content's self-relation below
`.0711`. -/
namespace MindFormal.A705SupportPrograms.Page
noncomputable section
open Set MeasureTheory
open scoped NNReal

theorem fin3_cases {k k' : Fin 3} (hk : k ≠ 0) (hk' : k' ≠ 0) (hkk : k ≠ k') (j : Fin 3) :
    j = 0 ∨ j = k ∨ j = k' := by
  fin_cases j <;> fin_cases k <;> fin_cases k' <;> simp_all

/-- The pulse's received input: at least `U_teach` and at most `U_teach + .001` at the taught
address `k`, at most `.001` elsewhere. -/
def PulseInput (k : Fin 3) (G' : PhysicalGlobalData 3 2 Unit Unit) : Prop :=
  ∀ r ∈ Ioc (1 : ℝ) (1 + dTeach), uTeach ≤ G'.input r k ∧ G'.input r k ≤ uTeach + 1 / 1000 ∧
    ∀ i, i ≠ k → G'.input r i ≤ 1 / 1000

theorem uTeach_mul : uTeach * dTeach = 22 / (5 / 1000 * (1 / 100) * (358 / 1000)) := by
  unfold uTeach dTeach; field_simp

/-- The taught address's activity bound through the pulse. -/
def xTaught : ℝ := 6 * bPrep + 90 * dTeach

theorem dTeach_pos : (0 : ℝ) < dTeach := by unfold dTeach; positivity

theorem pulse_mem {t : ℝ} (ht : t ∈ Icc (1 : ℝ) (1 + dTeach)) : t ∈ Icc (0 : ℝ) (3 / 2) :=
  ⟨by linarith [ht.1], by linarith [ht.2, show dTeach ≤ 1 / 10 by unfold dTeach; norm_num]⟩

theorem one_mem : (1 : ℝ) ∈ Icc (0 : ℝ) (3 / 2) := ⟨by norm_num, by norm_num⟩

variable {Ω : Type*} [MeasurableSpace Ω] (ς : ℝ) (hς : 0 < ς)
  (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G) (H : ℝ≥0)
  (W : ConstructedWorld (PageFamily.mind (PageBank.parameters ς hς)) G) (ω : Ω)

local notation "run" => StateExperiment.supportHistory
  (PageBank.experimentWorld noProgram ς hς G hG H W) ω

/-- The common pulse hypotheses: small preparation noise, the display and the pulse inputs, and
the taught address `k` and the other address `k'`. -/
structure PulseHyp (k k' : Fin 3) : Prop where
  hk : k ≠ 0
  hk' : k' ≠ 0
  hkk : k ≠ k'
  noise : SmallNoise (run) (3 / 2) bPrep
  display : DisplayInput (run)
  pulse : PulseInput k (run)

variable {k k' : Fin 3}

theorem PulseHyp.input_other (h : PulseHyp ς hς G hG H W ω k k') {r : ℝ}
    (hr : r ∈ Ioc (1 : ℝ) (1 + dTeach)) (i : Fin 3) (hi : i ≠ k) : (run).input r i ≤ 1 / 1000 :=
  (h.pulse r hr).2.2 i hi

/-- (1) The other address's row stays below `5.1·10⁻⁷` through the pulse. -/
theorem pulse_other_row (h : PulseHyp ς hς G hG H W ω k k') {t : ℝ}
    (ht : t ∈ Icc (1 : ℝ) (1 + dTeach)) (l : Fin 3) :
    |mindRelation ((run).state t) k' l| ≤ 51 / 10 ^ 8 := by
  let F : ℝ := (1 / 100) * ((1 / 100) * 1 * (1 / 1000 + 3 / 1000 + 0) + (99 / 100) * (901 / 1000) * 1)
  let c : ℝ := (1 / 100) * ((1 / 100) * 1 * (3 * (901 / 1000)) + (99 / 100) * (901 / 1000))
  have hb := family_bound ς hς G hG H W ω (fun l : Fin 3 ↦ (k', l)) (a := 1) (t := t)
    (W0 := 5 / 10 ^ 7) (b := 2 * bPrep) (F := F) (c := c) (D := dTeach) zero_le_one ht.1
    (by linarith [ht.2]) (by simp only [c, dTeach]; norm_num) (by norm_num)
    (by linarith [bPrep_nonneg]) (by positivity) (by positivity)
    (fun l ↦ display_rows ς hς G hG H W ω h.noise h.display ⟨zero_le_one, le_rfl⟩ k' h.hk' l)
    (fun r hr l ↦ SmallNoise.rel_incr h.noise one_mem r ⟨hr.1, hr.2.trans (pulse_mem ht).2⟩ k' l) (by
      intro r hr l
      have hr2 : r ∈ Ioc (1 : ℝ) (1 + dTeach) := ⟨hr.1, hr.2.trans ht.2⟩
      have hr' := pulse_mem (show r ∈ Icc (1 : ℝ) (1 + dTeach) from ⟨hr.1.le, hr2.2⟩)
      have hz := ((run).realPath r).property
      let Wr := ‖fun j ↦ (run).state r (Sum.inl (k', j) : CoordinateIndex (Fin 3) 2 Unit Unit)‖
      have hrow (j : Fin 3) : |mindRelation ((run).state r) k' j| ≤ Wr :=
        norm_le_pi_norm (fun j ↦ (run).state r (Sum.inl (k', j) : CoordinateIndex (Fin 3) 2 Unit Unit)) j
      have hd := drift_abs_le hς ((run).state r) hz ((run).input r) ((run).pulse r)
        ((run).pulse_mem r) k' l (Ui := 1 / 1000) (X := 901 / 1000) (Xi := 901 / 1000) (Cj := 1)
        (Wrow := Wr) (Wij := Wr)
        ⟨(run).input_nonneg r k', h.input_other ς hς G hG H W ω hr2 k' (Ne.symm h.hkk)⟩
        (fun j ↦ act_le' ς hς G hG H W ω h.noise hr' j) (act_le' ς hς G hG H W ω h.noise hr' k')
        (Saturation.ratio_bounds (hz.2 l ())).2.le hrow (hrow l)
      exact hd.trans (le_of_eq (by simp only [F, c]; ring))) l
  refine hb.trans ?_
  simp only [F, c, bPrep, dTeach]
  norm_num

/-- (2) The other address keeps zero target through the pulse. -/
theorem pulse_other_target (h : PulseHyp ς hς G hG H W ω k k') {r : ℝ}
    (hr : r ∈ Ioc (1 : ℝ) (1 + dTeach)) : (run).target k' r = 0 := by
  have hr2 : r ∈ Icc (1 : ℝ) (1 + dTeach) := ⟨hr.1.le, hr.2⟩
  have hr' := pulse_mem hr2
  have hz := ((run).realPath r).property
  have htr i := (trace_le' ς hς G hG H W ω h.noise hr' i).trans (show (901 / 1000 : ℝ) ≤ 1 by norm_num)
  have hraw := raw_bounds hς ((run).state r) hz htr ((run).input r) ((run).pulse r)
    (fun j ↦ (run).input_nonneg r j) ((run).pulse_mem r) k'
  have hp := pred_le ((run).state r) hz k'
    (fun l ↦ pulse_other_row ς hς G hG H W ω h hr2 l)
    (fun j ↦ act_le' ς hς G hG H W ω h.noise hr' j)
  let J := assembledInputs (run).data ((run).input r) ((run).pulse r) ((run).state r)
  have hJ : 0 ≤ J := fun i ↦ le_max_right _ _
  have hJk : J k' ≤ 6 / 1000 := by
    change max (corridorRaw (bankData ς hς) ((run).input r) ((run).pulse r) ((run).state r) k') 0 ≤ _
    apply max_le _ (by norm_num)
    have := (abs_le.mp hp).2
    have := h.input_other ς hς G hG H W ω hr k' (Ne.symm h.hkk)
    linarith [hraw.2]
  change normalizedTarget 1 (1 / 10) J k' = 0
  apply target_zero_of J hJ k'
  have : 0 ≤ ∑ j, J j := Finset.sum_nonneg fun j _ ↦ hJ j
  linarith

/-- (2') The other address stays silent through the pulse, with trace below `2.1·10⁻⁹`. -/
theorem pulse_other_silent (h : PulseHyp ς hς G hG H W ω k k') {t : ℝ}
    (ht : t ∈ Icc (1 : ℝ) (1 + dTeach)) :
    mindActivity ((run).state t) k' ≤ 6 * bPrep ∧ mindTrace ((run).state t) k' () ≤ 21 / 10 ^ 10 := by
  have hx1 := display_silent ς hς G hG H W ω h.noise h.display ⟨zero_le_one, le_rfl⟩ k' h.hk'
  have hact (s : ℝ) (hs : s ∈ Icc (1 : ℝ) (1 + dTeach)) : mindActivity ((run).state s) k' ≤ 6 * bPrep := by
    have hd := act_decay ς hς G hG H W ω h.noise one_mem hs.1 (pulse_mem hs).2 k'
      (fun r hr ↦ pulse_other_target ς hς G hG H W ω h ⟨hr.1, hr.2.trans hs.2⟩)
    have he : Real.exp (-100 * (s - 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
    have hx0 := act_nonneg ς hς G hG H W ω 1 k'
    nlinarith
  refine ⟨hact t ht, ?_⟩
  have hr := trace_rise ς hς G hG H W ω zero_le_one ht.1 k' (X := 6 * bPrep)
    (fun s hs ↦ hact s ⟨hs.1, hs.2.trans ht.2⟩)
  have hr1 := (display_traces ς hς G hG H W ω h.noise h.display).2.2 1 ⟨zero_le_one, le_rfl⟩ k' h.hk'
  have htd : t - 1 ≤ dTeach := by linarith [ht.2]
  have : 6 * bPrep * (t - 1) ≤ 6 * bPrep * dTeach :=
    mul_le_mul_of_nonneg_left htd (by linarith [bPrep_nonneg])
  have e1 : 6 * bPrep * dTeach ≤ 1 / 10 ^ 12 := by unfold bPrep dTeach; norm_num
  have e2 : 2 * bPrep ≤ 2 / 10 ^ 9 := by unfold bPrep; norm_num
  linarith

/-- (3) The taught address's activity stays below `6𝔟 + 90·10⁻⁸`, and its trace below
`2.1·10⁻⁹`, through the pulse. -/
theorem pulse_taught_low (h : PulseHyp ς hς G hG H W ω k k') {t : ℝ}
    (ht : t ∈ Icc (1 : ℝ) (1 + dTeach)) :
    mindActivity ((run).state t) k ≤ xTaught ∧ mindTrace ((run).state t) k () ≤ 21 / 10 ^ 10 := by
  have hx1 := display_silent ς hς G hG H W ω h.noise h.display ⟨zero_le_one, le_rfl⟩ k h.hk
  have hact (s : ℝ) (hs : s ∈ Icc (1 : ℝ) (1 + dTeach)) : mindActivity ((run).state s) k ≤ xTaught := by
    have := act_rise ς hς G hG H W ω h.noise one_mem hs.1 (pulse_mem hs).2 k
    unfold xTaught
    nlinarith [hs.2]
  refine ⟨hact t ht, ?_⟩
  have hr := trace_rise ς hς G hG H W ω zero_le_one ht.1 k (X := xTaught)
    (fun s hs ↦ hact s ⟨hs.1, hs.2.trans ht.2⟩)
  have hr1 := (display_traces ς hς G hG H W ω h.noise h.display).2.2 1 ⟨zero_le_one, le_rfl⟩ k h.hk
  have htd : t - 1 ≤ dTeach := by linarith [ht.2]
  have hX : 0 ≤ xTaught := by unfold xTaught; linarith [bPrep_nonneg, dTeach_pos]
  have : xTaught * (t - 1) ≤ xTaught * dTeach := mul_le_mul_of_nonneg_left htd hX
  have e1 : xTaught * dTeach ≤ 1 / 10 ^ 13 := by unfold xTaught bPrep dTeach; norm_num
  have e2 : 2 * bPrep ≤ 2 / 10 ^ 9 := by unfold bPrep; norm_num
  linarith

/-- (4) The offered content's presence lies in `[.358, .362]` through the pulse. -/
theorem pulse_presence (h : PulseHyp ς hς G hG H W ω k k') {t : ℝ}
    (ht : t ∈ Icc (1 : ℝ) (1 + dTeach)) :
    (358 / 1000 : ℝ) ≤ Saturation.ratio (mindTrace ((run).state t) 0 ()) ∧
      Saturation.ratio (mindTrace ((run).state t) 0 ()) ≤ 362 / 1000 := by
  have hm := trace_move ς hς G hG H W ω zero_le_one ht.1 0 (X := 901 / 1000)
    (fun s hs ↦ act_le' ς hς G hG H W ω h.noise (pulse_mem ⟨hs.1, hs.2.trans ht.2⟩) 0)
    (fun s hs ↦ trace_le' ς hς G hG H W ω h.noise (pulse_mem ⟨hs.1, hs.2.trans ht.2⟩) 0)
  have hd := display_traces ς hς G hG H W ω h.noise h.display
  have htd : t - 1 ≤ dTeach := by linarith [ht.2]
  have hdd : dTeach = 1 / 10 ^ 8 := rfl
  have hmv := (abs_le.mp hm)
  have hr0 := trace_nonneg ς hς G hG H W ω t 0
  set r := mindTrace ((run).state t) 0 ()
  have hlo : 5592799 / 10000000 ≤ r := by
    have : 901 / 1000 * (t - 1) ≤ 901 / 1000 * dTeach := mul_le_mul_of_nonneg_left htd (by norm_num)
    rw [hdd] at this; linarith [hd.1, hmv.1]
  have hhi : r ≤ 5655701 / 10000000 := by
    have : 901 / 1000 * (t - 1) ≤ 901 / 1000 * dTeach := mul_le_mul_of_nonneg_left htd (by norm_num)
    rw [hdd] at this; linarith [hd.2.1, hmv.2]
  unfold Saturation.ratio
  constructor
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]; linarith

/-- Every sender's presence is at most `.362` through the pulse; the addresses' at most
`2.1·10⁻⁹`. -/
theorem pulse_presences (h : PulseHyp ς hς G hG H W ω k k') {t : ℝ}
    (ht : t ∈ Icc (1 : ℝ) (1 + dTeach)) (j : Fin 3) :
    Saturation.ratio (mindTrace ((run).state t) j ()) ≤ 362 / 1000 ∧
      (j ≠ 0 → Saturation.ratio (mindTrace ((run).state t) j ()) ≤ 21 / 10 ^ 10) := by
  have hj := fin3_cases h.hk h.hk' h.hkk j
  have hk := (ratio_le_self (trace_nonneg ς hς G hG H W ω t k)).trans
    (pulse_taught_low ς hς G hG H W ω h ht).2
  have hk' := (ratio_le_self (trace_nonneg ς hς G hG H W ω t k')).trans
    (pulse_other_silent ς hς G hG H W ω h ht).2
  rcases hj with rfl | rfl | rfl
  · exact ⟨(pulse_presence ς hς G hG H W ω h ht).2, fun h0 ↦ absurd rfl h0⟩
  · exact ⟨hk.trans (by norm_num), fun _ ↦ hk⟩
  · exact ⟨hk'.trans (by norm_num), fun _ ↦ hk'⟩

/-- (5) The taught address's whole row stays below `44.50` through the pulse. -/
theorem pulse_taught_row (h : PulseHyp ς hς G hG H W ω k k') {t : ℝ}
    (ht : t ∈ Icc (1 : ℝ) (1 + dTeach)) (l : Fin 3) :
    |mindRelation ((run).state t) k l| ≤ 4450 / 100 := by
  let F : ℝ := (1 / 100) * ((1 / 100) * (362 / 1000) * (uTeach + 1 / 1000 + 3 / 1000 + 0) +
    (99 / 100) * xTaught * (362 / 1000))
  let c : ℝ := (1 / 100) * ((1 / 100) * (362 / 1000) * (3 * (901 / 1000)) + (99 / 100) * xTaught)
  have hX : 0 ≤ xTaught := by unfold xTaught; linarith [bPrep_nonneg, dTeach_pos]
  have hb := family_bound ς hς G hG H W ω (fun l : Fin 3 ↦ (k, l)) (a := 1) (t := t)
    (W0 := 5 / 10 ^ 7) (b := 2 * bPrep) (F := F) (c := c) (D := dTeach) zero_le_one ht.1
    (by linarith [ht.2]) (by simp only [c, xTaught, bPrep, dTeach]; norm_num) (by norm_num)
    (by linarith [bPrep_nonneg]) (by have := uTeach_pos; positivity) (by positivity)
    (fun l ↦ display_rows ς hς G hG H W ω h.noise h.display ⟨zero_le_one, le_rfl⟩ k h.hk l)
    (fun r hr l ↦ SmallNoise.rel_incr h.noise one_mem r ⟨hr.1, hr.2.trans (pulse_mem ht).2⟩ k l) (by
      intro r hr l
      have hr2 : r ∈ Ioc (1 : ℝ) (1 + dTeach) := ⟨hr.1, hr.2.trans ht.2⟩
      have hr3 : r ∈ Icc (1 : ℝ) (1 + dTeach) := ⟨hr.1.le, hr2.2⟩
      have hr' := pulse_mem hr3
      have hz := ((run).realPath r).property
      let Wr := ‖fun j ↦ (run).state r (Sum.inl (k, j) : CoordinateIndex (Fin 3) 2 Unit Unit)‖
      have hrow (j : Fin 3) : |mindRelation ((run).state r) k j| ≤ Wr :=
        norm_le_pi_norm (fun j ↦ (run).state r (Sum.inl (k, j) : CoordinateIndex (Fin 3) 2 Unit Unit)) j
      have hd := drift_abs_le hς ((run).state r) hz ((run).input r) ((run).pulse r)
        ((run).pulse_mem r) k l (Ui := uTeach + 1 / 1000) (X := 901 / 1000) (Xi := xTaught)
        (Cj := 362 / 1000) (Wrow := Wr) (Wij := Wr)
        ⟨(run).input_nonneg r k, (h.pulse r hr2).2.1⟩
        (fun j ↦ act_le' ς hς G hG H W ω h.noise hr' j) (pulse_taught_low ς hς G hG H W ω h hr3).1
        (pulse_presences ς hς G hG H W ω h hr3 l).1 hrow (hrow l)
      exact hd.trans (le_of_eq (by simp only [F, c]; ring))) l
  refine hb.trans ?_
  have hU := uTeach_mul
  simp only [F, c]
  rw [div_le_iff₀ (by simp only [xTaught, bPrep, dTeach]; norm_num)]
  have hexp : (1 / 100) * ((1 / 100) * (362 / 1000) * (uTeach + 1 / 1000 + 3 / 1000 + 0) +
      (99 / 100) * xTaught * (362 / 1000)) * dTeach =
      (1 / 100) * (1 / 100) * (362 / 1000) * (uTeach * dTeach) +
        (1 / 100) * ((1 / 100) * (362 / 1000) * (4 / 1000) + (99 / 100) * xTaught * (362 / 1000)) * dTeach := by
    ring
  rw [hexp, hU]
  simp only [xTaught, bPrep, dTeach]
  norm_num

/-- (6) The teaching pulse writes the learned relation: after it, `W_{kA} > 21.99`. -/
theorem pulse_learned (h : PulseHyp ς hς G hG H W ω k k') :
    (2199 / 100 : ℝ) < mindRelation ((run).state (1 + dTeach)) k 0 := by
  have hend : (1 + dTeach) ∈ Icc (1 : ℝ) (1 + dTeach) := ⟨by linarith [dTeach_pos], le_rfl⟩
  have hinc := entry_increment ς hς G hG H W ω k 0 zero_le_one hend.1
  let Lc : ℝ := (1 / 200) * (1 / 100) * (358 / 1000) * (uTeach - 3 * (4450 / 100) * (901 / 1000)) -
    (1 / 100) * (99 / 100) * xTaught * (362 / 1000 + 4450 / 100)
  have hlow : ∫ s in (1 : ℝ)..(1 + dTeach), Lc ≤
      ∫ s in (1 : ℝ)..(1 + dTeach), assembledDrift (run).data ((run).input s) ((run).pulse s)
        ((run).state s) (.inl (k, 0)) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hend.1 intervalIntegrable_const
      (physicalGlobal_drift_coordinate_integrable (run) _ zero_le_one hend.1)
    intro s hs
    have hs2 : s ∈ Ioc (1 : ℝ) (1 + dTeach) := ⟨hs.1, hs.2.le⟩
    have hs3 : s ∈ Icc (1 : ℝ) (1 + dTeach) := ⟨hs.1.le, hs.2.le⟩
    have hs' := pulse_mem hs3
    have hz := ((run).realPath s).property
    have hrow (j : Fin 3) := pulse_taught_row ς hς G hG H W ω h hs3 j
    have hp := pred_le ((run).state s) hz k hrow (fun j ↦ act_le' ς hς G hG H W ω h.noise hs' j)
    have hU := (h.pulse s hs2).1
    have hUbig : 3 * (4450 / 100 : ℝ) * (901 / 1000) ≤ uTeach := by unfold uTeach dTeach; norm_num
    have hS : ∑ l, mindRelation ((run).state s) k l * mindActivity ((run).state s) l ≤ (run).input s k := by
      linarith [(abs_le.mp hp).2]
    have hd := drift_ge hς ((run).state s) hz ((run).input s) ((run).pulse s) ((run).pulse_mem s) k 0
      (Xi := xTaught) (Clo := 358 / 1000) (Cup := 362 / 1000) (Wij := 4450 / 100)
      ((run).input_nonneg s k) (pulse_taught_low ς hς G hG H W ω h hs3).1
      (pulse_presence ς hς G hG H W ω h hs3).1 (pulse_presence ς hς G hG H W ω h hs3).2
      (hrow 0) (by norm_num) hS
    refine le_trans ?_ hd
    simp only [Lc]
    have : (uTeach - 3 * (4450 / 100) * (901 / 1000)) ≤
        ((run).input s k - ∑ l, mindRelation ((run).state s) k l * mindActivity ((run).state s) l) := by
      linarith [(abs_le.mp hp).2]
    nlinarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
  have hW1 := display_rows ς hς G hG H W ω h.noise h.display ⟨zero_le_one, le_rfl⟩ k h.hk 0
  have hξ := SmallNoise.rel_incr h.noise one_mem (1 + dTeach) ⟨hend.1, (pulse_mem hend).2⟩ k 0
  have hU := uTeach_mul
  have hnum : (2199 / 100 : ℝ) + 5 / 10 ^ 7 + 2 * bPrep < (1 + dTeach - 1) * Lc := by
    simp only [Lc, add_sub_cancel_left]
    have hexp : dTeach * ((1 / 200) * (1 / 100) * (358 / 1000) * (uTeach - 3 * (4450 / 100) * (901 / 1000)) -
        (1 / 100) * (99 / 100) * xTaught * (362 / 1000 + 4450 / 100)) =
        (1 / 200) * (1 / 100) * (358 / 1000) * (uTeach * dTeach) -
          dTeach * ((1 / 200) * (1 / 100) * (358 / 1000) * (3 * (4450 / 100) * (901 / 1000)) +
            (1 / 100) * (99 / 100) * xTaught * (362 / 1000 + 4450 / 100)) := by ring
    rw [hexp, hU]
    simp only [xTaught, bPrep, dTeach]
    norm_num
  linarith [(abs_le.mp hW1).1, (abs_le.mp hξ).1]

/-- (7) The taught address's two other entries stay below `7.7·10⁻⁷`. -/
theorem pulse_taught_others (h : PulseHyp ς hς G hG H W ω k k') {t : ℝ}
    (ht : t ∈ Icc (1 : ℝ) (1 + dTeach)) (j : Fin 3) (hj : j ≠ 0) :
    |mindRelation ((run).state t) k j| ≤ 77 / 10 ^ 8 := by
  let F : ℝ := (1 / 100) * ((1 / 100) * (21 / 10 ^ 10) * (uTeach + 1 / 1000 + 3 / 1000 +
    3 * (4450 / 100) * (901 / 1000)) + (99 / 100) * xTaught * (21 / 10 ^ 10))
  let c : ℝ := (1 / 100) * ((99 / 100) * xTaught)
  have hX : 0 < xTaught := by unfold xTaught bPrep dTeach; norm_num
  have hb := family_bound ς hς G hG H W ω (fun _ : Unit ↦ (k, j)) (a := 1) (t := t)
    (W0 := 5 / 10 ^ 7) (b := 2 * bPrep) (F := F) (c := c) (D := dTeach) zero_le_one ht.1
    (by linarith [ht.2]) (by simp only [c, xTaught, bPrep, dTeach]; norm_num) (by norm_num)
    (by linarith [bPrep_nonneg]) (by have := uTeach_pos; positivity) (by positivity)
    (fun _ ↦ display_rows ς hς G hG H W ω h.noise h.display ⟨zero_le_one, le_rfl⟩ k h.hk j)
    (fun r hr _ ↦ SmallNoise.rel_incr h.noise one_mem r ⟨hr.1, hr.2.trans (pulse_mem ht).2⟩ k j) (by
      intro r hr _
      have hr2 : r ∈ Ioc (1 : ℝ) (1 + dTeach) := ⟨hr.1, hr.2.trans ht.2⟩
      have hr3 : r ∈ Icc (1 : ℝ) (1 + dTeach) := ⟨hr.1.le, hr2.2⟩
      have hr' := pulse_mem hr3
      have hz := ((run).realPath r).property
      have hd := drift_abs_le hς ((run).state r) hz ((run).input r) ((run).pulse r)
        ((run).pulse_mem r) k j (Ui := uTeach + 1 / 1000) (X := 901 / 1000) (Xi := xTaught)
        (Cj := 21 / 10 ^ 10) (Wrow := 4450 / 100)
        (Wij := ‖fun _ : Unit ↦ (run).state r (Sum.inl (k, j) : CoordinateIndex (Fin 3) 2 Unit Unit)‖)
        ⟨(run).input_nonneg r k, (h.pulse r hr2).2.1⟩
        (fun i ↦ act_le' ς hς G hG H W ω h.noise hr' i) (pulse_taught_low ς hς G hG H W ω h hr3).1
        ((pulse_presences ς hς G hG H W ω h hr3 j).2 hj)
        (fun l ↦ pulse_taught_row ς hς G hG H W ω h hr3 l)
        (norm_le_pi_norm (fun _ : Unit ↦ (run).state r (Sum.inl (k, j) : CoordinateIndex (Fin 3) 2 Unit Unit)) ())
      exact hd.trans (le_of_eq (by simp only [F, c]; ring))) ()
  refine hb.trans ?_
  have hU := uTeach_mul
  simp only [F, c]
  rw [div_le_iff₀ (by simp only [xTaught, bPrep, dTeach]; norm_num)]
  have hexp : (1 / 100) * ((1 / 100) * (21 / 10 ^ 10) * (uTeach + 1 / 1000 + 3 / 1000 +
      3 * (4450 / 100) * (901 / 1000)) + (99 / 100) * xTaught * (21 / 10 ^ 10)) * dTeach =
      (1 / 100) * (1 / 100) * (21 / 10 ^ 10) * (uTeach * dTeach) +
        (1 / 100) * ((1 / 100) * (21 / 10 ^ 10) * (4 / 1000 + 3 * (4450 / 100) * (901 / 1000)) +
          (99 / 100) * xTaught * (21 / 10 ^ 10)) * dTeach := by ring
  rw [hexp, hU]
  simp only [xTaught, bPrep, dTeach]
  norm_num

/-- (8) The offered content's row stays below `.0711` through the pulse. -/
theorem pulse_offered_row (h : PulseHyp ς hς G hG H W ω k k') {t : ℝ}
    (ht : t ∈ Icc (1 : ℝ) (1 + dTeach)) (l : Fin 3) :
    |mindRelation ((run).state t) 0 l| ≤ 711 / 10000 := by
  let F : ℝ := (1 / 100) * ((1 / 100) * (362 / 1000) * (1 / 1000 + 3 / 1000 + 0) +
    (99 / 100) * (901 / 1000) * (362 / 1000))
  let c : ℝ := (1 / 100) * ((1 / 100) * (362 / 1000) * (3 * (901 / 1000)) + (99 / 100) * (901 / 1000))
  have hb := family_bound ς hς G hG H W ω (fun l : Fin 3 ↦ (0, l)) (a := 1) (t := t)
    (W0 := 71 / 1000) (b := 2 * bPrep) (F := F) (c := c) (D := dTeach) zero_le_one ht.1
    (by linarith [ht.2]) (by simp only [c, dTeach]; norm_num) (by norm_num)
    (by linarith [bPrep_nonneg]) (by positivity) (by positivity)
    (fun l ↦ display_relations ς hς G hG H W ω h.noise h.display ⟨zero_le_one, le_rfl⟩ 0 l)
    (fun r hr l ↦ SmallNoise.rel_incr h.noise one_mem r ⟨hr.1, hr.2.trans (pulse_mem ht).2⟩ 0 l) (by
      intro r hr l
      have hr2 : r ∈ Ioc (1 : ℝ) (1 + dTeach) := ⟨hr.1, hr.2.trans ht.2⟩
      have hr3 : r ∈ Icc (1 : ℝ) (1 + dTeach) := ⟨hr.1.le, hr2.2⟩
      have hr' := pulse_mem hr3
      have hz := ((run).realPath r).property
      let Wr := ‖fun j ↦ (run).state r (Sum.inl (0, j) : CoordinateIndex (Fin 3) 2 Unit Unit)‖
      have hrow (j : Fin 3) : |mindRelation ((run).state r) 0 j| ≤ Wr :=
        norm_le_pi_norm (fun j ↦ (run).state r (Sum.inl (0, j) : CoordinateIndex (Fin 3) 2 Unit Unit)) j
      have hd := drift_abs_le hς ((run).state r) hz ((run).input r) ((run).pulse r)
        ((run).pulse_mem r) 0 l (Ui := 1 / 1000) (X := 901 / 1000) (Xi := 901 / 1000)
        (Cj := 362 / 1000) (Wrow := Wr) (Wij := Wr)
        ⟨(run).input_nonneg r 0, h.input_other ς hς G hG H W ω hr2 0 (Ne.symm h.hk)⟩
        (fun j ↦ act_le' ς hς G hG H W ω h.noise hr' j) (act_le' ς hς G hG H W ω h.noise hr' 0)
        (pulse_presences ς hς G hG H W ω h hr3 l).1 hrow (hrow l)
      exact hd.trans (le_of_eq (by simp only [F, c]; ring))) l
  refine hb.trans ?_
  simp only [F, c, bPrep, dTeach]
  norm_num

/-- (8') The offered content's two cross relations stay below `5.1·10⁻⁷`. -/
theorem pulse_offered_cross (h : PulseHyp ς hς G hG H W ω k k') {t : ℝ}
    (ht : t ∈ Icc (1 : ℝ) (1 + dTeach)) (j : Fin 3) (hj : j ≠ 0) :
    |mindRelation ((run).state t) 0 j| ≤ 51 / 10 ^ 8 := by
  let F : ℝ := (1 / 100) * ((1 / 100) * (21 / 10 ^ 10) * (1 / 1000 + 3 / 1000 + 3 * (711 / 10000) * (901 / 1000)) +
    (99 / 100) * (901 / 1000) * (21 / 10 ^ 10))
  let c : ℝ := (1 / 100) * ((99 / 100) * (901 / 1000))
  have hb := family_bound ς hς G hG H W ω (fun _ : Unit ↦ (0, j)) (a := 1) (t := t)
    (W0 := 5 / 10 ^ 7) (b := 2 * bPrep) (F := F) (c := c) (D := dTeach) zero_le_one ht.1
    (by linarith [ht.2]) (by simp only [c, dTeach]; norm_num) (by norm_num)
    (by linarith [bPrep_nonneg]) (by positivity) (by positivity)
    (fun _ ↦ display_cross ς hς G hG H W ω h.noise h.display ⟨zero_le_one, le_rfl⟩ j hj)
    (fun r hr _ ↦ SmallNoise.rel_incr h.noise one_mem r ⟨hr.1, hr.2.trans (pulse_mem ht).2⟩ 0 j) (by
      intro r hr _
      have hr2 : r ∈ Ioc (1 : ℝ) (1 + dTeach) := ⟨hr.1, hr.2.trans ht.2⟩
      have hr3 : r ∈ Icc (1 : ℝ) (1 + dTeach) := ⟨hr.1.le, hr2.2⟩
      have hr' := pulse_mem hr3
      have hz := ((run).realPath r).property
      have hd := drift_abs_le hς ((run).state r) hz ((run).input r) ((run).pulse r)
        ((run).pulse_mem r) 0 j (Ui := 1 / 1000) (X := 901 / 1000) (Xi := 901 / 1000)
        (Cj := 21 / 10 ^ 10) (Wrow := 711 / 10000)
        (Wij := ‖fun _ : Unit ↦ (run).state r (Sum.inl (0, j) : CoordinateIndex (Fin 3) 2 Unit Unit)‖)
        ⟨(run).input_nonneg r 0, h.input_other ς hς G hG H W ω hr2 0 (Ne.symm h.hk)⟩
        (fun i ↦ act_le' ς hς G hG H W ω h.noise hr' i) (act_le' ς hς G hG H W ω h.noise hr' 0)
        ((pulse_presences ς hς G hG H W ω h hr3 j).2 hj)
        (fun l ↦ pulse_offered_row ς hς G hG H W ω h hr3 l)
        (norm_le_pi_norm (fun _ : Unit ↦ (run).state r (Sum.inl (0, j) : CoordinateIndex (Fin 3) 2 Unit Unit)) ())
      exact hd.trans (le_of_eq (by simp only [F, c]; ring))) ()
  refine hb.trans ?_
  simp only [F, c, bPrep, dTeach]
  norm_num

end
end MindFormal.A705SupportPrograms.Page
