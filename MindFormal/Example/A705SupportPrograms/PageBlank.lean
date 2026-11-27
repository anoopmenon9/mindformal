import MindFormal.Example.A705SupportPrograms.PagePulse

set_option linter.style.header false
set_option linter.style.longLine false

/-! 25.7 part 2, the blank and the probe: relation envelopes from the end of the pulse to any
time before the query deadline, with the base input blanked and then the instruction presented,
and the most recent act's `.001` return throughout. -/
namespace MindFormal.A705SupportPrograms.Page
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- The blank's start. -/
def tBlank : ℝ := 1 + dTeach

theorem tProbe_eq : tProbe = tBlank + 3 / 10 := by unfold tProbe tBlank; ring
theorem tDead_eq : tDead = tBlank + 3 / 10 + 8 / 100 := by unfold tDead tProbe tBlank; ring
theorem tDead_lt : tDead < 3 / 2 := by unfold tDead tProbe dTeach; norm_num
theorem tBlank_mem : tBlank ∈ Icc (0 : ℝ) (3 / 2) := by
  unfold tBlank dTeach; constructor <;> norm_num

/-- The late lesson's received input through `T`: during the blank at most `.001` everywhere, and
from the probe's opening between `1` and `1.001` at the offered content, at most `.001` elsewhere. -/
def LateInput (T : ℝ) (G' : PhysicalGlobalData 3 2 Unit Unit) : Prop :=
  ∀ r ∈ Ioc tBlank T, (∀ i, i ≠ 0 → G'.input r i ≤ 1 / 1000) ∧ G'.input r 0 ≤ 1001 / 1000 ∧
    (r ≤ tProbe → G'.input r 0 ≤ 1 / 1000) ∧ (tProbe < r → 1 ≤ G'.input r 0)

variable {Ω : Type*} [MeasurableSpace Ω] (ς : ℝ) (hς : 0 < ς)
  (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G) (H : ℝ≥0)
  (W : ConstructedWorld (PageFamily.mind (PageBank.parameters ς hς)) G) (ω : Ω)

local notation "run" => StateExperiment.supportHistory
  (PageBank.experimentWorld noProgram ς hς G hG H W) ω

variable {k k' : Fin 3}

/-- The common late hypotheses: the pulse hypotheses and the late input through `T ≤` the
query deadline. -/
structure LateHyp (k k' : Fin 3) (T : ℝ) : Prop where
  pulse : PulseHyp ς hς G hG H W ω k k'
  hT : tBlank ≤ T
  hTd : T ≤ tDead
  input : LateInput T (run)

theorem late_mem {T t : ℝ} (hT : T ≤ tDead) (ht : t ∈ Icc tBlank T) : t ∈ Icc (0 : ℝ) (3 / 2) :=
  ⟨tBlank_mem.1.trans ht.1, ht.2.trans (hT.trans tDead_lt.le)⟩

theorem late_dur {T t : ℝ} (hT : T ≤ tDead) (ht : t ∈ Icc tBlank T) : t - tBlank ≤ 2 / 5 := by
  have := tDead_eq; linarith [ht.2]

theorem LateHyp.input_bound {T : ℝ} (h : LateHyp ς hς G hG H W ω k k' T) {r : ℝ}
    (hr : r ∈ Ioc tBlank T) (i : Fin 3) : (run).input r i ≤ 1001 / 1000 := by
  by_cases hi : i = 0
  · subst hi; exact (h.input r hr).2.1
  · exact ((h.input r hr).1 i hi).trans (by norm_num)

theorem pulse_end_mem : tBlank ∈ Icc (1 : ℝ) (1 + dTeach) :=
  ⟨by unfold tBlank; linarith [dTeach_pos], le_rfl⟩

/-- A late row family's Gronwall envelope with crude presences and activities. -/
theorem late_row {T : ℝ} (h : LateHyp ς hς G hG H W ω k k' T) {t : ℝ} (ht : t ∈ Icc tBlank T)
    (i : Fin 3) {W0 Ui : ℝ} (hW0 : 0 ≤ W0)
    (hstart : ∀ l, |mindRelation ((run).state tBlank) i l| ≤ W0)
    (hu : ∀ r ∈ Ioc tBlank T, (run).input r i ≤ Ui) (hUi : 0 ≤ Ui) (l : Fin 3) :
    |mindRelation ((run).state t) i l| ≤
      (W0 + 2 * bPrep + (1 / 100) * ((1 / 100) * 1 * (Ui + 3 / 1000 + 0) + (99 / 100) * (901 / 1000) * 1) * (2 / 5)) /
        (1 - (1 / 100) * ((1 / 100) * 1 * (3 * (901 / 1000)) + (99 / 100) * (901 / 1000)) * (2 / 5)) := by
  have hb := family_bound ς hς G hG H W ω (fun l : Fin 3 ↦ (i, l)) (a := tBlank) (t := t)
    (W0 := W0) (b := 2 * bPrep)
    (F := (1 / 100) * ((1 / 100) * 1 * (Ui + 3 / 1000 + 0) + (99 / 100) * (901 / 1000) * 1))
    (c := (1 / 100) * ((1 / 100) * 1 * (3 * (901 / 1000)) + (99 / 100) * (901 / 1000)))
    (D := 2 / 5) tBlank_mem.1 ht.1 (late_dur h.hTd ht) (by norm_num) hW0
    (by linarith [bPrep_nonneg]) (by positivity) (by positivity) hstart
    (fun r hr l ↦ SmallNoise.rel_incr h.pulse.noise tBlank_mem r
      ⟨hr.1, hr.2.trans (late_mem h.hTd ht).2⟩ i l) (by
      intro r hr l
      have hr2 : r ∈ Ioc tBlank T := ⟨hr.1, hr.2.trans ht.2⟩
      have hr' := late_mem h.hTd (show r ∈ Icc tBlank T from ⟨hr.1.le, hr2.2⟩)
      have hz := ((run).realPath r).property
      let Wr := ‖fun j ↦ (run).state r (Sum.inl (i, j) : CoordinateIndex (Fin 3) 2 Unit Unit)‖
      have hrow (j : Fin 3) : |mindRelation ((run).state r) i j| ≤ Wr :=
        norm_le_pi_norm (fun j ↦ (run).state r (Sum.inl (i, j) : CoordinateIndex (Fin 3) 2 Unit Unit)) j
      have hd := drift_abs_le hς ((run).state r) hz ((run).input r) ((run).pulse r)
        ((run).pulse_mem r) i l (Ui := Ui) (X := 901 / 1000) (Xi := 901 / 1000) (Cj := 1)
        (Wrow := Wr) (Wij := Wr) ⟨(run).input_nonneg r i, hu r hr2⟩
        (fun j ↦ act_le' ς hς G hG H W ω h.pulse.noise hr' j)
        (act_le' ς hς G hG H W ω h.pulse.noise hr' i)
        (Saturation.ratio_bounds (hz.2 l ())).2.le hrow (hrow l)
      exact hd.trans (le_of_eq (by ring))) l
  exact hb

/-- The late envelopes: the taught row below `44.68`, the offered row below `.075`, the other
address's row below `.0036`. -/
theorem late_rows {T : ℝ} (h : LateHyp ς hς G hG H W ω k k' T) {t : ℝ} (ht : t ∈ Icc tBlank T)
    (l : Fin 3) :
    |mindRelation ((run).state t) k l| ≤ 4468 / 100 ∧
      |mindRelation ((run).state t) 0 l| ≤ 75 / 1000 ∧
      |mindRelation ((run).state t) k' l| ≤ 36 / 10000 := by
  have hP := h.pulse
  refine ⟨?_, ?_, ?_⟩
  · have hb := late_row ς hς G hG H W ω h ht k (W0 := 4450 / 100) (Ui := 1 / 1000) (by norm_num)
      (fun l ↦ pulse_taught_row ς hς G hG H W ω hP pulse_end_mem l)
      (fun r hr ↦ (h.input r hr).1 k hP.hk) (by norm_num) l
    refine hb.trans ?_
    unfold bPrep; norm_num
  · have hb := late_row ς hς G hG H W ω h ht 0 (W0 := 711 / 10000) (Ui := 1001 / 1000) (by norm_num)
      (fun l ↦ pulse_offered_row ς hς G hG H W ω hP pulse_end_mem l)
      (fun r hr ↦ (h.input r hr).2.1) (by norm_num) l
    refine hb.trans ?_
    unfold bPrep; norm_num
  · have hb := late_row ς hς G hG H W ω h ht k' (W0 := 51 / 10 ^ 8) (Ui := 1 / 1000) (by norm_num)
      (fun l ↦ pulse_other_row ς hς G hG H W ω hP pulse_end_mem l)
      (fun r hr ↦ (h.input r hr).1 k' hP.hk') (by norm_num) l
    refine hb.trans ?_
    unfold bPrep; norm_num

/-- A late single entry's envelope with a crude presence and the receiver row's envelope. -/
theorem late_entry {T : ℝ} (h : LateHyp ς hς G hG H W ω k k' T) {t : ℝ} (ht : t ∈ Icc tBlank T)
    (i j : Fin 3) {W0 Ui Wr : ℝ} (hW0 : 0 ≤ W0) (hWr : 0 ≤ Wr)
    (hstart : |mindRelation ((run).state tBlank) i j| ≤ W0)
    (hu : ∀ r ∈ Ioc tBlank T, (run).input r i ≤ Ui) (hUi : 0 ≤ Ui)
    (hrow : ∀ r ∈ Icc tBlank T, ∀ l, |mindRelation ((run).state r) i l| ≤ Wr) :
    |mindRelation ((run).state t) i j| ≤
      (W0 + 2 * bPrep + (1 / 100) * ((1 / 100) * 1 * (Ui + 3 / 1000 + 3 * Wr * (901 / 1000)) +
        (99 / 100) * (901 / 1000) * 1) * (2 / 5)) /
        (1 - (1 / 100) * ((99 / 100) * (901 / 1000)) * (2 / 5)) := by
  have hb := family_bound ς hς G hG H W ω (fun _ : Unit ↦ (i, j)) (a := tBlank) (t := t)
    (W0 := W0) (b := 2 * bPrep)
    (F := (1 / 100) * ((1 / 100) * 1 * (Ui + 3 / 1000 + 3 * Wr * (901 / 1000)) + (99 / 100) * (901 / 1000) * 1))
    (c := (1 / 100) * ((99 / 100) * (901 / 1000)))
    (D := 2 / 5) tBlank_mem.1 ht.1 (late_dur h.hTd ht) (by norm_num) hW0
    (by linarith [bPrep_nonneg]) (by positivity) (by positivity) (fun _ ↦ hstart)
    (fun r hr _ ↦ SmallNoise.rel_incr h.pulse.noise tBlank_mem r
      ⟨hr.1, hr.2.trans (late_mem h.hTd ht).2⟩ i j) (by
      intro r hr _
      have hr2 : r ∈ Ioc tBlank T := ⟨hr.1, hr.2.trans ht.2⟩
      have hr3 : r ∈ Icc tBlank T := ⟨hr.1.le, hr2.2⟩
      have hr' := late_mem h.hTd hr3
      have hz := ((run).realPath r).property
      have hd := drift_abs_le hς ((run).state r) hz ((run).input r) ((run).pulse r)
        ((run).pulse_mem r) i j (Ui := Ui) (X := 901 / 1000) (Xi := 901 / 1000) (Cj := 1)
        (Wrow := Wr)
        (Wij := ‖fun _ : Unit ↦ (run).state r (Sum.inl (i, j) : CoordinateIndex (Fin 3) 2 Unit Unit)‖)
        ⟨(run).input_nonneg r i, hu r hr2⟩
        (fun l ↦ act_le' ς hς G hG H W ω h.pulse.noise hr' l)
        (act_le' ς hς G hG H W ω h.pulse.noise hr' i)
        (Saturation.ratio_bounds (hz.2 j ())).2.le (hrow r hr3)
        (norm_le_pi_norm (fun _ : Unit ↦ (run).state r (Sum.inl (i, j) : CoordinateIndex (Fin 3) 2 Unit Unit)) ())
      exact hd.trans (le_of_eq (by ring))) ()
  exact hb

/-- The late small entries: the taught address's two others below `.0085`, the offered content's
two cross relations below `.0037`. -/
theorem late_small {T : ℝ} (h : LateHyp ς hς G hG H W ω k k' T) {t : ℝ} (ht : t ∈ Icc tBlank T)
    (j : Fin 3) (hj : j ≠ 0) :
    |mindRelation ((run).state t) k j| ≤ 85 / 10000 ∧ |mindRelation ((run).state t) 0 j| ≤ 37 / 10000 := by
  have hP := h.pulse
  constructor
  · have hb := late_entry ς hς G hG H W ω h ht k j (W0 := 77 / 10 ^ 8) (Ui := 1 / 1000)
      (Wr := 4468 / 100) (by norm_num) (by norm_num)
      (pulse_taught_others ς hς G hG H W ω hP pulse_end_mem j hj)
      (fun r hr ↦ (h.input r hr).1 k hP.hk) (by norm_num)
      (fun r hr l ↦ (late_rows ς hς G hG H W ω h hr l).1)
    refine hb.trans ?_
    unfold bPrep; norm_num
  · have hb := late_entry ς hς G hG H W ω h ht 0 j (W0 := 51 / 10 ^ 8) (Ui := 1001 / 1000)
      (Wr := 75 / 1000) (by norm_num) (by norm_num)
      (pulse_offered_cross ς hς G hG H W ω hP pulse_end_mem j hj)
      (fun r hr ↦ (h.input r hr).2.1) (by norm_num)
      (fun r hr l ↦ (late_rows ς hς G hG H W ω h hr l).2.1)
    refine hb.trans ?_
    unfold bPrep; norm_num

/-- The learned relation stays above `21.82` through the blank and the probe. -/
theorem late_learned {T : ℝ} (h : LateHyp ς hς G hG H W ω k k' T) {t : ℝ} (ht : t ∈ Icc tBlank T) :
    (2182 / 100 : ℝ) ≤ mindRelation ((run).state t) k 0 := by
  have hP := h.pulse
  have hmv := entry_move ς hς G hG H W ω k 0 tBlank_mem.1 ht.1
    (K := (1 / 100) * ((1 / 100) * 1 * (1 / 1000 + 3 / 1000 + 3 * (4468 / 100) * (901 / 1000)) +
      (99 / 100) * (901 / 1000) * (1 + 4468 / 100))) (b := 2 * bPrep) (by
      intro s hs
      have hs3 : s ∈ Icc tBlank T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have hs2 : s ∈ Ioc tBlank T := ⟨hs.1, hs3.2⟩
      have hs' := late_mem h.hTd hs3
      have hz := ((run).realPath s).property
      exact drift_abs_le hς ((run).state s) hz ((run).input s) ((run).pulse s)
        ((run).pulse_mem s) k 0 (Ui := 1 / 1000) (X := 901 / 1000) (Xi := 901 / 1000) (Cj := 1)
        (Wrow := 4468 / 100) (Wij := 4468 / 100) ⟨(run).input_nonneg s k, (h.input s hs2).1 k hP.hk⟩
        (fun l ↦ act_le' ς hς G hG H W ω hP.noise hs' l) (act_le' ς hς G hG H W ω hP.noise hs' k)
        (Saturation.ratio_bounds (hz.2 0 ())).2.le (fun l ↦ (late_rows ς hς G hG H W ω h hs3 l).1)
        ((late_rows ς hς G hG H W ω h hs3 0).1))
    (SmallNoise.rel_incr hP.noise tBlank_mem t ⟨ht.1, (late_mem h.hTd ht).2⟩ k 0)
  have hW := pulse_learned ς hς G hG H W ω hP
  have hdur := late_dur h.hTd ht
  have hdur0 : 0 ≤ t - tBlank := by linarith [ht.1]
  have hmv' := (abs_le.mp hmv).1
  have hK : (1 / 100) * ((1 / 100) * 1 * (1 / 1000 + 3 / 1000 + 3 * (4468 / 100) * (901 / 1000)) +
      (99 / 100) * (901 / 1000) * (1 + 4468 / 100)) * (t - tBlank) ≤ 17 / 100 := by nlinarith
  have hb : 2 * bPrep ≤ 1 / 10 ^ 8 := by unfold bPrep; norm_num
  have hWb : mindRelation ((run).state tBlank) k 0 = mindRelation ((run).state (1 + dTeach)) k 0 := rfl
  linarith

end
end MindFormal.A705SupportPrograms.Page
