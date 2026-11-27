import MindFormal.Chapters.Ch16.A705SharedDescriptions.PairWorld
import MindFormal.Run.A630TwoRaces.FirstTime
import MindFormal.Run.GroupsWorld.NativeMargins
import MindFormal.Run.CountableContinuationRepair.SharpEvent

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! 19.29 part 6: the pair's native acts and its answer read on one realized history. On
any history whose two realizations keep every innovation within `10⁻⁶` through `19/2`, each
mind's first recorded act is its own content in `[23/4, 6]` when its bit is one and there is
no act through `13/2` when its bit is zero; the returned input from `13/2` is therefore exactly
the partner's bit on content `1`; and each mind's answer content is aware at `19/2` exactly
when both bits are one. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A630TwoRaces CountableContinuationRepair
open scoped NNReal

/-- The pair's horizon `19/2`. -/
def pairH : ℝ≥0 := ⟨19 / 2, by norm_num⟩

theorem pairH_coe : (pairH : ℝ) = 19 / 2 := rfl

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {B : Fin 36 → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B} {hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s}
  {X : PairSetup ℱ}

/-- The action guard on a realization: an output port's activity less `7/200`, the answer
content `−1`. -/
theorem pair_guard {ω : Ω} {a : Bool} (R : SharpRealization (pairExperiment hB hnull X) a ω)
    {s : ℝ} (hs : s ∈ Icc 0 (pairH : ℝ)) (i : Fin 3) :
    (pairExperiment hB hnull X).observed.nativeGuard pairH ω a false s i =
      if i.val < 2 then mindActivity (R.path.state s) i - 7 / 200 else -1 := by
  have hp : PhysicalMindState ((pairExperiment hB hnull X).observed.path a s.toNNReal ω) := by
    rw [← R.state s]; exact R.path.physical s
  rw [guardProcess_native (pairExperiment hB hnull X).observed a false pairH ω hs i]
  have hstate : physicalRetract ((pairExperiment hB hnull X).observed.path a s.toNNReal ω) =
      ⟨_, hp⟩ := Subtype.ext (physicalRetract_of_physical hp)
  simp only [guardProcess, hstate, PhysicalNativeReads.guards, ContinuousMap.coe_mk,
    Bool.false_eq_true, ite_false]
  rw [R.state s]
  change (if decide (i.val < 2) = true then
      linearRead ((1 : ℚ) : ℝ) (fun b t ↦ ((0 : ℚ) : ℝ)) (mindActivity ((pairExperiment hB hnull X).observed.path a s.toNNReal ω) i,
        mindValue ((pairExperiment hB hnull X).observed.path a s.toNNReal ω) i) -
        ((7 / 200 : ℚ) : ℝ) else -1) = _
  rw [linearRead_apply]
  by_cases hi : i.val < 2
  · simp only [hi, decide_true, ite_true]; push_cast; simp
  · simp only [hi, decide_false, Bool.false_eq_true, ite_false]

/-- The native release of the first action slot is zero. -/
theorem pair_release0 (ω : Ω) (a : Bool) :
    (pairExperiment hB hnull X).observed.nativeRelease pairH ω a false 0 = 0 := by
  unfold ObservedContinuation.nativeRelease
  rw [((pairExperiment hB hnull X).observed.nativeSchedule pairH ω a false).initial_release,
    pair_release hB hnull X a ω false]
  simp

/-- The first slot of a mind's actual action record, as the bit decides it. -/
def FirstAct (b : ℝ) (x : ActionSlot (Fin 3)) : Prop :=
  (b = 1 → ∃ t ∈ Icc (23 / 4 : ℝ) 6, x = (t, Sum.inl 0)) ∧
  (b = 0 → x.2 = Sum.inr () ∨ 13 / 2 < x.1)

/-- The input a realization receives before `13/2`: training, blank and its own cue. -/
theorem pair_input_early {ω : Ω} {a : Bool} (R : SharpRealization (pairExperiment hB hnull X) a ω)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 13 / 2) (i : Fin 3) :
    R.path.input s i = (if s < 4 then 1 / 40 else 0) +
      (if 11 / 2 ≤ s ∧ i.val = 0 then X.bit a ω / 20 else 0) := by
  rw [R.input s]
  have ht : s.toNNReal ≤ pairH := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs0, pairH_coe]; linarith
  rw [pair_input_eq hB hnull X ht ω a i]
  unfold pairInput pairReturn
  rw [Real.coe_toNNReal _ hs0]
  have hn : ¬ (13 / 2 : ℝ) ≤ s := not_le.mpr hs
  simp only [hn, false_and, ite_false, add_zero]

/-- Each mind's run through `13/2` on a realization with bounded innovations, from the
prepared start: its first recorded act is decided by its own bit. -/
theorem pair_first_act {ω : Ω} {a : Bool} (R : SharpRealization (pairExperiment hB hnull X) a ω)
    (h0 : (pairExperiment hB hnull X).observed.path a 0 ω = pairStart)
    (hξ : ∀ t ∈ Icc (0 : ℝ) (19 / 2), ∀ c, |R.path.driver t.toNNReal c| ≤ 1 / 10 ^ 6) :
    BandsAt R.path PairChain.Sq (11 / 2) ∧
    FirstAct (X.bit a ω) (((pairExperiment hB hnull X).observed.records pairH ω a false).val.val 0) := by
  have hG : R.path.data = pairDrift a := R.data
  have hst0 : R.path.state 0 = pairStart := by rw [R.state 0]; simpa using h0
  have hS0 : BandsAt R.path PairChain.S0 0 := by
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
    · unfold SharpPath.targetConv
      rw [expConv_zero, hst0]
      exact ⟨le_rfl, le_rfl⟩
    · rw [hst0, Real.toNNReal_zero, R.path.driver_zero]
      simp [pairStart, mindRelation, PairChain.S0]
    · rw [hst0]
      exact ⟨le_rfl, le_rfl⟩
  have hT : ∀ s ∈ Ico (0 : ℝ) 4, ∀ i, R.path.input s i = 1 / 40 := by
    intro s hs i
    rw [pair_input_early R hs.1 (by linarith [hs.2]) i, ite_eq_left hs.2]
    have : ¬ (11 / 2 ≤ s ∧ i.val = 0) := fun h ↦ absurd h.1 (by linarith [hs.2])
    rw [ite_eq_right this, add_zero]
  have hBl : ∀ s ∈ Ico (4 : ℝ) (11 / 2), ∀ i, R.path.input s i = 0 := by
    intro s hs i
    rw [pair_input_early R (by linarith [hs.1]) (by linarith [hs.2]) i, ite_eq_right (not_lt.mpr hs.1)]
    have : ¬ (11 / 2 ≤ s ∧ i.val = 0) := fun h ↦ absurd h.1 (by linarith [hs.2])
    rw [ite_eq_right this, add_zero]
  obtain ⟨hq, hlow⟩ := pair_common R.path hG hξ hS0 hT hBl
  refine ⟨hq, ?_, ?_⟩
  · -- own bit one: the race margin gives the first mark
    intro hb
    have hu : ∀ s ∈ Ico (11 / 2 : ℝ) (13 / 2), ∀ i, R.path.input s i = pairQuery 1 0 i := by
      intro s hs i
      rw [pair_input_early R (by linarith [hs.1]) hs.2 i, ite_eq_right (by linarith [hs.1]), hb]
      unfold pairQuery
      by_cases hi : i.val = 0
      · simp [hi, hs.1]
      · have : ¬ (11 / 2 ≤ s ∧ i.val = 0) := fun h ↦ hi h.2
        rw [ite_eq_right this, ite_eq_right hi]; split_ifs <;> norm_num
    obtain ⟨-, hbefore, hcross, hrest⟩ := pair_on R.path hG hξ hq hu
    apply ObservedContinuation.RaceMargin.native_mark
    have hH : (pairH : ℝ) = 19 / 2 := pairH_coe
    refine ⟨by rw [pair_release0]; norm_num, by rw [hH]; norm_num, ?_, ?_, ?_⟩
    · intro t ht0 ht j
      rw [pair_release0] at ht0
      have htH : t ∈ Icc 0 (pairH : ℝ) := ⟨ht0, by rw [hH]; linarith⟩
      rw [pair_guard R htH j]
      split_ifs with hj
      · rcases le_total t (11 / 2) with h1 | h1
        · linarith [hlow t ⟨ht0, h1⟩ j]
        · linarith [hbefore t ⟨h1, ht.le⟩ j]
      · norm_num
    · have htH : (6 : ℝ) ∈ Icc 0 (pairH : ℝ) := ⟨by norm_num, by rw [hH]; norm_num⟩
      rw [pair_guard R htH 0]
      simp only [Fin.val_zero, Nat.ofNat_pos, ite_true]
      linarith
    · intro t ht j hj hgj
      have htH : t ∈ Icc 0 (pairH : ℝ) := ⟨by linarith [ht.1], by rw [hH]; linarith [ht.2]⟩
      rw [pair_guard R htH j] at hgj
      have hj' : j = 1 ∨ j = 2 := by
        fin_cases j
        · exact absurd rfl hj
        · left; rfl
        · right; rfl
      obtain rfl | rfl := hj'
      · simp only [Fin.val_one, Nat.one_lt_ofNat, ite_true] at hgj
        linarith [(hrest t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1]
      · simp at hgj; linarith
  · -- own bit zero: no guard qualifies through 13/2
    intro hb
    have hu : ∀ s ∈ Ico (11 / 2 : ℝ) (13 / 2), ∀ i, R.path.input s i = 0 := by
      intro s hs i
      rw [pair_input_early R (by linarith [hs.1]) hs.2 i, ite_eq_right (by linarith [hs.1]), hb]
      split_ifs <;> norm_num
    obtain ⟨-, hoff⟩ := pair_off R.path hG hξ hq hu
    rw [(pairExperiment hB hnull X).observed.native_record_slot pairH ω a false 0]
    cases he : ((pairExperiment hB hnull X).observed.nativeSearch pairH ω a false 0).event with
    | none => left; rfl
    | some p =>
      right
      have hat := ((pairExperiment hB hnull X).observed.nativeSearch pairH ω a false 0).attained p.1 p.2 he
      have hp0 : 0 ≤ p.1 := by
        have := hat.1; rw [pair_release0] at this; exact this
      by_contra hle
      push Not at hle
      have htH : p.1 ∈ Icc 0 (pairH : ℝ) := ⟨hp0, by rw [pairH_coe]; linarith⟩
      have hg := hat.2.2
      rw [pair_guard R htH p.2] at hg
      split_ifs at hg with hj
      · rcases le_total p.1 (11 / 2) with h1 | h1
        · linarith [hlow p.1 ⟨hp0, h1⟩ p.2]
        · linarith [hoff p.1 ⟨h1, hle⟩ p.2]
      · norm_num at hg

end
end MindFormal.A705SharedDescriptions
