import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirNative
import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirBaseRun
import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirRisk

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! 19.29.38: the base family, 19.29.21's minds with any awareness bars and kinds, in part 6's
world with or without an input end at `19/2`. On one original-noise event each mind's first act is
decided by its own bit and its answer content at `13/2`, `19/2` and `23/2` is located. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A630TwoRaces CountableContinuationRepair
  CountableScopeRepair PairChain
open scoped NNReal ENNReal

/-- Mind `a` is 19.29.21's mind of kind `κ a` with awareness bar `α a`. -/
def baseFam (α : Bool → ℚ) (κ : Bool → Bool) (hα : ∀ a, (baseData (α a) (κ a)).Admissible)
    (endq : Bool) : PairFamily :=
  ⟨fun a ↦ baseData (α a) (κ a), hα, fun _ ↦ rfl, endq⟩

/-- A read time and the answer content's awareness at it, for mind `a`. -/
def famRead {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} [ℱ.IsRightContinuous] {B : Fin 36 → ℝ≥0 → Ω → ℝ}
    (hB : BrownianFiltration μ ℱ B) (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (F : PairFamily) (X : PairSetup ℱ) (Hr : ℝ≥0) (a : Bool) (ω : Ω) : ℝ :=
  if ((F.D a).awarenessBar : ℝ) ≤ mindActivity ((famExperiment hB hnull F X).observed.path a Hr ω) 2
    then 1 else 0

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {B : Fin 36 → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B} {hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s}
  {X : PairSetup ℱ}

theorem famRead_measurable (F : PairFamily) (X : PairSetup ℱ) (Hr : ℝ≥0) (a : Bool) :
    Measurable (famRead hB hnull F X Hr a) := by
  have hpath : Measurable fun ω ↦ (famExperiment hB hnull F X).observed.path a Hr ω :=
    (((famExperiment hB hnull F X).observed.adapted a Hr).mono (ℱ.le Hr)).measurable
  have hx : Measurable fun ω ↦ mindActivity ((famExperiment hB hnull F X).observed.path a Hr ω) 2 :=
    (measurable_pi_apply _).comp hpath
  exact Measurable.ite (measurableSet_le measurable_const hx) measurable_const measurable_const

theorem famRead_01 (F : PairFamily) (X : PairSetup ℱ) (Hr : ℝ≥0) (a : Bool) (ω : Ω) :
    famRead hB hnull F X Hr a ω = 0 ∨ famRead hB hnull F X Hr a ω = 1 := by
  unfold famRead; split_ifs <;> simp

variable {α : Bool → ℚ} {κ : Bool → Bool} {hα : ∀ a, (baseData (α a) (κ a)).Admissible} {endq : Bool}

/-- A base mind's action guard: an output port's activity less `7/200`, the answer content `−1`. -/
theorem base_guard {H : ℝ≥0} {ω : Ω} {a : Bool}
    (R : SharpRealization (famExperiment hB hnull (baseFam α κ hα endq) X) a ω) {s : ℝ}
    (hs : s ∈ Icc 0 (H : ℝ)) (i : Fin 3) :
    (famExperiment hB hnull (baseFam α κ hα endq) X).observed.nativeGuard H ω a false s i =
      if i.val < 2 then mindActivity (R.path.state s) i - 7 / 200 else -1 := by
  rw [fam_guard (fun _ ↦ rfl) (fun _ ↦ rfl) R hs i]
  split_ifs
  · change mindActivity (R.path.state s) i + ∑ b : Fin 2, ((0 : ℚ) : ℝ) * _ - ((7 / 200 : ℚ) : ℝ) = _
    push_cast; simp
  · rfl

theorem base_data {ω : Ω} {a : Bool}
    (R : SharpRealization (famExperiment hB hnull (baseFam α κ hα endq) X) a ω) :
    R.path.data = pairDrift (κ a) := R.data

/-- Each base mind's run through `13/2`: its first recorded act is decided by its own bit. -/
theorem base_first_act {H : ℝ≥0} (hH : (19 / 2 : ℝ) ≤ H) {ω : Ω} {a : Bool}
    (R : SharpRealization (famExperiment hB hnull (baseFam α κ hα endq) X) a ω)
    (h0 : (famExperiment hB hnull (baseFam α κ hα endq) X).observed.path a 0 ω = pairStart)
    (hξ : ∀ t ∈ Icc (0 : ℝ) H, ∀ c, |R.path.driver t.toNNReal c| ≤ 1 / 10 ^ 6) :
    BandsAt R.path Sq (11 / 2) ∧
    FirstAct (X.bit a ω) (((famExperiment hB hnull (baseFam α κ hα endq) X).observed.records H ω a false).val.val 0) := by
  have hG := base_data R
  have hξ' : ∀ t ∈ Icc (0 : ℝ) (19 / 2), ∀ c, |R.path.driver t.toNNReal c| ≤ 1 / 10 ^ 6 :=
    fun t ht c ↦ hξ t ⟨ht.1, ht.2.trans hH⟩ c
  have hst0 : R.path.state 0 = pairStart := by rw [R.state 0]; simpa using h0
  have hS0 : BandsAt R.path S0 0 := by
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
    · unfold SharpPath.targetConv
      rw [expConv_zero, hst0]
      exact ⟨le_rfl, le_rfl⟩
    · rw [hst0, Real.toNNReal_zero, R.path.driver_zero]
      simp [pairStart, mindRelation, S0]
    · rw [hst0]
      exact ⟨le_rfl, le_rfl⟩
  have hT : ∀ s ∈ Ico (0 : ℝ) 4, ∀ i, R.path.input s i = 1 / 40 := by
    intro s hs i
    rw [fam_input_early R hs.1 (by linarith [hs.2]) i, ite_eq_left hs.2]
    have : ¬ (11 / 2 ≤ s ∧ i.val = 0) := fun h ↦ absurd h.1 (by linarith [hs.2])
    rw [ite_eq_right this, add_zero]
  have hBl : ∀ s ∈ Ico (4 : ℝ) (11 / 2), ∀ i, R.path.input s i = 0 := by
    intro s hs i
    rw [fam_input_early R (by linarith [hs.1]) (by linarith [hs.2]) i, ite_eq_right (not_lt.mpr hs.1)]
    have : ¬ (11 / 2 ≤ s ∧ i.val = 0) := fun h ↦ absurd h.1 (by linarith [hs.2])
    rw [ite_eq_right this, add_zero]
  obtain ⟨hq, hlow⟩ := pair_common R.path hG hξ' hS0 hT hBl
  refine ⟨hq, ?_, ?_⟩
  · intro hb
    have hu : ∀ s ∈ Ico (11 / 2 : ℝ) (13 / 2), ∀ i, R.path.input s i = pairQuery 1 0 i := by
      intro s hs i
      rw [fam_input_early R (by linarith [hs.1]) hs.2 i, ite_eq_right (by linarith [hs.1]), hb]
      unfold pairQuery
      by_cases hi : i.val = 0
      · simp [hi, hs.1]
      · have : ¬ (11 / 2 ≤ s ∧ i.val = 0) := fun h ↦ hi h.2
        rw [ite_eq_right this, ite_eq_right hi]; split_ifs <;> norm_num
    obtain ⟨-, hbefore, hcross, hrest⟩ := pair_on R.path hG hξ' hq hu
    apply ObservedContinuation.RaceMargin.native_mark
    refine ⟨by rw [fam_release0]; norm_num, by linarith, ?_, ?_, ?_⟩
    · intro t ht0 ht j
      rw [fam_release0] at ht0
      have htH : t ∈ Icc 0 (H : ℝ) := ⟨ht0, by linarith⟩
      rw [base_guard R htH j]
      split_ifs with hj
      · rcases le_total t (11 / 2) with h1 | h1
        · linarith [hlow t ⟨ht0, h1⟩ j]
        · linarith [hbefore t ⟨h1, ht.le⟩ j]
      · norm_num
    · have htH : (6 : ℝ) ∈ Icc 0 (H : ℝ) := ⟨by norm_num, by linarith⟩
      rw [base_guard R htH 0]
      simp only [Fin.val_zero, Nat.ofNat_pos, ite_true]
      linarith
    · intro t ht j hj hgj
      have htH : t ∈ Icc 0 (H : ℝ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [base_guard R htH j] at hgj
      have hj' : j = 1 ∨ j = 2 := by
        fin_cases j
        · exact absurd rfl hj
        · left; rfl
        · right; rfl
      obtain rfl | rfl := hj'
      · simp only [Fin.val_one, Nat.one_lt_ofNat, ite_true] at hgj
        linarith [(hrest t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1]
      · simp at hgj; linarith
  · intro hb
    have hu : ∀ s ∈ Ico (11 / 2 : ℝ) (13 / 2), ∀ i, R.path.input s i = 0 := by
      intro s hs i
      rw [fam_input_early R (by linarith [hs.1]) hs.2 i, ite_eq_right (by linarith [hs.1]), hb]
      split_ifs <;> norm_num
    obtain ⟨-, hoff⟩ := pair_off R.path hG hξ' hq hu
    rw [(famExperiment hB hnull (baseFam α κ hα endq) X).observed.native_record_slot H ω a false 0]
    cases he : ((famExperiment hB hnull (baseFam α κ hα endq) X).observed.nativeSearch H ω a false 0).event with
    | none => left; rfl
    | some p =>
      right
      have hat := ((famExperiment hB hnull (baseFam α κ hα endq) X).observed.nativeSearch H ω a false 0).attained p.1 p.2 he
      have hp0 : 0 ≤ p.1 := by
        have := hat.1; rw [fam_release0] at this; exact this
      by_contra hle
      push Not at hle
      have htH : p.1 ∈ Icc 0 (H : ℝ) := ⟨hp0, by linarith⟩
      have hg := hat.2.2
      rw [base_guard R htH p.2] at hg
      split_ifs at hg with hj
      · rcases le_total p.1 (11 / 2) with h1 | h1
        · linarith [hlow p.1 ⟨hp0, h1⟩ p.2]
        · linarith [hoff p.1 ⟨h1, hle⟩ p.2]
      · norm_num at hg

/-- The partner's first slot returns on content `i` exactly the partner's bit on content `1`. -/
theorem sendsOn_of_firstAct {b : ℝ} {x : ActionSlot (Fin 3)} (hx : FirstAct b x) (hb : b = 0 ∨ b = 1)
    (i : Fin 3) : SendsOn x i ↔ (b = 1 ∧ i.val = 1) := by
  unfold SendsOn
  rcases hb with rfl | rfl
  · simp only [zero_ne_one, false_and, iff_false, not_and]
    intro h1 h2
    rcases hx.2 rfl with h | h
    · rw [h] at h2; cases h2
    · linarith
  · obtain ⟨t, ht, rfl⟩ := hx.1 rfl
    simp only [Sum.inl.injEq, true_and]
    constructor
    · intro h; exact (pairSwap_eq_zero i).mp h.2.symm
    · intro h; exact ⟨by linarith [ht.2], ((pairSwap_eq_zero i).mpr h).symm⟩

/-- The answer content of a base mind on a history with both realizations' innovations within
`10⁻⁶` through `H ≥ 19/2`: below `10⁻⁵` at `13/2`; at `19/2` in `[10⁻⁵, 3/20000)` when both bits
are one and below `10⁻⁵` otherwise; and, with every input ended at `19/2` and `H ≥ 23/2`, below
`10⁻⁵` at `23/2` when both bits are one. -/
theorem base_answer {H : ℝ≥0} (hH : (19 / 2 : ℝ) ≤ H) {ω : Ω} {a : Bool}
    (R : SharpRealization (famExperiment hB hnull (baseFam α κ hα endq) X) a ω)
    (R' : SharpRealization (famExperiment hB hnull (baseFam α κ hα endq) X) (!a) ω)
    (h0 : ∀ a, (famExperiment hB hnull (baseFam α κ hα endq) X).observed.path a 0 ω = pairStart)
    (hξ : ∀ t ∈ Icc (0 : ℝ) H, ∀ c, |R.path.driver t.toNNReal c| ≤ 1 / 10 ^ 6)
    (hξ' : ∀ t ∈ Icc (0 : ℝ) H, ∀ c, |R'.path.driver t.toNNReal c| ≤ 1 / 10 ^ 6) :
    mindActivity (R.path.state (13 / 2)) 2 < 1 / 100000 ∧
    (X.bit a ω = 1 ∧ X.bit (!a) ω = 1 →
      1 / 100000 ≤ mindActivity (R.path.state (19 / 2)) 2 ∧
      mindActivity (R.path.state (19 / 2)) 2 < 3 / 20000 ∧
      (endq = true → (23 / 2 : ℝ) ≤ H → mindActivity (R.path.state (23 / 2)) 2 < 1 / 100000)) ∧
    (¬ (X.bit a ω = 1 ∧ X.bit (!a) ω = 1) → mindActivity (R.path.state (19 / 2)) 2 < 1 / 100000) := by
  have hG := base_data R
  have hξ19 : ∀ t ∈ Icc (0 : ℝ) (19 / 2), ∀ c, |R.path.driver t.toNNReal c| ≤ 1 / 10 ^ 6 :=
    fun t ht c ↦ hξ t ⟨ht.1, ht.2.trans hH⟩ c
  obtain ⟨hq, -⟩ := base_first_act hH R (h0 a) hξ
  obtain ⟨-, hact'⟩ := base_first_act hH R' (h0 (!a)) hξ'
  have hb := X.bit_binary a ω
  have hb' := X.bit_binary (!a) ω
  have hlate : ∀ s ∈ Ico (13 / 2 : ℝ) (19 / 2), ∀ i, R.path.input s i =
      (if i.val = 0 then X.bit a ω / 20 else 0) + (if X.bit (!a) ω = 1 ∧ i.val = 1 then 1 / 20 else 0) := by
    intro s hs i
    rw [fam_input_query R hH hs i]
    congr 1
    have := sendsOn_of_firstAct hact' hb' i
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (this.mp h1) h2
    · exact absurd (this.mpr h2) h1
    · rfl
  have hearly : ∀ s ∈ Ico (11 / 2 : ℝ) (13 / 2), ∀ i, R.path.input s i =
      if i.val = 0 then X.bit a ω / 20 else 0 := by
    intro s hs i
    rw [fam_input_early R (by linarith [hs.1]) hs.2 i, ite_eq_right (by linarith [hs.1] : ¬ s < 4),
      zero_add]
    simp only [show (11 / 2 : ℝ) ≤ s from hs.1, true_and]
  have h13 : (13 / 2 : ℝ) ∈ Icc (0 : ℝ) H := ⟨by norm_num, by linarith⟩
  rcases hb with ha0 | ha1
  · have hu : ∀ s ∈ Ico (11 / 2 : ℝ) (13 / 2), ∀ i, R.path.input s i = 0 := by
      intro s hs i; rw [hearly s hs i, ha0]; split_ifs <;> norm_num
    obtain ⟨hoff, -⟩ := pair_off R.path hG hξ19 hq hu
    have hx := pair_offq R.path hG hξ19 hoff (fun s hs ↦ by
      have e0 := hlate s hs 0
      have e1 := hlate s hs 1
      have e2 := hlate s hs 2
      rw [ha0] at e0 e1 e2
      norm_num at e0 e1 e2
      refine ⟨e0, ?_, ?_, e2⟩ <;> rw [e1] <;> split_ifs <;> norm_num)
    have h13' := act_le_of_bands R.path hξ h13 hoff 2
    have hr : (Soff.mh 2 : ℝ) + 2 * (1 / 10 ^ 6) < 1 / 100000 := by
      have h1 := (Rat.cast_lt (K := ℝ)).mpr read_off13_q
      push_cast [pw_cast] at h1
      linarith
    refine ⟨by linarith, fun h ↦ absurd h.1 (by rw [ha0]; norm_num), fun _ ↦ hx⟩
  · have hu : ∀ s ∈ Ico (11 / 2 : ℝ) (13 / 2), ∀ i, R.path.input s i = pairQuery 1 0 i := by
      intro s hs i; rw [hearly s hs i, ha1]; unfold pairQuery; fin_cases i <;> norm_num
    obtain ⟨hon, -⟩ := pair_on R.path hG hξ19 hq hu
    have h13' := act_le_of_bands R.path hξ h13 hon 2
    have hr : (Son.mh 2 : ℝ) + 2 * (1 / 10 ^ 6) < 1 / 100000 := by
      have h1 := (Rat.cast_lt (K := ℝ)).mpr read_on_q
      push_cast [pw_cast] at h1
      linarith
    refine ⟨by linarith, fun hboth ↦ ?_, fun hnot ↦ ?_⟩
    · have hu2 : ∀ s ∈ Ico (13 / 2 : ℝ) (19 / 2), ∀ i, R.path.input s i = pairQuery 1 1 i := by
        intro s hs i; rw [hlate s hs i, ha1, hboth.2]; unfold pairQuery; fin_cases i <;> norm_num
      refine ⟨pair_both R.path hG hξ19 hon hu2, base_both_hi R.path hG hH hξ hon hu2, fun hend hH' ↦ ?_⟩
      have hbd := base_both_bands R.path hG hH hξ hon hu2
      exact base_decay R.path hG hξ hH' hbd (fun s hs i ↦ fam_input_ended hend R hs.1 i)
    · rcases hb' with hb0 | hb1
      · exact pair_own R.path hG hξ19 hon (fun s hs i ↦ by
          rw [hlate s hs i, ha1, hb0]; unfold pairQuery; fin_cases i <;> norm_num)
      · exact absurd ⟨ha1, hb1⟩ hnot

end
end MindFormal.A705SharedDescriptions
