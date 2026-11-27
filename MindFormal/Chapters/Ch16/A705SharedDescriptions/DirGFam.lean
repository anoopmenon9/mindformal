import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirGRunLemmas
import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirBaseRisk

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! 19.29.38: the gain family's experiment. Both minds carry the write gain
`1 + 200 Σ_b min(|δ_b|, 1/400)`, value rates `λ·(1,2)` and `λ·(2,1)`, one value horizon `τ`, and
an awareness bar `α`; everything else is the native pair's. On one original-noise event each mind's
first act is decided by its own bit, its links at `11/2` and its answer content at `19/2` lie in its
chain's bands. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A630TwoRaces CountableContinuationRepair
  CountableScopeRepair PairChain
open scoped NNReal ENNReal

/-- The gain family's parameters at learning-rate scale `lam`, value horizon `tau`, bar `α`. -/
def gParams (lam tau α : ℚ) : DirParams := ⟨lam, tau, 1, 200, 1 / 400, 0, α, 7 / 200, 1⟩

/-- The gain family's pair. -/
def gFam (lam tau α : ℚ) (hadm : ∀ a, (dirData (gParams lam tau α) a).Admissible) : PairFamily :=
  ⟨fun a ↦ dirData (gParams lam tau α) a, hadm, fun _ ↦ rfl, false⟩

theorem dirLoading_one (k : Bool) (c : CoordinateIndex (Fin 3) 2 Unit Unit) (j : Fin 36) :
    dirLoading 1 k c j = pairLoading k c j := by
  unfold dirLoading; split <;> simp

theorem dir_row_one (Pm : DirParams) (hlv : Pm.lv = 1) (a : Bool) (h : (dirData Pm a).Admissible) (e : ℝ)
    (z : InstanceArguments 3 2 Unit Unit) (c : CoordinateIndex (Fin 3) 2 Unit Unit) :
    (∑' j, ‖((dirData Pm a).toInstance h e).amplitude z c j‖ₑ ^ 2) ≤ ENNReal.ofReal ((6 * e) ^ 2) := by
  have := pair_row a e z c
  change (∑' j, ‖e * ((dirLoading Pm.lv a c j : ℚ) : ℝ)‖ₑ ^ 2) ≤ _
  rw [hlv]
  simp only [dirLoading_one]
  exact this

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {B : Fin 36 → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B} {hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s}
  {X : PairSetup ℱ} {lam tau α : ℚ} {hadm : ∀ a, (dirData (gParams lam tau α) a).Admissible}
  {C : GChain}

theorem g_guard {H : ℝ≥0} {ω : Ω} {a : Bool}
    (R : SharpRealization (famExperiment hB hnull (gFam lam tau α hadm) X) a ω) {s : ℝ}
    (hs : s ∈ Icc 0 (H : ℝ)) (i : Fin 3) :
    (famExperiment hB hnull (gFam lam tau α hadm) X).observed.nativeGuard H ω a false s i =
      if i.val < 2 then mindActivity (R.path.state s) i - 7 / 200 else -1 := by
  rw [fam_guard (fun _ ↦ rfl) (fun _ ↦ rfl) R hs i]
  split_ifs
  · change mindActivity (R.path.state s) i + ∑ b : Fin 2, (((if b = 1 then (0 : ℚ) else 0 : ℚ)) : ℝ) * _ -
      ((7 / 200 : ℚ) : ℝ) = _
    simp
  · rfl

/-- The values' start: all zero, less zero innovations. -/
theorem g_kind0 {ω : Ω} {a : Bool}
    (R : SharpRealization (famExperiment hB hnull (gFam lam tau α hadm) X) a ω)
    (h0 : (famExperiment hB hnull (gFam lam tau α hadm) X).observed.path a 0 ω = pairStart) :
    KindBands R.path a YB0 YB0 0 := by
  have hst0 : R.path.state 0 = pairStart := by rw [R.state 0]; simpa using h0
  have hv (b : Fin 2) (j : Fin 3) : vdet R.path b j 0 = 0 := by
    simp only [vdet, hst0, Real.toNNReal_zero, R.path.driver_zero]
    simp [pairStart, mindValue]
  intro b
  have hsum : vsum R.path b 0 = 0 := by simp only [vsum, hv]; ring
  split_ifs <;> exact ⟨by rw [hsum]; simp [YB0], by rw [hsum]; simp [YB0],
    fun j ↦ ⟨by rw [hv]; simp [YB0], by rw [hv]; simp [YB0]⟩⟩

theorem g_bands0 {ω : Ω} {a : Bool}
    (R : SharpRealization (famExperiment hB hnull (gFam lam tau α hadm) X) a ω)
    (h0 : (famExperiment hB hnull (gFam lam tau α hadm) X).observed.path a 0 ω = pairStart) :
    BandsAt R.path S0 0 := by
  have hst0 : R.path.state 0 = pairStart := by rw [R.state 0]; simpa using h0
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
  · unfold SharpPath.targetConv
    rw [expConv_zero, hst0]
    exact ⟨le_rfl, le_rfl⟩
  · rw [hst0, Real.toNNReal_zero, R.path.driver_zero]
    simp [pairStart, mindRelation, S0]
  · rw [hst0]
    exact ⟨le_rfl, le_rfl⟩

/-- Each gain-family mind's run through `13/2`: its first recorded act is decided by its own bit. -/
theorem g_first_act (hok : GChainOK C) (hK : GMatch (gParams lam tau α) C.K)
    {H : ℝ≥0} (hH : (19 / 2 : ℝ) ≤ H) {ω : Ω} {a : Bool}
    (R : SharpRealization (famExperiment hB hnull (gFam lam tau α hadm) X) a ω)
    (h0 : (famExperiment hB hnull (gFam lam tau α hadm) X).observed.path a 0 ω = pairStart)
    (hξ : ∀ t ∈ Icc (0 : ℝ) H, ∀ c, |R.path.driver t.toNNReal c| ≤ 1 / 10 ^ 6)
    (hpv : C.K.pv = 1 / 10 ^ 6) :
    BandsAt R.path C.Sq (11 / 2) ∧
    FirstAct (X.bit a ω) (((famExperiment hB hnull (gFam lam tau α hadm) X).observed.records H ω a false).val.val 0) := by
  have hG : R.path.data = (dirData (gParams lam tau α) a).drift (hadm a) := R.data
  have hξv : ∀ t ∈ Icc (0 : ℝ) H, ∀ j b, |R.path.driver t.toNNReal (.inr (.inr (.inl (j, b, ()))))| ≤ C.K.pv := by
    intro t ht j b
    have := hξ t ht (.inr (.inr (.inl (j, b, ()))))
    rw [hpv]; push_cast; exact this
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
  obtain ⟨hq, hlow⟩ := g_common hok hK R.path hG (fun t ht i ↦ hξ t ht _) (fun t ht i j ↦ hξ t ht _)
    (by linarith) hξv (g_bands0 R h0) (g_kind0 R h0) hT hBl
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
    obtain ⟨-, hbefore, hcross, hrest⟩ := g_on hok hK R.path hG hH (fun t ht i ↦ hξ t ht _)
      (fun t ht i j ↦ hξ t ht _) hq hu
    apply ObservedContinuation.RaceMargin.native_mark
    refine ⟨by rw [fam_release0]; norm_num, by linarith, ?_, ?_, ?_⟩
    · intro t ht0 ht j
      rw [fam_release0] at ht0
      have htH : t ∈ Icc 0 (H : ℝ) := ⟨ht0, by linarith⟩
      rw [g_guard R htH j]
      split_ifs with hj
      · rcases le_total t (11 / 2) with h1 | h1
        · linarith [hlow t ⟨ht0, h1⟩ j]
        · linarith [hbefore t ⟨h1, ht.le⟩ j]
      · norm_num
    · have htH : (6 : ℝ) ∈ Icc 0 (H : ℝ) := ⟨by norm_num, by linarith⟩
      rw [g_guard R htH 0]
      simp only [Fin.val_zero, Nat.ofNat_pos, ite_true]
      linarith
    · intro t ht j hj hgj
      have htH : t ∈ Icc 0 (H : ℝ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [g_guard R htH j] at hgj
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
    obtain ⟨-, hoff⟩ := g_off hok hK R.path hG hH (fun t ht i ↦ hξ t ht _) (fun t ht i j ↦ hξ t ht _) hq hu
    rw [(famExperiment hB hnull (gFam lam tau α hadm) X).observed.native_record_slot H ω a false 0]
    cases he : ((famExperiment hB hnull (gFam lam tau α hadm) X).observed.nativeSearch H ω a false 0).event with
    | none => left; rfl
    | some p =>
      right
      have hat := ((famExperiment hB hnull (gFam lam tau α hadm) X).observed.nativeSearch H ω a false 0).attained p.1 p.2 he
      have hp0 : 0 ≤ p.1 := by
        have := hat.1; rw [fam_release0] at this; exact this
      by_contra hle
      push Not at hle
      have htH : p.1 ∈ Icc 0 (H : ℝ) := ⟨hp0, by linarith⟩
      have hg := hat.2.2
      rw [g_guard R htH p.2] at hg
      split_ifs at hg with hj
      · rcases le_total p.1 (11 / 2) with h1 | h1
        · linarith [hlow p.1 ⟨hp0, h1⟩ p.2]
        · linarith [hoff p.1 ⟨h1, hle⟩ p.2]
      · norm_num at hg

/-- A gain-family mind's links at `11/2` and answer content at `19/2`, by received pattern. -/
theorem g_answer (hok : GChainOK C) (hK : GMatch (gParams lam tau α) C.K) (hpv : C.K.pv = 1 / 10 ^ 6)
    {H : ℝ≥0} (hH : (19 / 2 : ℝ) ≤ H) {ω : Ω} {a : Bool}
    (R : SharpRealization (famExperiment hB hnull (gFam lam tau α hadm) X) a ω)
    (R' : SharpRealization (famExperiment hB hnull (gFam lam tau α hadm) X) (!a) ω)
    (h0 : ∀ a, (famExperiment hB hnull (gFam lam tau α hadm) X).observed.path a 0 ω = pairStart)
    (hξ : ∀ t ∈ Icc (0 : ℝ) H, ∀ c, |R.path.driver t.toNNReal c| ≤ 1 / 10 ^ 6)
    (hξ' : ∀ t ∈ Icc (0 : ℝ) H, ∀ c, |R'.path.driver t.toNNReal c| ≤ 1 / 10 ^ 6) :
    (∀ i j, ((C.Sq.wl i j : ℚ) : ℝ) - 1 / 10 ^ 6 ≤ mindRelation (R.path.state (11 / 2)) i j ∧
      mindRelation (R.path.state (11 / 2)) i j ≤ (C.Sq.wh i j : ℝ) + 1 / 10 ^ 6) ∧
    (X.bit a ω = 1 → X.bit (!a) ω = 1 → BandsAt R.path C.S3b (19 / 2)) ∧
    (X.bit a ω = 1 → X.bit (!a) ω = 0 → BandsAt R.path C.S3o (19 / 2)) ∧
    (X.bit a ω = 0 → BandsAt R.path C.S3f (19 / 2)) := by
  have hG : R.path.data = (dirData (gParams lam tau α) a).drift (hadm a) := R.data
  obtain ⟨hq, -⟩ := g_first_act hok hK hH R (h0 a) hξ hpv
  obtain ⟨-, hact'⟩ := g_first_act hok hK hH R' (h0 (!a)) hξ' hpv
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
  have hx : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, |R.path.driver t.toNNReal (.inr (.inl i))| ≤ 1 / 10 ^ 6 :=
    fun t ht i ↦ hξ t ht _
  have hW : ∀ t ∈ Icc (0 : ℝ) H, ∀ i j, |R.path.driver t.toNNReal (.inl (i, j))| ≤ 1 / 10 ^ 6 :=
    fun t ht i j ↦ hξ t ht _
  obtain ⟨hrb, hro, hrf⟩ := g_reads hok hK R.path hG hH hx hW
  refine ⟨fun i j ↦ ?_, fun ha1 hb1 ↦ ?_, fun ha1 hb0 ↦ ?_, fun ha0 ↦ ?_⟩
  · have hw := hq.2.1 i j
    have hd := abs_le.mp (hξ (11 / 2) ⟨by norm_num, by linarith⟩ (.inl (i, j)))
    constructor <;> linarith [hw.1, hw.2, hd.1, hd.2]
  · have hu : ∀ s ∈ Ico (11 / 2 : ℝ) (13 / 2), ∀ i, R.path.input s i = pairQuery 1 0 i := by
      intro s hs i; rw [hearly s hs i, ha1]; unfold pairQuery; fin_cases i <;> norm_num
    obtain ⟨hon, -⟩ := g_on hok hK R.path hG hH hx hW hq hu
    exact hrb hon (fun s hs i ↦ by rw [hlate s hs i, ha1, hb1]; unfold pairQuery; fin_cases i <;> norm_num)
  · have hu : ∀ s ∈ Ico (11 / 2 : ℝ) (13 / 2), ∀ i, R.path.input s i = pairQuery 1 0 i := by
      intro s hs i; rw [hearly s hs i, ha1]; unfold pairQuery; fin_cases i <;> norm_num
    obtain ⟨hon, -⟩ := g_on hok hK R.path hG hH hx hW hq hu
    exact hro hon (fun s hs i ↦ by rw [hlate s hs i, ha1, hb0]; unfold pairQuery; fin_cases i <;> norm_num)
  · have hu : ∀ s ∈ Ico (11 / 2 : ℝ) (13 / 2), ∀ i, R.path.input s i = 0 := by
      intro s hs i; rw [hearly s hs i, ha0]; split_ifs <;> norm_num
    obtain ⟨hoff, -⟩ := g_off hok hK R.path hG hH hx hW hq hu
    exact hrf hoff (fun s hs ↦ by
      have e0 := hlate s hs 0
      have e1 := hlate s hs 1
      have e2 := hlate s hs 2
      rw [ha0] at e0 e1 e2
      norm_num at e0 e1 e2
      refine ⟨e0, ?_, ?_, e2⟩ <;> rw [e1] <;> split_ifs <;> norm_num)

end
end MindFormal.A705SharedDescriptions
