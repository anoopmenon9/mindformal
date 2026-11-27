import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirNRun

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! 19.29.38: a noise-variant mind on a history whose innovations stay within their allowances:
its first slot, the received pattern and its answer content at `19/2`. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A630TwoRaces CountableContinuationRepair
  CountableScopeRepair PairChain
open scoped NNReal ENNReal

/-- The noise variant's allowances: `pv` on value coordinates, `10⁻⁶` elsewhere. -/
def nAllow (pv : ℝ) : CoordinateIndex (Fin 3) 2 Unit Unit → ℝ
  | .inr (.inr (.inl _)) => pv
  | _ => 1 / 10 ^ 6

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {B : Fin 36 → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B} {hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s}
  {X : PairSetup ℱ}

theorem n_guard {H : ℝ≥0} {ω : Ω} {a : Bool}
    (R : SharpRealization (famExperiment hB hnull nFam X) a ω) {s : ℝ}
    (hs : s ∈ Icc 0 (H : ℝ)) (i : Fin 3) :
    (famExperiment hB hnull nFam X).observed.nativeGuard H ω a false s i =
      if i.val < 2 then mindActivity (R.path.state s) i + mindValue (R.path.state s) i 1 () - 91 / 2000
        else -1 := by
  rw [fam_guard (fun _ ↦ rfl) (fun _ ↦ rfl) R hs i]
  split_ifs
  · change mindActivity (R.path.state s) i + ∑ b : Fin 2, (((if b = 1 then (1 : ℚ) else 0 : ℚ)) : ℝ) *
      mindValue (R.path.state s) i b () - ((91 / 2000 : ℚ) : ℝ) = _
    simp [Fin.sum_univ_two]
  · rfl

/-- A noise-variant mind through `25/4`. -/
theorem n_mind {H : ℝ≥0} (hH : (19 / 2 : ℝ) ≤ H) {ω : Ω} {a : Bool}
    (R : SharpRealization (famExperiment hB hnull nFam X) a ω)
    (h0 : (famExperiment hB hnull nFam X).observed.path a 0 ω = pairStart)
    {pv D V : ℝ} (hpv : pv ≤ 7 / 500)
    (hξ : ∀ t ∈ Icc (0 : ℝ) H, ∀ c, |R.path.driver t.toNNReal c| ≤ nAllow pv c)
    (hD0 : 0 ≤ D) (hV : D + pv < V)
    (hD : 25 / 4 * (1 / 20 * (1 / 50) * (1 / 20 / 10 + 3 * ((8 * (1 / 20) + 1 / 20 / 1) * V))) ≤ D) :
    BandsAt R.path GN.C.Sq (11 / 2) ∧
    ((∀ t ∈ Icc (0 : ℝ) (25 / 4), ∀ j b, |vdet R.path b j t| ≤ D) ∧
      ∀ t ∈ Icc (0 : ℝ) (25 / 4), ∀ j b, |mindValue (R.path.state t) j b ()| ≤ D + pv) ∧
    (∀ t ∈ Icc (0 : ℝ) (11 / 2), ∀ i, mindActivity (R.path.state t) i ≤ 3 / 125) ∧
    (X.bit a ω = 0 → BandsAt R.path GN.C.Soff (13 / 2) ∧
      ∀ t ∈ Icc (11 / 2 : ℝ) (13 / 2), ∀ i, mindActivity (R.path.state t) i < GN.C.Poff.Xh i) ∧
    (X.bit a ω = 1 → BandsAt R.path GN.C.Son (13 / 2) ∧
      (∀ t ∈ Icc (11 / 2 : ℝ) (13 / 2), ∀ i, mindActivity (R.path.state t) i < GN.C.Pon.Xh i) ∧
      (∀ t ∈ Icc (11 / 2 : ℝ) (25 / 4), mindActivity (R.path.state t) 0 ≤
        (PairPhase.Th GN.C.Pon 0 : ℝ) - ((PairPhase.Th GN.C.Pon 0 : ℝ) - GN.C.Sq.mh 0) * (497870 / 10 ^ 7) +
          2 * (1 / 10 ^ 6)) ∧
      (PairPhase.Tl GN.C.Pon 0 : ℝ) - (497871 / 10 ^ 7) * ((PairPhase.Tl GN.C.Pon 0 : ℝ) - GN.C.Sq.ml 0) -
        2 * (1 / 10 ^ 6) ≤ mindActivity (R.path.state (25 / 4)) 0) := by
  have hG : R.path.data = (dirData nParams a).drift (nData_admissible a) := R.data
  have hst0 : R.path.state 0 = pairStart := by rw [R.state 0]; simpa using h0
  have hξx : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, |R.path.driver t.toNNReal (.inr (.inl i))| ≤ 1 / 10 ^ 6 :=
    fun t ht i ↦ hξ t ht _
  have hξW : ∀ t ∈ Icc (0 : ℝ) H, ∀ i j, |R.path.driver t.toNNReal (.inl (i, j))| ≤ 1 / 10 ^ 6 :=
    fun t ht i j ↦ hξ t ht _
  have hpvK : ((GN.C.K.pv : ℚ) : ℝ) = 7 / 500 := by
    rw [show GN.C.K.pv = 7 / 500 from rfl]; norm_num
  have hξv : ∀ t ∈ Icc (0 : ℝ) H, ∀ j b, |R.path.driver t.toNNReal (.inr (.inr (.inl (j, b, ()))))| ≤ GN.C.K.pv := by
    intro t ht j b; rw [hpvK]; exact (hξ t ht _).trans hpv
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
  have hb0 : BandsAt R.path S0 0 := by
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
    · unfold SharpPath.targetConv
      rw [expConv_zero, hst0]
      exact ⟨le_rfl, le_rfl⟩
    · rw [hst0, Real.toNNReal_zero, R.path.driver_zero]
      simp [pairStart, mindRelation, S0]
    · rw [hst0]
      exact ⟨le_rfl, le_rfl⟩
  have hv0 (b : Fin 2) (j : Fin 3) : vdet R.path b j 0 = 0 := by
    simp only [vdet, hst0, Real.toNNReal_zero, R.path.driver_zero]
    simp [pairStart, mindValue]
  have hY0 : KindBands R.path a YB0 YB0 0 := by
    intro b
    have hsum : vsum R.path b 0 = 0 := by simp only [vsum, hv0]; ring
    split_ifs <;> exact ⟨by rw [hsum]; simp [YB0], by rw [hsum]; simp [YB0],
      fun j ↦ ⟨by rw [hv0]; simp [YB0], by rw [hv0]; simp [YB0]⟩⟩
  obtain ⟨hq, hlow⟩ := n_common R.path hG hH hξx hξW hξv hb0 hY0 hT hBl
  obtain ⟨-, -, hX20, -⟩ := nMargins
  have hon : X.bit a ω = 1 → _ := fun hb ↦ by
    have hu : ∀ s ∈ Ico (11 / 2 : ℝ) (13 / 2), ∀ i, R.path.input s i = pairQuery 1 0 i := by
      intro s hs i
      rw [fam_input_early R (by linarith [hs.1]) hs.2 i, ite_eq_right (by linarith [hs.1]), hb]
      unfold pairQuery
      by_cases hi : i.val = 0
      · simp [hi, hs.1]
      · have : ¬ (11 / 2 ≤ s ∧ i.val = 0) := fun h ↦ hi h.2
        rw [ite_eq_right this, ite_eq_right hi]; split_ifs <;> norm_num
    exact n_on R.path hG hH hξx hξW hq hu
  have hoff : X.bit a ω = 0 → _ := fun hb ↦ by
    have hu : ∀ s ∈ Ico (11 / 2 : ℝ) (13 / 2), ∀ i, R.path.input s i = 0 := by
      intro s hs i
      rw [fam_input_early R (by linarith [hs.1]) hs.2 i, ite_eq_right (by linarith [hs.1]), hb]
      split_ifs <;> norm_num
    exact n_off R.path hG hH hξx hξW hq hu
  have hX : ∀ s ∈ Icc (0 : ℝ) (25 / 4), ∀ j, mindActivity (R.path.state s) j ≤ 1 / 20 := by
    intro s hs j
    rcases le_total s (11 / 2) with h1 | h1
    · linarith [hlow s ⟨hs.1, h1⟩ j]
    · have hs' : s ∈ Icc (11 / 2 : ℝ) (13 / 2) := ⟨h1, by linarith [hs.2]⟩
      rcases X.bit_binary a ω with hb | hb
      · have h := ((hoff hb).2 s hs' j).le
        have h' := ratR_le (hX20 j).2; push_cast at h'; linarith
      · have h := ((hon hb).2.1 s hs' j).le
        have h' := ratR_le (hX20 j).1; push_cast at h'; linarith
  have hu : ∀ s ∈ Icc (0 : ℝ) (25 / 4), ∀ i, R.path.input s i ≤ 1 / 20 := by
    intro s hs i
    rw [fam_input_early R hs.1 (by linarith [hs.2]) i]
    rcases X.bit_binary a ω with hb | hb <;> rw [hb] <;> split_ifs with h1 h2 h2 <;>
      first | (exfalso; linarith [h2.1]) | norm_num
  have hv := n_vbound R.path hG hX (fun j ↦ by rw [hst0]; simp [pairStart, mindTrace, xStart]; norm_num) hu
    (fun s hs j b ↦ hξ s ⟨hs.1, by linarith [hs.2]⟩ _) (fun j b ↦ hv0 b j) hD0 hV hD
  exact ⟨hq, hv, hlow, hoff, fun hb ↦ ⟨(hon hb).1, (hon hb).2.1, (hon hb).2.2⟩⟩

/-- A first slot whose guards stay negative on content `1` through `25/4` sends, if at all, only on
the partner's content `1`. -/
theorem n_sends_only {H : ℝ≥0} (hH : (19 / 2 : ℝ) ≤ H) {ω : Ω} {a : Bool}
    (R : SharpRealization (famExperiment hB hnull nFam X) a ω)
    (hneg : ∀ t ∈ Icc (0 : ℝ) (25 / 4),
      mindActivity (R.path.state t) 1 + mindValue (R.path.state t) 1 1 () < 91 / 2000) :
    ∀ i, SendsOn (((famExperiment hB hnull nFam X).observed.records H ω a false).val.val 0) i → i.val = 1 := by
  rw [(famExperiment hB hnull nFam X).observed.native_record_slot H ω a false 0]
  cases he : ((famExperiment hB hnull nFam X).observed.nativeSearch H ω a false 0).event with
  | none => intro i hs; exact absurd hs.2 (by simp [emptyActionSlot])
  | some p =>
    intro i hs
    obtain ⟨h1, h2⟩ := hs
    have hat := ((famExperiment hB hnull nFam X).observed.nativeSearch H ω a false 0).attained p.1 p.2 he
    have hp0 : 0 ≤ p.1 := by
      have := hat.1; rw [fam_release0] at this; exact this
    have h1' : p.1 ≤ 25 / 4 := h1
    have htH : p.1 ∈ Icc 0 (H : ℝ) := ⟨hp0, by linarith⟩
    have hg := hat.2.2
    rw [n_guard R htH p.2] at hg
    have hp2 : p.2 = pairSwap i := by simpa using h2
    have hz : p.2 = 0 := by
      by_contra hne
      split_ifs at hg with hj
      · have hp1 : p.2 = 1 := by
          have := p.2.isLt
          ext; have : p.2.val ≠ 0 := fun h ↦ hne (Fin.ext h)
          simp only [Fin.val_one]; omega
        rw [hp1] at hg
        linarith [hneg p.1 ⟨hp0, h1'⟩]
      · norm_num at hg
    rw [hz] at hp2
    exact (pairSwap_eq_zero i).mp hp2.symm

/-- A first slot whose guards all stay negative through `25/4` sends nothing. -/
theorem n_silent {H : ℝ≥0} (hH : (19 / 2 : ℝ) ≤ H) {ω : Ω} {a : Bool}
    (R : SharpRealization (famExperiment hB hnull nFam X) a ω)
    (hneg : ∀ t ∈ Icc (0 : ℝ) (25 / 4), ∀ j : Fin 3, j.val < 2 →
      mindActivity (R.path.state t) j + mindValue (R.path.state t) j 1 () < 91 / 2000) :
    ∀ i, ¬ SendsOn (((famExperiment hB hnull nFam X).observed.records H ω a false).val.val 0) i := by
  rw [(famExperiment hB hnull nFam X).observed.native_record_slot H ω a false 0]
  cases he : ((famExperiment hB hnull nFam X).observed.nativeSearch H ω a false 0).event with
  | none => intro i hs; exact absurd hs.2 (by simp [emptyActionSlot])
  | some p =>
    intro i hs
    obtain ⟨h1, -⟩ := hs
    have hat := ((famExperiment hB hnull nFam X).observed.nativeSearch H ω a false 0).attained p.1 p.2 he
    have hp0 : 0 ≤ p.1 := by
      have := hat.1; rw [fam_release0] at this; exact this
    have h1' : p.1 ≤ 25 / 4 := h1
    have htH : p.1 ∈ Icc 0 (H : ℝ) := ⟨hp0, by linarith⟩
    have hg := hat.2.2
    rw [n_guard R htH p.2] at hg
    split_ifs at hg with hj
    · linarith [hneg p.1 ⟨hp0, h1'⟩ p.2 hj]
    · norm_num at hg

/-- A mind with no act before `11/2`, no act on content `1` through `25/4`, and its content-`0`
guard reached at `25/4` sends on the partner's content `1` by `25/4`. -/
theorem n_fires {H : ℝ≥0} (hH : (19 / 2 : ℝ) ≤ H) {ω : Ω} {a : Bool}
    (R : SharpRealization (famExperiment hB hnull nFam X) a ω)
    (hbefore : ∀ t ∈ Icc (0 : ℝ) (11 / 2), ∀ j : Fin 3, j.val < 2 →
      mindActivity (R.path.state t) j + mindValue (R.path.state t) j 1 () < 91 / 2000)
    (hneg : ∀ t ∈ Icc (0 : ℝ) (25 / 4),
      mindActivity (R.path.state t) 1 + mindValue (R.path.state t) 1 1 () < 91 / 2000)
    (hend : 91 / 2000 ≤ mindActivity (R.path.state (25 / 4)) 0 + mindValue (R.path.state (25 / 4)) 0 1 ()) :
    SendsOn (((famExperiment hB hnull nFam X).observed.records H ω a false).val.val 0) 1 := by
  have hm : ∃ t ∈ Icc (11 / 2 : ℝ) (25 / 4),
      ((famExperiment hB hnull nFam X).observed.records H ω a false).val.val 0 = (t, Sum.inl 0) := by
    apply ObservedContinuation.RaceMargin.native_mark
    refine ⟨by rw [fam_release0]; norm_num, by linarith, ?_, ?_, ?_⟩
    · intro t ht0 ht j
      rw [fam_release0] at ht0
      have htH : t ∈ Icc 0 (H : ℝ) := ⟨ht0, by linarith⟩
      rw [n_guard R htH j]
      split_ifs with hj
      · linarith [hbefore t ⟨ht0, ht.le⟩ j hj]
      · norm_num
    · have htH : (25 / 4 : ℝ) ∈ Icc 0 (H : ℝ) := ⟨by norm_num, by linarith⟩
      rw [n_guard R htH 0]
      simp only [Fin.val_zero, Nat.ofNat_pos, ite_true]
      linarith
    · intro t ht j hj hgj
      have htH : t ∈ Icc 0 (H : ℝ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [n_guard R htH j] at hgj
      have hj' : j = 1 ∨ j = 2 := by
        fin_cases j
        · exact absurd rfl hj
        · left; rfl
        · right; rfl
      obtain rfl | rfl := hj'
      · simp only [Fin.val_one, Nat.one_lt_ofNat, ite_true] at hgj
        linarith [hneg t ⟨by linarith [ht.1], ht.2⟩]
      · simp at hgj; linarith
  obtain ⟨t, ht, he⟩ := hm
  rw [he]
  exact ⟨ht.2, rfl⟩

/-- A noise-variant mind on a history within allowances `pv`: what it sends by `25/4`, and its
answer content at `19/2` by its own bit and what its partner sent. -/
theorem n_answer {H : ℝ≥0} (hH : (19 / 2 : ℝ) ≤ H) {ω : Ω} {a : Bool}
    (R : SharpRealization (famExperiment hB hnull nFam X) a ω)
    (h0 : (famExperiment hB hnull nFam X).observed.path a 0 ω = pairStart)
    {pv D V : ℝ} (hpv : pv ≤ 7 / 500)
    (hξ : ∀ t ∈ Icc (0 : ℝ) H, ∀ c, |R.path.driver t.toNNReal c| ≤ nAllow pv c)
    (hD0 : 0 ≤ D) (hV : D + pv < V)
    (hD : 25 / 4 * (1 / 20 * (1 / 50) * (1 / 20 / 10 + 3 * ((8 * (1 / 20) + 1 / 20 / 1) * V))) ≤ D)
    (hDp : D + pv ≤ 1 / 70) :
    (∀ i, SendsOn (((famExperiment hB hnull nFam X).observed.records H ω a false).val.val 0) i → i.val = 1) ∧
    (X.bit a ω = 0 → ∀ i, ¬ SendsOn (((famExperiment hB hnull nFam X).observed.records H ω a false).val.val 0) i) ∧
    (D + pv ≤ 41 / 10 ^ 6 → X.bit a ω = 1 →
      ∀ i, ¬ SendsOn (((famExperiment hB hnull nFam X).observed.records H ω a false).val.val 0) i) ∧
    (D ≤ 16 / 10 ^ 5 → X.bit a ω = 1 →
      6 / 10000 ≤ R.path.driver (25 / 4 : ℝ).toNNReal (.inr (.inr (.inl (0, 1, ())))) →
      SendsOn (((famExperiment hB hnull nFam X).observed.records H ω a false).val.val 0) 1) ∧
    ((∀ i, SendsOn (((famExperiment hB hnull nFam X).observed.records H ω (!a) false).val.val 0) i →
      i.val = 1) →
    (X.bit a ω = 0 → mindActivity (R.path.state (19 / 2)) 2 < 1 / 100000) ∧
    (X.bit a ω = 1 → (∀ i, ¬ SendsOn (((famExperiment hB hnull nFam X).observed.records H ω (!a) false).val.val 0) i) →
      mindActivity (R.path.state (19 / 2)) 2 < 1 / 100000) ∧
    (X.bit a ω = 1 → SendsOn (((famExperiment hB hnull nFam X).observed.records H ω (!a) false).val.val 0) 1 →
      1 / 100000 ≤ mindActivity (R.path.state (19 / 2)) 2)) := by
  have hG : R.path.data = (dirData nParams a).drift (nData_admissible a) := R.data
  have hξx : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, |R.path.driver t.toNNReal (.inr (.inl i))| ≤ 1 / 10 ^ 6 :=
    fun t ht i ↦ hξ t ht _
  have hξW : ∀ t ∈ Icc (0 : ℝ) H, ∀ i j, |R.path.driver t.toNNReal (.inl (i, j))| ≤ 1 / 10 ^ 6 :=
    fun t ht i j ↦ hξ t ht _
  obtain ⟨hq, ⟨hvd, hv⟩, hlow, hoff, hon⟩ := n_mind hH R h0 hpv hξ hD0 hV hD
  obtain ⟨-, -, -, h3, hP1, -, hPo, htiny, -, -, hmod, hr3b, hr3o, hr3f, -⟩ := nMargins
  have h3' := ratR_lt h3
  have hP1' := ratR_lt hP1
  have htiny' := ratR_lt htiny
  have hmod' := ratR_le hmod
  have hr3b' := ratR_le hr3b
  have hr3o' := ratR_lt hr3o
  have hr3f' := ratR_lt hr3f
  push_cast [pw_cast] at h3' hP1' htiny' hmod' hr3b' hr3o' hr3f'
  have hvle (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (25 / 4)) (j : Fin 3) : mindValue (R.path.state t) j 1 () ≤ 1 / 70 :=
    (le_abs_self _).trans ((hv t ht j 1).trans hDp)
  have hearly (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (11 / 2)) (j : Fin 3) (_ : j.val < 2) :
      mindActivity (R.path.state t) j + mindValue (R.path.state t) j 1 () < 91 / 2000 := by
    linarith [hlow t ht j, hvle t ⟨ht.1, by linarith [ht.2]⟩ j]
  have hneg1 : ∀ t ∈ Icc (0 : ℝ) (25 / 4),
      mindActivity (R.path.state t) 1 + mindValue (R.path.state t) 1 1 () < 91 / 2000 := by
    intro t ht
    rcases le_total t (11 / 2) with h1 | h1
    · exact hearly t ⟨ht.1, h1⟩ 1 (by norm_num)
    · have ht' : t ∈ Icc (11 / 2 : ℝ) (13 / 2) := ⟨h1, by linarith [ht.2]⟩
      rcases X.bit_binary a ω with hb | hb
      · have h := (hoff hb).2 t ht' 1
        have h' := ratR_lt (hPo 1); push_cast at h'
        linarith [hvle t ht 1]
      · have h := (hon hb).2.1 t ht' 1
        linarith [hvle t ht 1]
  have hreads := g_reads GN.ok nMatch R.path hG hH hξx hξW
  have hnear := abs_le.mp (R.path.activity_near_targetConv 2 (t1 := H) (ϖ := 1 / 10 ^ 6)
    (fun s hs ↦ hξx s hs 2) (19 / 2) ⟨by norm_num, hH⟩)
  have hlate (s : ℝ) (hs : s ∈ Ico (13 / 2 : ℝ) (19 / 2)) (i : Fin 3) := fam_input_query R hH hs i
  have hP0 (hP : ∀ i, SendsOn (((famExperiment hB hnull nFam X).observed.records H ω (!a) false).val.val 0) i →
      i.val = 1) : ¬ SendsOn (((famExperiment hB hnull nFam X).observed.records H ω (!a) false).val.val 0) 0 :=
    fun h ↦ absurd (hP 0 h) (by norm_num)
  have hP2 (hP : ∀ i, SendsOn (((famExperiment hB hnull nFam X).observed.records H ω (!a) false).val.val 0) i →
      i.val = 1) : ¬ SendsOn (((famExperiment hB hnull nFam X).observed.records H ω (!a) false).val.val 0) 2 :=
    fun h ↦ absurd (hP 2 h) (by norm_num)
  refine ⟨n_sends_only hH R hneg1, fun hb ↦ ?_, fun hsm hb ↦ ?_, fun hDm hb hdr ↦ ?_,
    fun hP ↦ ⟨fun hb ↦ ?_, fun hb hnone ↦ ?_, fun hb hs1 ↦ ?_⟩⟩
  rotate_left 3
  · have hu : ∀ s ∈ Ico (13 / 2 : ℝ) (19 / 2), R.path.input s 0 = 0 ∧ 0 ≤ R.path.input s 1 ∧
        R.path.input s 1 ≤ 1 / 20 ∧ R.path.input s 2 = 0 := by
      intro s hs
      have e0 := hlate s hs 0
      have e1 := hlate s hs 1
      have e2 := hlate s hs 2
      rw [hb, ite_eq_right (hP0 hP)] at e0
      rw [ite_eq_right (hP2 hP)] at e2
      norm_num at e0 e1 e2
      refine ⟨e0, ?_, ?_, e2⟩ <;> rw [e1] <;> split_ifs <;> norm_num
    have hb3 := hreads.2.2 (hoff hb).1 hu
    linarith [(hb3.1 2).2]
  · have hu : ∀ s ∈ Ico (13 / 2 : ℝ) (19 / 2), ∀ i, R.path.input s i = pairQuery 1 0 i := by
      intro s hs i
      rw [hlate s hs i, hb, ite_eq_right (hnone i)]
      unfold pairQuery; fin_cases i <;> norm_num
    have hb3 := hreads.2.1 (hon hb).1 hu
    linarith [(hb3.1 2).2]
  · have hu : ∀ s ∈ Ico (13 / 2 : ℝ) (19 / 2), ∀ i, R.path.input s i = pairQuery 1 1 i := by
      intro s hs i
      rw [hlate s hs i, hb]
      unfold pairQuery
      fin_cases i
      · simp [hP0 hP]
      · simp [hs1]
      · simp [hP2 hP]
    have hb3 := hreads.1 (hon hb).1 hu
    linarith [(hb3.1 2).1]
  · apply n_silent hH R
    intro t ht j hj
    rcases le_total t (11 / 2) with h1 | h1
    · exact hearly t ⟨ht.1, h1⟩ j hj
    · have h := (hoff hb).2 t ⟨h1, by linarith [ht.2]⟩ j
      have h' := ratR_lt (hPo j); push_cast at h'
      linarith [hvle t ht j]
  · apply n_silent hH R
    intro t ht j hj
    rcases le_total t (11 / 2) with h1 | h1
    · exact hearly t ⟨ht.1, h1⟩ j hj
    · have hj01 : j = 0 ∨ j = 1 := by
        fin_cases j
        · left; rfl
        · right; rfl
        · exact absurd hj (by norm_num)
      obtain rfl | rfl := hj01
      · have h := (hon hb).2.2.1 t ⟨h1, ht.2⟩
        have hvv := (le_abs_self _).trans (hv t ht 0 1)
        linarith
      · exact hneg1 t ht
  · apply n_fires hH R (fun t ht j hj ↦ hearly t ht j hj) hneg1
    have h := (hon hb).2.2.2
    have hvd' := (abs_le.mp (hvd (25 / 4) ⟨by norm_num, le_rfl⟩ 0 1)).1
    have : mindValue (R.path.state (25 / 4)) 0 1 () = vdet R.path 1 0 (25 / 4) +
        R.path.driver (25 / 4 : ℝ).toNNReal (.inr (.inr (.inl (0, 1, ())))) := by
      simp only [vdet, mindValue]; ring
    rw [this]
    linarith
end
end MindFormal.A705SharedDescriptions
