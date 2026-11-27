import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirGRun

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.29.38: the run of a gain-family mind along a checked chain: training and blank, the query's
first act margins, and the bands at the read for each received pattern. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set MeasureTheory CountableContinuationRepair PairChain
open scoped NNReal

variable {Pm : DirParams} {k : Bool} {hk : (dirData Pm k).Admissible} {C : GChain}
  (hok : GChainOK C) (hK : GMatch Pm C.K) (G : SharpPath 3 2 Unit Unit)
  (hG : G.data = (dirData Pm k).drift hk) {H : ℝ} (hH : 19 / 2 ≤ H)
  (hξx : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, |G.driver t.toNNReal (.inr (.inl i))| ≤ 1 / 10 ^ 6)
  (hξW : ∀ t ∈ Icc (0 : ℝ) H, ∀ i j, |G.driver t.toNNReal (.inl (i, j))| ≤ 1 / 10 ^ 6)
include hok hK hG hH hξx hξW

omit hok hH in
/-- A crude-gain phase of the chain is sound. -/
theorem crude_sound {S S' : PairBands} {P : PairPhase} {a b : ℚ} {ul uh : Fin 3 → ℚ} {el eh : ℚ}
    (hc : CrudeOK C.K S P a b ul uh el eh S') (hb : (b : ℝ) ≤ H)
    (he : (el : ℝ) ≤ Real.exp (-4 * ((b : ℝ) - a)) ∧ Real.exp (-4 * ((b : ℝ) - a)) ≤ eh)
    (hu : ∀ s ∈ Ico (a : ℝ) b, ∀ i, (ul i : ℝ) ≤ G.input s i ∧ G.input s i ≤ uh i)
    (hS : BandsAt G S a) :
    BandsAt G S' b ∧ (∀ t ∈ Icc (a : ℝ) b, ∀ i, (P.Xl i : ℝ) < mindActivity (G.state t) i ∧
      mindActivity (G.state t) i < P.Xh i) ∧
    (∀ t ∈ Icc (a : ℝ) b, ∀ i,
      Real.exp (-4 * (t - a)) * S.ml i + (1 - Real.exp (-4 * (t - a))) * PairPhase.Tl P i ≤ G.targetConv i t ∧
      G.targetConv i t ≤ Real.exp (-4 * (t - a)) * S.mh i + (1 - Real.exp (-4 * (t - a))) * PairPhase.Th P i) := by
  obtain ⟨hPa, hPb, hul, hel, heh, hgc, hsub⟩ := hc
  subst hPa hPb hel heh
  have hd := pairLike_dir Pm k hk
  have hW0 : 0 ≤ Pm.gW := by rw [hK.gW]; exact hK.gW0
  have hC0 : 0 ≤ Pm.gC := by rw [hK.gC]; exact hK.gC0
  have hu' : ∀ s ∈ Ico (P.a : ℝ) P.b, ∀ i, (P.ul i : ℝ) ≤ G.input s i ∧ G.input s i ≤ P.uh i := by
    intro s hs i; rw [(hul i).1, (hul i).2]; exact hu s hs i
  have hcrude : ∀ s ∈ Ico (P.a : ℝ) P.b, ((C.K.gF : ℚ) : ℝ) ≤ ((dirData Pm k).drift hk).gain
      (fun a b ↦ |assembledResidual ((dirData Pm k).drift hk) (G.input s) (G.state s) a b|) ∧
      ((dirData Pm k).drift hk).gain (fun a b ↦ |assembledResidual ((dirData Pm k).drift hk) (G.input s) (G.state s) a b|) ≤
        ((C.K.gF + 2 * C.K.gW * C.K.gC : ℚ) : ℝ) := by
    intro s _
    have := dir_gain_range Pm k hk hW0 hC0
      (fun a b ↦ |assembledResidual ((dirData Pm k).drift hk) (G.input s) (G.state s) a b|) (fun a b ↦ abs_nonneg _)
    rw [hK.gF, hK.gW, hK.gC] at this
    push_cast; exact this
  obtain ⟨h1, h2, -, -, h5⟩ := like_phase_sound hd G hG S P _ _ hgc hb hξx hξW he hu' hcrude hS
  exact ⟨bandsAt_mono hsub h1, h2, h5⟩

omit hH in
/-- Training and blank: the bands at `11/2`, and every activity below the action bar through. -/
theorem g_common (hH' : 11 / 2 ≤ H)
    (hξv : ∀ t ∈ Icc (0 : ℝ) H, ∀ j b, |G.driver t.toNNReal (.inr (.inr (.inl (j, b, ()))))| ≤ C.K.pv)
    (h0 : BandsAt G S0 0) (hY0 : KindBands G k YB0 YB0 0)
    (hT : ∀ s ∈ Ico (0 : ℝ) 4, ∀ i, G.input s i = 1 / 40)
    (hB : ∀ s ∈ Ico (4 : ℝ) (11 / 2), ∀ i, G.input s i = 0) :
    BandsAt G C.Sq (11 / 2) ∧ ∀ t ∈ Icc (0 : ℝ) (11 / 2), ∀ i, mindActivity (G.state t) i < 7 / 200 := by
  obtain ⟨htc, hhead, hlast, hsubT, hsteps, hPB1, hPB2, hPBx, -⟩ := id hok
  have hhead' : match C.train with | [] => True | st :: _ => st.P.a = (0 : ℚ) := by
    cases h : C.train with
    | nil => rw [h] at hhead; simp [TChain.headA] at hhead
    | cons st _ => rw [h] at hhead; exact hhead
  have hL : ∀ st ∈ C.train, (0 : ℚ) ≤ st.P.a ∧ (st.P.b : ℝ) ≤ H ∧
      ∀ s ∈ Ico (st.P.a : ℝ) st.P.b, ∀ i, G.input s i = 1 / 40 := by
    intro st hst
    obtain ⟨ha, hb, -⟩ := hsteps st hst
    have hb' : (st.P.b : ℝ) ≤ 4 := by exact_mod_cast hb
    have ha' : (0 : ℝ) ≤ st.P.a := by exact_mod_cast ha
    exact ⟨ha, by linarith, fun s hs i ↦ hT s ⟨ha'.trans hs.1, hs.2.trans_le hb'⟩ i⟩
  have hS0' : BandsAt G S0 ((0 : ℚ) : ℝ) := by simpa using h0
  have hY0' : KindBands G k YB0 YB0 ((0 : ℚ) : ℝ) := by simpa using hY0
  obtain ⟨hT1, -, hTbox⟩ := tchain_sound hK G hG hξx hξW hξv C.train S0 YB0 YB0 0 htc hL hhead' hS0' hY0'
  rw [hlast] at hT1
  have hT1' : BandsAt G C.Strain ((4 : ℚ) : ℝ) := bandsAt_mono hsubT hT1
  have r1 := crude_sound hK G hG hξx hξW hPB1 (by norm_num; linarith)
    (by rw [show (-4 : ℝ) * (((9 / 2 : ℚ) : ℝ) - ((4 : ℚ) : ℝ)) = -2 by norm_num]; exact exp_e2)
    (fun s hs i ↦ by
      have : ((4 : ℚ) : ℝ) = 4 := by norm_num
      have h' : ((9 / 2 : ℚ) : ℝ) = 9 / 2 := by norm_num
      rw [this, h'] at hs
      rw [hB s ⟨hs.1, by linarith [hs.2]⟩ i]; simp)
    hT1'
  have r2 := crude_sound hK G hG hξx hξW hPB2 (by norm_num; linarith)
    (by rw [show (-4 : ℝ) * (((11 / 2 : ℚ) : ℝ) - ((9 / 2 : ℚ) : ℝ)) = -4 by norm_num]; exact exp_e4)
    (fun s hs i ↦ by
      have h1 : ((9 / 2 : ℚ) : ℝ) = 9 / 2 := by norm_num
      have h2 : ((11 / 2 : ℚ) : ℝ) = 11 / 2 := by norm_num
      rw [h1, h2] at hs
      rw [hB s ⟨by linarith [hs.1], hs.2⟩ i]; simp)
    r1.1
  have h112 : ((11 / 2 : ℚ) : ℝ) = 11 / 2 := by norm_num
  refine ⟨by rw [← h112]; exact r2.1, fun t ht i ↦ ?_⟩
  rcases le_total t 4 with h4 | h4
  · have hcov := tchain_cover C.K C.train S0 YB0 YB0 0 htc hhead' t
      (by rw [hlast]; exact ⟨by simpa using ht.1, by simpa using h4⟩)
    rcases hcov with he | ⟨st, hst, htst⟩
    · have hc0 := (h0.1 i).2
      have hconv : G.targetConv i 0 = mindActivity (G.state 0) i := by
        unfold SharpPath.targetConv; exact expConv_zero _ _ _
      have ht0 : t = 0 := by rw [he]; norm_num
      have hx : ((S0.mh i : ℚ) : ℝ) < 7 / 200 := by
        have : S0.mh i < 7 / 200 := by simp only [S0, xStart]; norm_num
        have h' := (Rat.cast_lt (K := ℝ)).mpr this; push_cast at h'; exact h'
      rw [ht0]; linarith
    · have := hTbox st hst t htst i
      have hx := (hsteps st hst).2.2 i
      have : ((st.P.Xh i : ℚ) : ℝ) < 7 / 200 := by
        have h' := (Rat.cast_lt (K := ℝ)).mpr hx; push_cast at h'; exact h'
      linarith [hTbox st hst t htst i]
  rcases le_total t (9 / 2) with h9 | h9
  · have := (r1.2.1 t ⟨by norm_num; linarith, by norm_num; linarith⟩ i).2
    have hx : ((C.PB1.Xh i : ℚ) : ℝ) < 7 / 200 := by
      have h' := (Rat.cast_lt (K := ℝ)).mpr (hPBx i).1; push_cast at h'; exact h'
    linarith
  · have := (r2.2.1 t ⟨by norm_num; linarith, by norm_num; linarith [ht.2]⟩ i).2
    have hx : ((C.PB2.Xh i : ℚ) : ℝ) < 7 / 200 := by
      have h' := (Rat.cast_lt (K := ℝ)).mpr (hPBx i).2; push_cast at h'; exact h'
    linarith

/-- The query with the own bit one, before any return. -/
theorem g_on (hq : BandsAt G C.Sq (11 / 2))
    (hu : ∀ s ∈ Ico (11 / 2 : ℝ) (13 / 2), ∀ i, G.input s i = pairQuery 1 0 i) :
    BandsAt G C.Son (13 / 2) ∧
    (∀ t ∈ Icc (11 / 2 : ℝ) (23 / 4), ∀ i, mindActivity (G.state t) i < 7 / 200) ∧
    7 / 200 ≤ mindActivity (G.state 6) 0 ∧
    (∀ t ∈ Icc (11 / 2 : ℝ) (13 / 2), mindActivity (G.state t) 1 < 7 / 200 ∧
      mindActivity (G.state t) 2 < 7 / 200) := by
  obtain ⟨-, -, -, -, -, -, -, -, hPon, -, -, -, -, -, -, -, hX1, hX2, -, hhi1, hhi2, hlo1, hlo2⟩ := id hok
  have a : (((11 / 2 : ℚ)) : ℝ) = 11 / 2 := by norm_num
  have b : (((13 / 2 : ℚ)) : ℝ) = 13 / 2 := by norm_num
  have r := crude_sound hK G hG hξx hξW hPon (by rw [b]; linarith)
    (by rw [a, b, show (-4 : ℝ) * (13 / 2 - 11 / 2) = -4 by norm_num]; exact exp_e4)
    (fun s hs i ↦ by
      rw [a, b] at hs
      rw [hu s hs i]
      fin_cases i <;> norm_num [v3, uC, pairQuery])
    (by rw [a]; exact hq)
  have hX1' : ((C.Pon.Xh 1 : ℚ) : ℝ) < 7 / 200 := by
    have h' := (Rat.cast_lt (K := ℝ)).mpr hX1; push_cast at h'; exact h'
  have hX2' : ((C.Pon.Xh 2 : ℚ) : ℝ) < 7 / 200 := by
    have h' := (Rat.cast_lt (K := ℝ)).mpr hX2; push_cast at h'; exact h'
  have hrest (t : ℝ) (ht : t ∈ Icc (11 / 2 : ℝ) (13 / 2)) :
      mindActivity (G.state t) 1 < 7 / 200 ∧ mindActivity (G.state t) 2 < 7 / 200 := by
    have h1 := (r.2.1 t (by rw [a, b]; exact ht) 1).2
    have h2 := (r.2.1 t (by rw [a, b]; exact ht) 2).2
    constructor <;> linarith
  have hnear (t : ℝ) (ht : t ∈ Icc (11 / 2 : ℝ) (13 / 2)) :=
    abs_le.mp (G.activity_near_targetConv 0 (t1 := H) (ϖ := 1 / 10 ^ 6)
      (fun s hs ↦ hξx s hs 0) t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hhi' : ((PairPhase.Th C.Pon 0 : ℚ) : ℝ) - e1l * (PairPhase.Th C.Pon 0 - C.Sq.mh 0) +
      2 * (1 / 10 ^ 6) < 7 / 200 ∧ ((C.Sq.mh 0 : ℚ) : ℝ) ≤ PairPhase.Th C.Pon 0 := by
    have h1 := (Rat.cast_lt (K := ℝ)).mpr hhi1
    have h2 := (Rat.cast_le (K := ℝ)).mpr hhi2
    push_cast [pw_cast] at h1
    exact ⟨by linarith, h2⟩
  have hlo' : (7 / 200 : ℝ) ≤ ((PairPhase.Tl C.Pon 0 : ℚ) : ℝ) - e2h * (PairPhase.Tl C.Pon 0 - C.Sq.ml 0) -
      2 * (1 / 10 ^ 6) ∧ ((C.Sq.ml 0 : ℚ) : ℝ) ≤ PairPhase.Tl C.Pon 0 := by
    have h1 := (Rat.cast_le (K := ℝ)).mpr hlo1
    have h2 := (Rat.cast_le (K := ℝ)).mpr hlo2
    push_cast [pw_cast] at h1
    exact ⟨by linarith, h2⟩
  refine ⟨by rw [← b]; exact r.1, fun t ht i ↦ ?_, ?_, hrest⟩
  · have ht' : t ∈ Icc (11 / 2 : ℝ) (13 / 2) := ⟨ht.1, by linarith [ht.2]⟩
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · have hm := (r.2.2 t (by rw [a, b]; exact ht') 0).2
      rw [a] at hm
      have he : Real.exp (-1) ≤ Real.exp (-4 * (t - 11 / 2)) :=
        Real.exp_le_exp.mpr (by linarith [ht.2])
      have he1 := exp_e1.1
      have hn := hnear t ht'
      have hd : (0 : ℝ) ≤ PairPhase.Th C.Pon 0 - C.Sq.mh 0 := by linarith [hhi'.2]
      nlinarith [hhi'.1]
    · exact (hrest t ht').1
    · exact (hrest t ht').2
  · have ht6 : (6 : ℝ) ∈ Icc (11 / 2 : ℝ) (13 / 2) := ⟨by norm_num, by norm_num⟩
    have hm := (r.2.2 6 (by rw [a, b]; exact ht6) 0).1
    rw [a, show (-4 : ℝ) * (6 - 11 / 2) = -2 by norm_num] at hm
    have he2 := exp_e2.2
    have he0 := (Real.exp_pos (-2)).le
    have hn := hnear 6 ht6
    have hd : (0 : ℝ) ≤ PairPhase.Tl C.Pon 0 - C.Sq.ml 0 := by linarith [hlo'.2]
    nlinarith [hlo'.1]

/-- The query with the own bit zero, before any return. -/
theorem g_off (hq : BandsAt G C.Sq (11 / 2))
    (hu : ∀ s ∈ Ico (11 / 2 : ℝ) (13 / 2), ∀ i, G.input s i = 0) :
    BandsAt G C.Soff (13 / 2) ∧ ∀ t ∈ Icc (11 / 2 : ℝ) (13 / 2), ∀ i, mindActivity (G.state t) i < 7 / 200 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hPoff, -, -, -, -, -, -, -, -, hX, -⟩ := id hok
  have a : (((11 / 2 : ℚ)) : ℝ) = 11 / 2 := by norm_num
  have b : (((13 / 2 : ℚ)) : ℝ) = 13 / 2 := by norm_num
  have r := crude_sound hK G hG hξx hξW hPoff (by rw [b]; linarith)
    (by rw [a, b, show (-4 : ℝ) * (13 / 2 - 11 / 2) = -4 by norm_num]; exact exp_e4)
    (fun s hs i ↦ by rw [a, b] at hs; rw [hu s hs i]; simp)
    (by rw [a]; exact hq)
  refine ⟨by rw [← b]; exact r.1, fun t ht i ↦ ?_⟩
  have h := (r.2.1 t (by rw [a, b]; exact ht) i).2
  have hx : ((C.Poff.Xh i : ℚ) : ℝ) < 7 / 200 := by
    have h' := (Rat.cast_lt (K := ℝ)).mpr (hX i); push_cast at h'; exact h'
  linarith

/-- The read bands at `19/2` for each received pattern. -/
theorem g_reads :
    (BandsAt G C.Son (13 / 2) → (∀ s ∈ Ico (13 / 2 : ℝ) (19 / 2), ∀ i, G.input s i = pairQuery 1 1 i) →
      BandsAt G C.S3b (19 / 2)) ∧
    (BandsAt G C.Son (13 / 2) → (∀ s ∈ Ico (13 / 2 : ℝ) (19 / 2), ∀ i, G.input s i = pairQuery 1 0 i) →
      BandsAt G C.S3o (19 / 2)) ∧
    (BandsAt G C.Soff (13 / 2) → (∀ s ∈ Ico (13 / 2 : ℝ) (19 / 2), G.input s 0 = 0 ∧ 0 ≤ G.input s 1 ∧
      G.input s 1 ≤ 1 / 20 ∧ G.input s 2 = 0) → BandsAt G C.S3f (19 / 2)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h2b, h3b, h2o, h3o, h2f, h3f, -⟩ := id hok
  have a2 : (((13 / 2 : ℚ)) : ℝ) = 13 / 2 := by norm_num
  have b2 : (((15 / 2 : ℚ)) : ℝ) = 15 / 2 := by norm_num
  have b3 : (((19 / 2 : ℚ)) : ℝ) = 19 / 2 := by norm_num
  have e2 : Real.exp (-4 * (((15 / 2 : ℚ) : ℝ) - ((13 / 2 : ℚ) : ℝ))) = Real.exp (-4) := by norm_num
  have e3 : Real.exp (-4 * (((19 / 2 : ℚ) : ℝ) - ((15 / 2 : ℚ) : ℝ))) = Real.exp (-8) := by norm_num
  refine ⟨fun hq hu ↦ ?_, fun hq hu ↦ ?_, fun hq hu ↦ ?_⟩
  · have r2 := crude_sound hK G hG hξx hξW h2b (by rw [b2]; linarith) (by rw [e2]; exact exp_e4)
      (fun s hs i ↦ by
        rw [a2, b2] at hs; rw [hu s ⟨hs.1, by linarith [hs.2]⟩ i]
        fin_cases i <;> norm_num [v3, uC, pairQuery]) (by rw [a2]; exact hq)
    have r3 := crude_sound hK G hG hξx hξW h3b (by rw [b3]; exact hH) (by rw [e3]; exact exp_e8)
      (fun s hs i ↦ by
        rw [b2, b3] at hs; rw [hu s ⟨by linarith [hs.1], hs.2⟩ i]
        fin_cases i <;> norm_num [v3, uC, pairQuery]) r2.1
    rw [← b3]; exact r3.1
  · have r2 := crude_sound hK G hG hξx hξW h2o (by rw [b2]; linarith) (by rw [e2]; exact exp_e4)
      (fun s hs i ↦ by
        rw [a2, b2] at hs; rw [hu s ⟨hs.1, by linarith [hs.2]⟩ i]
        fin_cases i <;> norm_num [v3, uC, pairQuery]) (by rw [a2]; exact hq)
    have r3 := crude_sound hK G hG hξx hξW h3o (by rw [b3]; exact hH) (by rw [e3]; exact exp_e8)
      (fun s hs i ↦ by
        rw [b2, b3] at hs; rw [hu s ⟨by linarith [hs.1], hs.2⟩ i]
        fin_cases i <;> norm_num [v3, uC, pairQuery]) r2.1
    rw [← b3]; exact r3.1
  · have r2 := crude_sound hK G hG hξx hξW h2f (by rw [b2]; linarith) (by rw [e2]; exact exp_e4)
      (fun s hs i ↦ by
        rw [a2, b2] at hs
        obtain ⟨h0, h1, h2, h3⟩ := hu s ⟨hs.1, by linarith [hs.2]⟩
        obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
        · rw [h0]; norm_num [v3]
        · norm_num [v3, uC]; exact ⟨h1, h2⟩
        · rw [h3]; norm_num [v3]) (by rw [a2]; exact hq)
    have r3 := crude_sound hK G hG hξx hξW h3f (by rw [b3]; exact hH) (by rw [e3]; exact exp_e8)
      (fun s hs i ↦ by
        rw [b2, b3] at hs
        obtain ⟨h0, h1, h2, h3⟩ := hu s ⟨by linarith [hs.1], hs.2⟩
        obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
        · rw [h0]; norm_num [v3]
        · norm_num [v3, uC]; exact ⟨h1, h2⟩
        · rw [h3]; norm_num [v3]) r2.1
    rw [← b3]; exact r3.1

end
end MindFormal.A705SharedDescriptions
