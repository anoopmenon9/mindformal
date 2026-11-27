import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirNFam

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! 19.29.38: the run of a noise-variant mind along its checked chain: training and blank below
`3/125`, the query's activity box and its content-`0` approach until `25/4`, values within their
crude bound, and hence its first act: none by `25/4` with bit zero or with small value noise, an act
on its own content by `25/4` once its value innovation reaches `6/10000`. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set MeasureTheory CountableContinuationRepair PairChain
open scoped NNReal

theorem ratR_le {q r : ℚ} (h : q ≤ r) : (q : ℝ) ≤ r := Rat.cast_le.mpr h
theorem ratR_lt {q r : ℚ} (h : q < r) : (q : ℝ) < r := Rat.cast_lt.mpr h

section path
variable {k : Bool} {hk : (dirData nParams k).Admissible} (G : SharpPath 3 2 Unit Unit)
  (hG : G.data = (dirData nParams k).drift hk) {H : ℝ} (hH : 19 / 2 ≤ H)
  (hξx : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, |G.driver t.toNNReal (.inr (.inl i))| ≤ 1 / 10 ^ 6)
  (hξW : ∀ t ∈ Icc (0 : ℝ) H, ∀ i j, |G.driver t.toNNReal (.inl (i, j))| ≤ 1 / 10 ^ 6)
include hG hH hξx hξW

/-- Training and blank: the bands at `11/2`, and every activity at most `3/125` through. -/
theorem n_common
    (hξv : ∀ t ∈ Icc (0 : ℝ) H, ∀ j b, |G.driver t.toNNReal (.inr (.inr (.inl (j, b, ()))))| ≤ GN.C.K.pv)
    (h0 : BandsAt G S0 0) (hY0 : KindBands G k YB0 YB0 0)
    (hT : ∀ s ∈ Ico (0 : ℝ) 4, ∀ i, G.input s i = 1 / 40)
    (hB : ∀ s ∈ Ico (4 : ℝ) (11 / 2), ∀ i, G.input s i = 0) :
    BandsAt G GN.C.Sq (11 / 2) ∧ ∀ t ∈ Icc (0 : ℝ) (11 / 2), ∀ i, mindActivity (G.state t) i ≤ 3 / 125 := by
  obtain ⟨htc, hhead, hlast, hsubT, hsteps, hPB1, hPB2, -, -⟩ := id GN.ok
  obtain ⟨hNt, hNpb, -, -, -, -, -, -, -, -, -, -, -, -, hS0⟩ := nMargins
  have hhead' : match GN.C.train with | [] => True | st :: _ => st.P.a = (0 : ℚ) := by
    cases h : GN.C.train with
    | nil => rw [h] at hhead; simp [TChain.headA] at hhead
    | cons st _ => rw [h] at hhead; exact hhead
  have hL : ∀ st ∈ GN.C.train, (0 : ℚ) ≤ st.P.a ∧ (st.P.b : ℝ) ≤ H ∧
      ∀ s ∈ Ico (st.P.a : ℝ) st.P.b, ∀ i, G.input s i = 1 / 40 := by
    intro st hst
    obtain ⟨ha, hb, -⟩ := hsteps st hst
    have hb' : (st.P.b : ℝ) ≤ 4 := by exact_mod_cast hb
    have ha' : (0 : ℝ) ≤ st.P.a := by exact_mod_cast ha
    exact ⟨ha, by linarith, fun s hs i ↦ hT s ⟨ha'.trans hs.1, hs.2.trans_le hb'⟩ i⟩
  have hS0' : BandsAt G S0 ((0 : ℚ) : ℝ) := by simpa using h0
  have hY0' : KindBands G k YB0 YB0 ((0 : ℚ) : ℝ) := by simpa using hY0
  obtain ⟨hT1, -, hTbox⟩ := tchain_sound nMatch G hG hξx hξW hξv GN.C.train S0 YB0 YB0 0 htc hL hhead' hS0' hY0'
  rw [hlast] at hT1
  have hT1' : BandsAt G GN.C.Strain ((4 : ℚ) : ℝ) := bandsAt_mono hsubT hT1
  have r1 := crude_sound nMatch G hG hξx hξW hPB1 (by norm_num; linarith)
    (by rw [show (-4 : ℝ) * (((9 / 2 : ℚ) : ℝ) - ((4 : ℚ) : ℝ)) = -2 by norm_num]; exact exp_e2)
    (fun s hs i ↦ by
      have : ((4 : ℚ) : ℝ) = 4 := by norm_num
      have h' : ((9 / 2 : ℚ) : ℝ) = 9 / 2 := by norm_num
      rw [this, h'] at hs
      rw [hB s ⟨hs.1, by linarith [hs.2]⟩ i]; simp)
    hT1'
  have r2 := crude_sound nMatch G hG hξx hξW hPB2 (by norm_num; linarith)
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
  · have hcov := tchain_cover GN.C.K GN.C.train S0 YB0 YB0 0 htc hhead' t
      (by rw [hlast]; exact ⟨by simpa using ht.1, by simpa using h4⟩)
    rcases hcov with he | ⟨st, hst, htst⟩
    · have hc0 := (h0.1 i).2
      have hconv : G.targetConv i 0 = mindActivity (G.state 0) i := by
        unfold SharpPath.targetConv; exact expConv_zero _ _ _
      have ht0 : t = 0 := by rw [he]; norm_num
      have hx : ((S0.mh i : ℚ) : ℝ) ≤ 3 / 125 := by
        have h' := ratR_le (hS0 i); push_cast at h'; exact h'
      rw [ht0]; linarith
    · have hx : ((st.P.Xh i : ℚ) : ℝ) ≤ 3 / 125 := by
        have h' := ratR_le (hNt st hst i); push_cast at h'; exact h'
      linarith [hTbox st hst t htst i]
  rcases le_total t (9 / 2) with h9 | h9
  · have := (r1.2.1 t ⟨by norm_num; linarith, by norm_num; linarith⟩ i).2
    have hx : ((GN.C.PB1.Xh i : ℚ) : ℝ) ≤ 3 / 125 := by
      have h' := ratR_le (hNpb i).1; push_cast at h'; exact h'
    linarith
  · have := (r2.2.1 t ⟨by norm_num; linarith, by norm_num; linarith [ht.2]⟩ i).2
    have hx : ((GN.C.PB2.Xh i : ℚ) : ℝ) ≤ 3 / 125 := by
      have h' := ratR_le (hNpb i).2; push_cast at h'; exact h'
    linarith

/-- The query with the own bit one, before any return: the activity box, content `0` below its
approach ceiling until `25/4` and above its approach floor at `25/4`. -/
theorem n_on (hq : BandsAt G GN.C.Sq (11 / 2))
    (hu : ∀ s ∈ Ico (11 / 2 : ℝ) (13 / 2), ∀ i, G.input s i = pairQuery 1 0 i) :
    BandsAt G GN.C.Son (13 / 2) ∧
    (∀ t ∈ Icc (11 / 2 : ℝ) (13 / 2), ∀ i, mindActivity (G.state t) i < GN.C.Pon.Xh i) ∧
    (∀ t ∈ Icc (11 / 2 : ℝ) (25 / 4), mindActivity (G.state t) 0 ≤
      (PairPhase.Th GN.C.Pon 0 : ℝ) - ((PairPhase.Th GN.C.Pon 0 : ℝ) - GN.C.Sq.mh 0) * (497870 / 10 ^ 7) +
        2 * (1 / 10 ^ 6)) ∧
    (PairPhase.Tl GN.C.Pon 0 : ℝ) - (497871 / 10 ^ 7) * ((PairPhase.Tl GN.C.Pon 0 : ℝ) - GN.C.Sq.ml 0) -
      2 * (1 / 10 ^ 6) ≤ mindActivity (G.state (25 / 4)) 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, hPon, -⟩ := id GN.ok
  obtain ⟨-, -, -, -, -, -, -, -, hmh, hml, -⟩ := nMargins
  have a : (((11 / 2 : ℚ)) : ℝ) = 11 / 2 := by norm_num
  have b : (((13 / 2 : ℚ)) : ℝ) = 13 / 2 := by norm_num
  have r := crude_sound nMatch G hG hξx hξW hPon (by rw [b]; linarith)
    (by rw [a, b, show (-4 : ℝ) * (13 / 2 - 11 / 2) = -4 by norm_num]; exact exp_e4)
    (fun s hs i ↦ by
      rw [a, b] at hs
      rw [hu s hs i]
      fin_cases i <;> norm_num [v3, uC, pairQuery])
    (by rw [a]; exact hq)
  have hnear (t : ℝ) (ht : t ∈ Icc (11 / 2 : ℝ) (13 / 2)) :=
    abs_le.mp (G.activity_near_targetConv 0 (t1 := H) (ϖ := 1 / 10 ^ 6)
      (fun s hs ↦ hξx s hs 0) t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hmh' : ((GN.C.Sq.mh 0 : ℚ) : ℝ) ≤ PairPhase.Th GN.C.Pon 0 := ratR_le hmh
  have hml' : ((GN.C.Sq.ml 0 : ℚ) : ℝ) ≤ PairPhase.Tl GN.C.Pon 0 := ratR_le hml
  have he3 := exp_e3
  push_cast at he3
  refine ⟨by rw [← b]; exact r.1, fun t ht i ↦ (r.2.1 t (by rw [a, b]; exact ht) i).2, fun t ht ↦ ?_, ?_⟩
  · have ht' : t ∈ Icc (11 / 2 : ℝ) (13 / 2) := ⟨ht.1, by linarith [ht.2]⟩
    have hm := (r.2.2 t (by rw [a, b]; exact ht') 0).2
    rw [a] at hm
    have he : Real.exp (-3) ≤ Real.exp (-4 * (t - 11 / 2)) := Real.exp_le_exp.mpr (by linarith [ht.2])
    have hn := hnear t ht'
    have hd : (0 : ℝ) ≤ PairPhase.Th GN.C.Pon 0 - GN.C.Sq.mh 0 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr (he3.1.trans he)) hd]
  · have ht6 : (25 / 4 : ℝ) ∈ Icc (11 / 2 : ℝ) (13 / 2) := ⟨by norm_num, by norm_num⟩
    have hm := (r.2.2 (25 / 4) (by rw [a, b]; exact ht6) 0).1
    rw [a, show (-4 : ℝ) * (25 / 4 - 11 / 2) = -3 by norm_num] at hm
    have hn := hnear (25 / 4) ht6
    have hd : (0 : ℝ) ≤ PairPhase.Tl GN.C.Pon 0 - GN.C.Sq.ml 0 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr he3.2) hd]

/-- The query with the own bit zero, before any return: the activity box. -/
theorem n_off (hq : BandsAt G GN.C.Sq (11 / 2))
    (hu : ∀ s ∈ Ico (11 / 2 : ℝ) (13 / 2), ∀ i, G.input s i = 0) :
    BandsAt G GN.C.Soff (13 / 2) ∧
      ∀ t ∈ Icc (11 / 2 : ℝ) (13 / 2), ∀ i, mindActivity (G.state t) i < GN.C.Poff.Xh i := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hPoff, -⟩ := id GN.ok
  have a : (((11 / 2 : ℚ)) : ℝ) = 11 / 2 := by norm_num
  have b : (((13 / 2 : ℚ)) : ℝ) = 13 / 2 := by norm_num
  have r := crude_sound nMatch G hG hξx hξW hPoff (by rw [b]; linarith)
    (by rw [a, b, show (-4 : ℝ) * (13 / 2 - 11 / 2) = -4 by norm_num]; exact exp_e4)
    (fun s hs i ↦ by rw [a, b] at hs; rw [hu s hs i]; simp)
    (by rw [a]; exact hq)
  exact ⟨by rw [← b]; exact r.1, fun t ht i ↦ (r.2.1 t (by rw [a, b]; exact ht) i).2⟩

end path

/-- The values through `25/4` stay within `D + pv` when the activities stay below `1/20`. -/
theorem n_vbound {k : Bool} {hk : (dirData nParams k).Admissible} (G : SharpPath 3 2 Unit Unit)
    (hG : G.data = (dirData nParams k).drift hk) {pv D V : ℝ}
    (hX : ∀ s ∈ Icc (0 : ℝ) (25 / 4), ∀ j, mindActivity (G.state s) j ≤ 1 / 20)
    (hr0 : ∀ j, mindTrace (G.state 0) j () ≤ 1 / 20)
    (hu : ∀ s ∈ Icc (0 : ℝ) (25 / 4), ∀ i, G.input s i ≤ 1 / 20)
    (hξv : ∀ s ∈ Icc (0 : ℝ) (25 / 4), ∀ j b, |G.driver s.toNNReal (.inr (.inr (.inl (j, b, ()))))| ≤ pv)
    (hv0 : ∀ j b, vdet G b j 0 = 0) (hD0 : 0 ≤ D) (hV : D + pv < V)
    (hD : 25 / 4 * (1 / 20 * (1 / 50) * (1 / 20 / 10 + 3 * ((8 * (1 / 20) + 1 / 20 / 1) * V))) ≤ D) :
    (∀ t ∈ Icc (0 : ℝ) (25 / 4), ∀ j b, |vdet G b j t| ≤ D) ∧
      ∀ t ∈ Icc (0 : ℝ) (25 / 4), ∀ j b, |mindValue (G.state t) j b ()| ≤ D + pv := by
  have htau : ((nParams.tau : ℚ) : ℝ) = 1 := by norm_num [nParams]
  have hη : ∀ b, |((dirData nParams k).drift hk).η b| ≤ 1 / 50 := by
    intro b
    rw [dir_eta]
    have hl : ((nParams.lam : ℚ) : ℝ) = 1 / 100 := by norm_num [nParams]
    rw [hl]
    split_ifs <;> norm_num
  have hc := value_crude G hG (T := 25 / 4) (X := 1 / 20) (U := 1 / 20) (pv := pv) (V := V) (D := D)
    (eb := 1 / 50) (by norm_num) (by rw [htau]; norm_num) hX hr0 hu hξv hv0 hη (by norm_num) hD0 hV
    (by rw [htau]; exact hD)
  refine ⟨hc, fun t ht j b ↦ ?_⟩
  have h1 := hc t ht j b
  have h2 := hξv t ht j b
  have : mindValue (G.state t) j b () = vdet G b j t + G.driver t.toNNReal (.inr (.inr (.inl (j, b, ())))) := by
    simp only [vdet, mindValue]; ring
  rw [this]
  calc _ ≤ |vdet G b j t| + |G.driver t.toNNReal (.inr (.inr (.inl (j, b, ()))))| := abs_add_le _ _
    _ ≤ D + pv := by linarith

end
end MindFormal.A705SharedDescriptions
