import MindFormal.Chapters.Ch16.A705SharedDescriptions.PairChain

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.29 part 6: a pair mind's run through the calendar. On any sharp path of either mind
with every innovation within `10⁻⁶` through `19/2`, from the prepared start: no output reaches
the action bar `7/200` through training and the blank; with its own bit one the own content
stays below the bar through `23/4` and is above it at `6`; with its own bit zero no output
reaches the bar before `13/2`; and at `19/2` the answer content is aware (activity at least
`10⁻⁵`) when both bits arrived and unaware otherwise. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set MeasureTheory CountableContinuationRepair PairChain
open scoped NNReal

theorem exp_neg_nat_eq (k : ℕ) : Real.exp (-(k : ℝ)) = (Real.exp 1)⁻¹ ^ k := by
  rw [← Real.exp_neg, ← Real.exp_nat_mul]; ring_nf

theorem exp_neg_nat_bounds (k : ℕ) :
    (1 / 2.7182818286 : ℝ) ^ k ≤ Real.exp (-(k : ℝ)) ∧
      Real.exp (-(k : ℝ)) ≤ (1 / 2.7182818283 : ℝ) ^ k := by
  rw [exp_neg_nat_eq]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  constructor
  · apply pow_le_pow_left₀ (by norm_num)
    rw [one_div]; exact inv_anti₀ hpos h2.le
  · apply pow_le_pow_left₀ (inv_nonneg.mpr hpos.le)
    rw [one_div]; exact inv_anti₀ (by norm_num) h1.le

theorem exp_e1 : (e1l : ℝ) ≤ Real.exp (-1) ∧ Real.exp (-1) ≤ e1h := by
  have h := exp_neg_nat_bounds 1
  norm_num [e1l, e1h] at h ⊢; constructor <;> linarith [h.1, h.2]

theorem exp_e2 : (e2l : ℝ) ≤ Real.exp (-2) ∧ Real.exp (-2) ≤ e2h := by
  have h := exp_neg_nat_bounds 2
  norm_num [e2l, e2h] at h ⊢; constructor <;> linarith [h.1, h.2]

theorem exp_e4 : (e4l : ℝ) ≤ Real.exp (-4) ∧ Real.exp (-4) ≤ e4h := by
  have h := exp_neg_nat_bounds 4
  norm_num [e4l, e4h] at h ⊢; constructor <;> linarith [h.1, h.2]

theorem exp_e8 : (e8l : ℝ) ≤ Real.exp (-8) ∧ Real.exp (-8) ≤ e8h := by
  have h := exp_neg_nat_bounds 8
  norm_num [e8l, e8h] at h ⊢; constructor <;> linarith [h.1, h.2]

/-- The query input of a pair mind: `b/20` on its own content, `m/20` on the returned content. -/
def pairQuery (b m : ℝ) (i : Fin 3) : ℝ := if i.val = 0 then b / 20 else if i.val = 1 then m / 20 else 0

theorem v3_cast (a b c : ℚ) (i : Fin 3) :
    ((v3 a b c i : ℚ) : ℝ) = if i.val = 0 then (a : ℝ) else if i.val = 1 then (b : ℝ) else c := by
  unfold v3; split_ifs <;> rfl

/-- The race and read margins the kernel decides. -/
theorem act_hi_q : PairPhase.Th Q1on 0 - e1l * (PairPhase.Th Q1on 0 - Sq.mh 0) + 2 * PairPhase.pw < 7 / 200 ∧
    Sq.mh 0 ≤ PairPhase.Th Q1on 0 := by decide +kernel
theorem act_lo_q : 7 / 200 ≤ PairPhase.Tl Q1on 0 - e2h * (PairPhase.Tl Q1on 0 - Sq.ml 0) - 2 * PairPhase.pw ∧
    Sq.ml 0 ≤ PairPhase.Tl Q1on 0 := by decide +kernel
theorem read_both_q : 1 / 100000 ≤ (PairPhase.next Sboth2 Q3both).ml 2 - 2 * PairPhase.pw := by decide +kernel
theorem read_own_q : (PairPhase.next Sown2 Q3own).mh 2 + 2 * PairPhase.pw < 1 / 100000 := by decide +kernel
theorem read_off_q : (PairPhase.next Soff2 Q3off).mh 2 + 2 * PairPhase.pw < 1 / 100000 := by decide +kernel

theorem pw_cast : ((PairPhase.pw : ℚ) : ℝ) = 1 / 10 ^ 6 := by norm_num [PairPhase.pw]

theorem bands_time {G : SharpPath 3 2 Unit Unit} {S : PairBands} {q : ℚ} {t : ℝ}
    (h : (q : ℝ) = t) (hb : BandsAt G S q) : BandsAt G S t := h ▸ hb

section run
variable {k : Bool} (G : SharpPath 3 2 Unit Unit) (hG : G.data = pairDrift k)
  (hξ : ∀ t ∈ Icc (0 : ℝ) (19 / 2), ∀ c, |G.driver t.toNNReal c| ≤ 1 / 10 ^ 6)
include hG hξ

/-- Training and blank: the bands at `11/2`, and every activity below `235/10⁴` through. -/
theorem pair_common (h0 : BandsAt G S0 0)
    (hT : ∀ s ∈ Ico (0 : ℝ) 4, ∀ i, G.input s i = 1 / 40)
    (hB : ∀ s ∈ Ico (4 : ℝ) (11 / 2), ∀ i, G.input s i = 0) :
    BandsAt G Sq (11 / 2) ∧ ∀ t ∈ Icc (0 : ℝ) (11 / 2), ∀ i, mindActivity (G.state t) i < 235 / 10000 := by
  have a1 : ((P1.a : ℚ) : ℝ) = 0 := by norm_num [P1]
  have b1 : ((P1.b : ℚ) : ℝ) = 2 := by norm_num [P1]
  have a2 : ((P2.a : ℚ) : ℝ) = 2 := by norm_num [P2]
  have b2 : ((P2.b : ℚ) : ℝ) = 4 := by norm_num [P2]
  have a3 : ((B1.a : ℚ) : ℝ) = 4 := by norm_num [B1]
  have b3 : ((B1.b : ℚ) : ℝ) = 9 / 2 := by norm_num [B1]
  have a4 : ((B2.a : ℚ) : ℝ) = 9 / 2 := by norm_num [B2]
  have b4 : ((B2.b : ℚ) : ℝ) = 11 / 2 := by norm_num [B2]
  have uT' : ((uT : ℚ) : ℝ) = 1 / 40 := by norm_num [uT]
  have r1 := phase_sound G hG S0 P1 check_P1 (by rw [b1]; norm_num) hξ
    (by rw [a1, b1, show (-4 : ℝ) * (2 - 0) = -8 by norm_num]; exact exp_e8)
    (fun s hs i ↦ by
      rw [a1, b1] at hs
      rw [hT s ⟨hs.1, by linarith [hs.2]⟩ i]
      change ((uT : ℚ) : ℝ) ≤ 1 / 40 ∧ 1 / 40 ≤ ((uT : ℚ) : ℝ)
      rw [uT']; exact ⟨le_rfl, le_rfl⟩)
    (by rw [a1]; exact h0)
  have r2 := phase_sound G hG S1 P2 check_P2 (by rw [b2]; norm_num) hξ
    (by rw [a2, b2, show (-4 : ℝ) * (4 - 2) = -8 by norm_num]; exact exp_e8)
    (fun s hs i ↦ by
      rw [a2, b2] at hs
      rw [hT s ⟨by linarith [hs.1], hs.2⟩ i]
      change ((uT : ℚ) : ℝ) ≤ 1 / 40 ∧ 1 / 40 ≤ ((uT : ℚ) : ℝ)
      rw [uT']; exact ⟨le_rfl, le_rfl⟩)
    (bands_time (b1.trans a2.symm) r1.1)
  have r3 := phase_sound G hG S2 B1 check_B1 (by rw [b3]; norm_num) hξ
    (by rw [a3, b3, show (-4 : ℝ) * (9 / 2 - 4) = -2 by norm_num]; exact exp_e2)
    (fun s hs i ↦ by
      rw [a3, b3] at hs
      rw [hB s ⟨hs.1, by linarith [hs.2]⟩ i]
      change ((0 : ℚ) : ℝ) ≤ 0 ∧ 0 ≤ ((0 : ℚ) : ℝ)
      norm_num)
    (bands_time (b2.trans a3.symm) r2.1)
  have r4 := phase_sound G hG S3 B2 check_B2 (by rw [b4]; norm_num) hξ
    (by rw [a4, b4, show (-4 : ℝ) * (11 / 2 - 9 / 2) = -4 by norm_num]; exact exp_e4)
    (fun s hs i ↦ by
      rw [a4, b4] at hs
      rw [hB s ⟨by linarith [hs.1], hs.2⟩ i]
      change ((0 : ℚ) : ℝ) ≤ 0 ∧ 0 ≤ ((0 : ℚ) : ℝ)
      norm_num)
    (bands_time (b3.trans a4.symm) r3.1)
  refine ⟨bands_time b4 r4.1, fun t ht i ↦ ?_⟩
  have X1 : ((P1.Xh i : ℚ) : ℝ) = 235 / 10000 := by norm_num [P1]
  have X2 : ((P2.Xh i : ℚ) : ℝ) = 235 / 10000 := by norm_num [P2]
  have X3 : ((B1.Xh i : ℚ) : ℝ) = 235 / 10000 := by norm_num [B1]
  have X4 : ((B2.Xh i : ℚ) : ℝ) = 90 / 10000 := by norm_num [B2]
  rcases le_total t 2 with h1 | h1
  · have := (r1.2.1 t (by rw [a1, b1]; exact ⟨ht.1, h1⟩) i).2
    rwa [X1] at this
  rcases le_total t 4 with h2 | h2
  · have := (r2.2.1 t (by rw [a2, b2]; exact ⟨h1, h2⟩) i).2
    rwa [X2] at this
  rcases le_total t (9 / 2) with h3 | h3
  · have := (r3.2.1 t (by rw [a3, b3]; exact ⟨h2, h3⟩) i).2
    rwa [X3] at this
  · have := (r4.2.1 t (by rw [a4, b4]; exact ⟨h3, ht.2⟩) i).2
    rw [X4] at this; linarith

/-- The query with the own bit one, before any return: the own content stays below the bar
through `23/4` and is above it at `6`; the other two stay below it through `13/2`. -/
theorem pair_on (hq : BandsAt G Sq (11 / 2))
    (hu : ∀ s ∈ Ico (11 / 2 : ℝ) (13 / 2), ∀ i, G.input s i = pairQuery 1 0 i) :
    BandsAt G Son (13 / 2) ∧
    (∀ t ∈ Icc (11 / 2 : ℝ) (23 / 4), ∀ i, mindActivity (G.state t) i < 7 / 200) ∧
    7 / 200 ≤ mindActivity (G.state 6) 0 ∧
    (∀ t ∈ Icc (11 / 2 : ℝ) (13 / 2), mindActivity (G.state t) 1 < 7 / 200 ∧
      mindActivity (G.state t) 2 < 7 / 200) := by
  have a : ((Q1on.a : ℚ) : ℝ) = 11 / 2 := by norm_num [Q1on]
  have b : ((Q1on.b : ℚ) : ℝ) = 13 / 2 := by norm_num [Q1on]
  have r := phase_sound G hG Sq Q1on check_Q1on (by rw [b]; norm_num) hξ
    (by rw [a, b, show (-4 : ℝ) * (13 / 2 - 11 / 2) = -4 by norm_num]; exact exp_e4)
    (fun s hs i ↦ by
      rw [a, b] at hs
      rw [hu s hs i]
      fin_cases i <;> norm_num [Q1on, v3, uC, pairQuery])
    (by rw [a]; exact hq)
  have hX1 (t : ℝ) (ht : t ∈ Icc (11 / 2 : ℝ) (13 / 2)) :
      mindActivity (G.state t) 1 < 7 / 200 ∧ mindActivity (G.state t) 2 < 7 / 200 := by
    have h1 := (r.2.1 t (by rw [a, b]; exact ht) 1).2
    have h2 := (r.2.1 t (by rw [a, b]; exact ht) 2).2
    norm_num [Q1on, v3] at h1 h2
    constructor <;> linarith
  have hnear (t : ℝ) (ht : t ∈ Icc (11 / 2 : ℝ) (13 / 2)) :=
    abs_le.mp (G.activity_near_targetConv 0 (t1 := 19 / 2) (ϖ := 1 / 10 ^ 6)
      (fun s hs ↦ hξ s hs _) t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hhi := act_hi_q
  have hlo := act_lo_q
  have hhi' : ((PairPhase.Th Q1on 0 : ℚ) : ℝ) - e1l * (PairPhase.Th Q1on 0 - Sq.mh 0) +
      2 * (1 / 10 ^ 6) < 7 / 200 ∧ ((Sq.mh 0 : ℚ) : ℝ) ≤ PairPhase.Th Q1on 0 := by
    have h1 := (Rat.cast_lt (K := ℝ)).mpr hhi.1
    have h2 := (Rat.cast_le (K := ℝ)).mpr hhi.2
    push_cast [pw_cast] at h1
    exact ⟨by linarith, h2⟩
  have hlo' : (7 / 200 : ℝ) ≤ ((PairPhase.Tl Q1on 0 : ℚ) : ℝ) - e2h * (PairPhase.Tl Q1on 0 - Sq.ml 0) -
      2 * (1 / 10 ^ 6) ∧ ((Sq.ml 0 : ℚ) : ℝ) ≤ PairPhase.Tl Q1on 0 := by
    have h1 := (Rat.cast_le (K := ℝ)).mpr hlo.1
    have h2 := (Rat.cast_le (K := ℝ)).mpr hlo.2
    push_cast [pw_cast] at h1
    exact ⟨by linarith, h2⟩
  refine ⟨bands_time b r.1, fun t ht i ↦ ?_, ?_, hX1⟩
  · have ht' : t ∈ Icc (11 / 2 : ℝ) (13 / 2) := ⟨ht.1, by linarith [ht.2]⟩
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · have hm := (r.2.2 t (by rw [a, b]; exact ht') 0).2
      rw [a] at hm
      have he : Real.exp (-1) ≤ Real.exp (-4 * (t - 11 / 2)) :=
        Real.exp_le_exp.mpr (by linarith [ht.2])
      have he1 := exp_e1.1
      have hn := hnear t ht'
      have hd : (0 : ℝ) ≤ PairPhase.Th Q1on 0 - Sq.mh 0 := by linarith [hhi'.2]
      nlinarith [hhi'.1]
    · exact (hX1 t ht').1
    · exact (hX1 t ht').2
  · have ht6 : (6 : ℝ) ∈ Icc (11 / 2 : ℝ) (13 / 2) := ⟨by norm_num, by norm_num⟩
    have hm := (r.2.2 6 (by rw [a, b]; exact ht6) 0).1
    rw [a, show (-4 : ℝ) * (6 - 11 / 2) = -2 by norm_num] at hm
    have he2 := exp_e2.2
    have he0 := (Real.exp_pos (-2)).le
    have hn := hnear 6 ht6
    have hd : (0 : ℝ) ≤ PairPhase.Tl Q1on 0 - Sq.ml 0 := by linarith [hlo'.2]
    nlinarith [hlo'.1]

/-- The query with the own bit zero, before any return: every content below the bar. -/
theorem pair_off (hq : BandsAt G Sq (11 / 2))
    (hu : ∀ s ∈ Ico (11 / 2 : ℝ) (13 / 2), ∀ i, G.input s i = 0) :
    BandsAt G Soff (13 / 2) ∧
    ∀ t ∈ Icc (11 / 2 : ℝ) (13 / 2), ∀ i, mindActivity (G.state t) i < 7 / 200 := by
  have a : ((Q1off.a : ℚ) : ℝ) = 11 / 2 := by norm_num [Q1off]
  have b : ((Q1off.b : ℚ) : ℝ) = 13 / 2 := by norm_num [Q1off]
  have r := phase_sound G hG Sq Q1off check_Q1off (by rw [b]; norm_num) hξ
    (by rw [a, b, show (-4 : ℝ) * (13 / 2 - 11 / 2) = -4 by norm_num]; exact exp_e4)
    (fun s hs i ↦ by
      rw [a, b] at hs
      rw [hu s hs i]
      norm_num [Q1off])
    (by rw [a]; exact hq)
  refine ⟨bands_time b r.1, fun t ht i ↦ ?_⟩
  have h := (r.2.1 t (by rw [a, b]; exact ht) i).2
  have hX : ((Q1off.Xh i : ℚ) : ℝ) ≤ 6 / 10000 := by
    fin_cases i <;> norm_num [Q1off, v3]
  linarith

/-- Both bits arrived: the answer content is aware at `19/2`. -/
theorem pair_both (hq : BandsAt G Son (13 / 2))
    (hu : ∀ s ∈ Ico (13 / 2 : ℝ) (19 / 2), ∀ i, G.input s i = pairQuery 1 1 i) :
    1 / 100000 ≤ mindActivity (G.state (19 / 2)) 2 := by
  have a2 : ((Q2both.a : ℚ) : ℝ) = 13 / 2 := by norm_num [Q2both]
  have b2 : ((Q2both.b : ℚ) : ℝ) = 15 / 2 := by norm_num [Q2both]
  have a3 : ((Q3both.a : ℚ) : ℝ) = 15 / 2 := by norm_num [Q3both]
  have b3 : ((Q3both.b : ℚ) : ℝ) = 19 / 2 := by norm_num [Q3both]
  have r2 := phase_sound G hG Son Q2both check_Q2both (by rw [b2]; norm_num) hξ
    (by rw [a2, b2, show (-4 : ℝ) * (15 / 2 - 13 / 2) = -4 by norm_num]; exact exp_e4)
    (fun s hs i ↦ by
      rw [a2, b2] at hs
      rw [hu s ⟨hs.1, by linarith [hs.2]⟩ i]
      fin_cases i <;> norm_num [Q2both, v3, uC, pairQuery])
    (by rw [a2]; exact hq)
  have r3 := phase_sound G hG Sboth2 Q3both check_Q3both b3.le hξ
    (by rw [a3, b3, show (-4 : ℝ) * (19 / 2 - 15 / 2) = -8 by norm_num]; exact exp_e8)
    (fun s hs i ↦ by
      rw [a3, b3] at hs
      rw [hu s ⟨by linarith [hs.1], hs.2⟩ i]
      fin_cases i <;> norm_num [Q3both, v3, uC, pairQuery])
    (bands_time (b2.trans a3.symm) r2.1)
  have hm := ((bands_time b3 r3.1).1 2).1
  have hn := abs_le.mp (G.activity_near_targetConv 2 (t1 := 19 / 2) (ϖ := 1 / 10 ^ 6)
    (fun s hs ↦ hξ s hs _) (19 / 2) ⟨by norm_num, le_rfl⟩)
  have hr : (1 / 100000 : ℝ) ≤ ((PairPhase.next Sboth2 Q3both).ml 2 : ℝ) - 2 * (1 / 10 ^ 6) := by
    have h1 := (Rat.cast_le (K := ℝ)).mpr read_both_q
    push_cast [pw_cast] at h1
    linarith
  linarith [hn.1]

/-- Own bit one, no return: the answer content is unaware at `19/2`. -/
theorem pair_own (hq : BandsAt G Son (13 / 2))
    (hu : ∀ s ∈ Ico (13 / 2 : ℝ) (19 / 2), ∀ i, G.input s i = pairQuery 1 0 i) :
    mindActivity (G.state (19 / 2)) 2 < 1 / 100000 := by
  have a2 : ((Q2own.a : ℚ) : ℝ) = 13 / 2 := by norm_num [Q2own]
  have b2 : ((Q2own.b : ℚ) : ℝ) = 15 / 2 := by norm_num [Q2own]
  have a3 : ((Q3own.a : ℚ) : ℝ) = 15 / 2 := by norm_num [Q3own]
  have b3 : ((Q3own.b : ℚ) : ℝ) = 19 / 2 := by norm_num [Q3own]
  have r2 := phase_sound G hG Son Q2own check_Q2own (by rw [b2]; norm_num) hξ
    (by rw [a2, b2, show (-4 : ℝ) * (15 / 2 - 13 / 2) = -4 by norm_num]; exact exp_e4)
    (fun s hs i ↦ by
      rw [a2, b2] at hs
      rw [hu s ⟨hs.1, by linarith [hs.2]⟩ i]
      fin_cases i <;> norm_num [Q2own, v3, uC, pairQuery])
    (by rw [a2]; exact hq)
  have r3 := phase_sound G hG Sown2 Q3own check_Q3own b3.le hξ
    (by rw [a3, b3, show (-4 : ℝ) * (19 / 2 - 15 / 2) = -8 by norm_num]; exact exp_e8)
    (fun s hs i ↦ by
      rw [a3, b3] at hs
      rw [hu s ⟨by linarith [hs.1], hs.2⟩ i]
      fin_cases i <;> norm_num [Q3own, v3, uC, pairQuery])
    (bands_time (b2.trans a3.symm) r2.1)
  have hm := ((bands_time b3 r3.1).1 2).2
  have hn := abs_le.mp (G.activity_near_targetConv 2 (t1 := 19 / 2) (ϖ := 1 / 10 ^ 6)
    (fun s hs ↦ hξ s hs _) (19 / 2) ⟨by norm_num, le_rfl⟩)
  have hr : ((PairPhase.next Sown2 Q3own).mh 2 : ℝ) + 2 * (1 / 10 ^ 6) < 1 / 100000 := by
    have h1 := (Rat.cast_lt (K := ℝ)).mpr read_own_q
    push_cast [pw_cast] at h1
    linarith
  linarith [hn.2]

/-- Own bit zero, any returned input on content `1`: the answer content is unaware at `19/2`. -/
theorem pair_offq (hq : BandsAt G Soff (13 / 2))
    (hu : ∀ s ∈ Ico (13 / 2 : ℝ) (19 / 2), G.input s 0 = 0 ∧ 0 ≤ G.input s 1 ∧
      G.input s 1 ≤ 1 / 20 ∧ G.input s 2 = 0) :
    mindActivity (G.state (19 / 2)) 2 < 1 / 100000 := by
  have a2 : ((Q2off.a : ℚ) : ℝ) = 13 / 2 := by norm_num [Q2off]
  have b2 : ((Q2off.b : ℚ) : ℝ) = 15 / 2 := by norm_num [Q2off]
  have a3 : ((Q3off.a : ℚ) : ℝ) = 15 / 2 := by norm_num [Q3off]
  have b3 : ((Q3off.b : ℚ) : ℝ) = 19 / 2 := by norm_num [Q3off]
  have r2 := phase_sound G hG Soff Q2off check_Q2off (by rw [b2]; norm_num) hξ
    (by rw [a2, b2, show (-4 : ℝ) * (15 / 2 - 13 / 2) = -4 by norm_num]; exact exp_e4)
    (fun s hs i ↦ by
      rw [a2, b2] at hs
      obtain ⟨h0, h1, h2, h3⟩ := hu s ⟨hs.1, by linarith [hs.2]⟩
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      · rw [h0]; norm_num [Q2off, v3]
      · norm_num [Q2off, v3, uC]; exact ⟨h1, h2⟩
      · rw [h3]; norm_num [Q2off, v3])
    (by rw [a2]; exact hq)
  have r3 := phase_sound G hG Soff2 Q3off check_Q3off b3.le hξ
    (by rw [a3, b3, show (-4 : ℝ) * (19 / 2 - 15 / 2) = -8 by norm_num]; exact exp_e8)
    (fun s hs i ↦ by
      rw [a3, b3] at hs
      obtain ⟨h0, h1, h2, h3⟩ := hu s ⟨by linarith [hs.1], hs.2⟩
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      · rw [h0]; norm_num [Q3off, v3]
      · norm_num [Q3off, v3, uC]; exact ⟨h1, h2⟩
      · rw [h3]; norm_num [Q3off, v3])
    (bands_time (b2.trans a3.symm) r2.1)
  have hm := ((bands_time b3 r3.1).1 2).2
  have hn := abs_le.mp (G.activity_near_targetConv 2 (t1 := 19 / 2) (ϖ := 1 / 10 ^ 6)
    (fun s hs ↦ hξ s hs _) (19 / 2) ⟨by norm_num, le_rfl⟩)
  have hr : ((PairPhase.next Soff2 Q3off).mh 2 : ℝ) + 2 * (1 / 10 ^ 6) < 1 / 100000 := by
    have h1 := (Rat.cast_lt (K := ℝ)).mpr read_off_q
    push_cast [pw_cast] at h1
    linarith
  linarith [hn.2]

end run

end
end MindFormal.A705SharedDescriptions
