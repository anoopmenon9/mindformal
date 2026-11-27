import MindFormal.Chapters.Ch16.A705SharedDescriptions.PairRun

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.29.38: the base pair's run beyond 19.29.21's reads: the answer content's upper band at
`19/2` when both bits arrived, its value at `13/2`, and, when every input ends at `19/2`, its
decay to below the awareness bar by `23/2`. -/

namespace MindFormal.A705SharedDescriptions.PairChain

def Dk1 : PairPhase := ⟨(19 / 2 : ℚ), (21 / 2 : ℚ), (v3 (0 : ℚ) (0 : ℚ) (0 : ℚ)), (v3 (0 : ℚ) (0 : ℚ) (0 : ℚ)), (v3 (-3 / 1000000 : ℚ) (-3 / 1000000 : ℚ) (-3 / 1000000 : ℚ)), (v3 (11623 / 250000 : ℚ) (46241 / 1000000 : ℚ) (53 / 500000 : ℚ)),
  (fun i j ↦ if i.val = 0 then v3 (143 / 200000 : ℚ) (743 / 1000000 : ℚ) (107 / 125000 : ℚ) j else if i.val = 1 then v3 (1131 / 1000000 : ℚ) (567 / 500000 : ℚ) (311 / 250000 : ℚ) j else v3 (2057 / 1000000 : ℚ) (2059 / 1000000 : ℚ) (2071 / 1000000 : ℚ) j),
  (fun i j ↦ if i.val = 0 then v3 (3269 / 250000 : ℚ) (11861 / 1000000 : ℚ) (7637 / 1000000 : ℚ) j else if i.val = 1 then v3 (669 / 62500 : ℚ) (1337 / 125000 : ℚ) (1619 / 250000 : ℚ) j else v3 (1253 / 500000 : ℚ) (2503 / 1000000 : ℚ) (499 / 200000 : ℚ) j), e4l, e4h⟩
def Dk2 : PairPhase := ⟨(21 / 2 : ℚ), (23 / 2 : ℚ), (v3 (0 : ℚ) (0 : ℚ) (0 : ℚ)), (v3 (0 : ℚ) (0 : ℚ) (0 : ℚ)), (v3 (-3 / 1000000 : ℚ) (-3 / 1000000 : ℚ) (-3 / 1000000 : ℚ)), (v3 (931 / 500000 : ℚ) (1697 / 1000000 : ℚ) (53 / 500000 : ℚ)),
  (fun i j ↦ if i.val = 0 then v3 (701 / 1000000 : ℚ) (731 / 1000000 : ℚ) (53 / 62500 : ℚ) j else if i.val = 1 then v3 (1121 / 1000000 : ℚ) (281 / 250000 : ℚ) (619 / 500000 : ℚ) j else v3 (2057 / 1000000 : ℚ) (2059 / 1000000 : ℚ) (2071 / 1000000 : ℚ) j),
  (fun i j ↦ if i.val = 0 then v3 (13121 / 1000000 : ℚ) (2381 / 200000 : ℚ) (3829 / 500000 : ℚ) j else if i.val = 1 then v3 (1343 / 125000 : ℚ) (671 / 62500 : ℚ) (1299 / 200000 : ℚ) j else v3 (627 / 250000 : ℚ) (1253 / 500000 : ℚ) (39 / 15625 : ℚ) j), e4l, e4h⟩

def Sboth3 : PairBands := PairPhase.next Sboth2 Q3both
def Sdk1 : PairBands := PairPhase.next Sboth3 Dk1

theorem check_Dk1 : PairPhase.Check Sboth3 Dk1 := by decide +kernel
theorem check_Dk2 : PairPhase.Check Sdk1 Dk2 := by decide +kernel

/-- The kernel-decided read margins beyond 19.29.21's. -/
theorem read_both_hi_q : Sboth3.mh 2 + 2 * PairPhase.pw < 3 / 20000 := by decide +kernel
theorem read_on_q : Son.mh 2 + 2 * PairPhase.pw < 1 / 100000 := by decide +kernel
theorem read_off13_q : Soff.mh 2 + 2 * PairPhase.pw < 1 / 100000 := by decide +kernel
theorem read_decay_q : (PairPhase.next Sdk1 Dk2).mh 2 + 2 * PairPhase.pw < 1 / 100000 := by
  decide +kernel

end MindFormal.A705SharedDescriptions.PairChain

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set MeasureTheory CountableContinuationRepair PairChain
open scoped NNReal

section run
variable {k : Bool} (G : SharpPath 3 2 Unit Unit) (hG : G.data = pairDrift k) {H : ℝ}
  (hH : 19 / 2 ≤ H) (hξ : ∀ t ∈ Icc (0 : ℝ) H, ∀ c, |G.driver t.toNNReal c| ≤ 1 / 10 ^ 6)
include hG hξ

omit hG in
/-- An activity at a band's end time, from the band and the corridor. -/
theorem act_le_of_bands {S : PairBands} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) (hb : BandsAt G S t) (i : Fin 3) :
    mindActivity (G.state t) i ≤ (S.mh i : ℝ) + 2 * (1 / 10 ^ 6) := by
  have hn := abs_le.mp (G.activity_near_targetConv i (t1 := H) (ϖ := 1 / 10 ^ 6)
    (fun s hs ↦ hξ s hs _) t ht)
  linarith [(hb.1 i).2, hn.2]

omit hG in
theorem act_ge_of_bands {S : PairBands} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) (hb : BandsAt G S t) (i : Fin 3) :
    (S.ml i : ℝ) - 2 * (1 / 10 ^ 6) ≤ mindActivity (G.state t) i := by
  have hn := abs_le.mp (G.activity_near_targetConv i (t1 := H) (ϖ := 1 / 10 ^ 6)
    (fun s hs ↦ hξ s hs _) t ht)
  linarith [(hb.1 i).1, hn.1]

include hH

/-- Both bits arrived: the bands at `19/2`. -/
theorem base_both_bands (hq : BandsAt G Son (13 / 2))
    (hu : ∀ s ∈ Ico (13 / 2 : ℝ) (19 / 2), ∀ i, G.input s i = pairQuery 1 1 i) :
    BandsAt G Sboth3 (19 / 2) := by
  have hξ' : ∀ t ∈ Icc (0 : ℝ) (19 / 2), ∀ c, |G.driver t.toNNReal c| ≤ 1 / 10 ^ 6 :=
    fun t ht c ↦ hξ t ⟨ht.1, ht.2.trans hH⟩ c
  have a2 : ((Q2both.a : ℚ) : ℝ) = 13 / 2 := by norm_num [Q2both]
  have b2 : ((Q2both.b : ℚ) : ℝ) = 15 / 2 := by norm_num [Q2both]
  have a3 : ((Q3both.a : ℚ) : ℝ) = 15 / 2 := by norm_num [Q3both]
  have b3 : ((Q3both.b : ℚ) : ℝ) = 19 / 2 := by norm_num [Q3both]
  have r2 := phase_sound G hG Son Q2both check_Q2both (by rw [b2]; norm_num) hξ'
    (by rw [a2, b2, show (-4 : ℝ) * (15 / 2 - 13 / 2) = -4 by norm_num]; exact exp_e4)
    (fun s hs i ↦ by
      rw [a2, b2] at hs
      rw [hu s ⟨hs.1, by linarith [hs.2]⟩ i]
      fin_cases i <;> norm_num [Q2both, v3, uC, pairQuery])
    (by rw [a2]; exact hq)
  have r3 := phase_sound G hG Sboth2 Q3both check_Q3both b3.le hξ'
    (by rw [a3, b3, show (-4 : ℝ) * (19 / 2 - 15 / 2) = -8 by norm_num]; exact exp_e8)
    (fun s hs i ↦ by
      rw [a3, b3] at hs
      rw [hu s ⟨by linarith [hs.1], hs.2⟩ i]
      fin_cases i <;> norm_num [Q3both, v3, uC, pairQuery])
    (bands_time (b2.trans a3.symm) r2.1)
  exact bands_time b3 r3.1

/-- Both bits arrived: the answer content is below `3/20000` at `19/2`. -/
theorem base_both_hi (hq : BandsAt G Son (13 / 2))
    (hu : ∀ s ∈ Ico (13 / 2 : ℝ) (19 / 2), ∀ i, G.input s i = pairQuery 1 1 i) :
    mindActivity (G.state (19 / 2)) 2 < 3 / 20000 := by
  have hb := base_both_bands G hG hH hξ hq hu
  have h := act_le_of_bands G hξ ⟨by norm_num, hH⟩ hb 2
  have hr : (Sboth3.mh 2 : ℝ) + 2 * (1 / 10 ^ 6) < 3 / 20000 := by
    have h1 := (Rat.cast_lt (K := ℝ)).mpr read_both_hi_q
    push_cast [pw_cast] at h1
    linarith
  linarith

omit hH in
/-- With every input ended at `19/2`, both bits' answer has decayed below `10⁻⁵` by `23/2`. -/
theorem base_decay (hH' : 23 / 2 ≤ H) (hb : BandsAt G Sboth3 (19 / 2))
    (hu : ∀ s ∈ Ico (19 / 2 : ℝ) (23 / 2), ∀ i, G.input s i = 0) :
    mindActivity (G.state (23 / 2)) 2 < 1 / 100000 := by
  have a1 : ((Dk1.a : ℚ) : ℝ) = 19 / 2 := by norm_num [Dk1]
  have b1 : ((Dk1.b : ℚ) : ℝ) = 21 / 2 := by norm_num [Dk1]
  have a2 : ((Dk2.a : ℚ) : ℝ) = 21 / 2 := by norm_num [Dk2]
  have b2 : ((Dk2.b : ℚ) : ℝ) = 23 / 2 := by norm_num [Dk2]
  have r1 := phase_sound G hG Sboth3 Dk1 check_Dk1 (by rw [b1]; linarith) hξ
    (by rw [a1, b1, show (-4 : ℝ) * (21 / 2 - 19 / 2) = -4 by norm_num]; exact exp_e4)
    (fun s hs i ↦ by
      rw [a1, b1] at hs
      rw [hu s ⟨hs.1, by linarith [hs.2]⟩ i]
      fin_cases i <;> norm_num [Dk1, v3])
    (by rw [a1]; exact hb)
  have r2 := phase_sound G hG Sdk1 Dk2 check_Dk2 (by rw [b2]; exact hH') hξ
    (by rw [a2, b2, show (-4 : ℝ) * (23 / 2 - 21 / 2) = -4 by norm_num]; exact exp_e4)
    (fun s hs i ↦ by
      rw [a2, b2] at hs
      rw [hu s ⟨by linarith [hs.1], hs.2⟩ i]
      fin_cases i <;> norm_num [Dk2, v3])
    (bands_time (b1.trans a2.symm) r1.1)
  have h := act_le_of_bands G hξ ⟨by norm_num, hH'⟩ (bands_time b2 r2.1) 2
  have hr : ((PairPhase.next Sdk1 Dk2).mh 2 : ℝ) + 2 * (1 / 10 ^ 6) < 1 / 100000 := by
    have h1 := (Rat.cast_lt (K := ℝ)).mpr read_decay_q
    push_cast [pw_cast] at h1
    linarith
  linarith

end run

end
end MindFormal.A705SharedDescriptions
