import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirBaseRun

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.29.38: every content of a base mind located at `19/2`. Three query chains with tighter link
boxes on the unreturned rows: own bit only, the partner's bit only, neither. The own content is at
least `3/20000` exactly when the own bit is one, the returned content exactly when the partner's bit
is one; every other content is below `10⁻⁵`, except the answer content when both bits are one. -/

namespace MindFormal.A705SharedDescriptions.PairChain

def R2own : PairPhase := ⟨13 / 2, 15 / 2, v3 uC 0 0, v3 uC 0 0, v3 (400 / 10000) m1 m1,
  v3 (482 / 10000) (6 / 10000) (2 / 10000), r3 0 0 (205 / 100000),
  r3 (90 / 10000) (26 / 10000) (26 / 10000), e4l, e4h⟩
def R3own : PairPhase := ⟨15 / 2, 19 / 2, v3 uC 0 0, v3 uC 0 0, v3 (444 / 10000) m1 m1,
  v3 (482 / 10000) (6 / 10000) (2 / 10000), r3 0 0 (205 / 100000),
  r3 (140 / 10000) (26 / 10000) (26 / 10000), e8l, e8h⟩
def R2ret : PairPhase := ⟨13 / 2, 15 / 2, v3 0 uC 0, v3 0 uC 0, fun _ ↦ m1,
  v3 (6 / 10000) (482 / 10000) (2 / 10000), r3 0 0 (205 / 100000),
  r3 (26 / 10000) (60 / 10000) (26 / 10000), e4l, e4h⟩
def R3ret : PairPhase := ⟨15 / 2, 19 / 2, v3 0 uC 0, v3 0 uC 0, fun _ ↦ m1,
  v3 (6 / 10000) (482 / 10000) (2 / 10000), r3 0 0 (205 / 100000),
  r3 (26 / 10000) (110 / 10000) (26 / 10000), e8l, e8h⟩
def R2none : PairPhase := ⟨13 / 2, 15 / 2, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ m1,
  v3 (6 / 10000) (6 / 10000) (2 / 10000), r3 0 0 (205 / 100000),
  r3 (90 / 10000) (60 / 10000) (26 / 10000), e4l, e4h⟩
def R3none : PairPhase := ⟨15 / 2, 19 / 2, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ m1,
  v3 (6 / 10000) (6 / 10000) (2 / 10000), r3 0 0 (205 / 100000),
  r3 (140 / 10000) (110 / 10000) (26 / 10000), e8l, e8h⟩

def Town2 : PairBands := PairPhase.next Son R2own
def Tret2 : PairBands := PairPhase.next Soff R2ret
def Tnone2 : PairBands := PairPhase.next Soff R2none

theorem check_R2own : PairPhase.Check Son R2own := by decide +kernel
theorem check_R3own : PairPhase.Check Town2 R3own := by decide +kernel
theorem check_R2ret : PairPhase.Check Soff R2ret := by decide +kernel
theorem check_R3ret : PairPhase.Check Tret2 R3ret := by decide +kernel
theorem check_R2none : PairPhase.Check Soff R2none := by decide +kernel
theorem check_R3none : PairPhase.Check Tnone2 R3none := by decide +kernel

/-- The kernel-decided awareness margins at `19/2`. -/
theorem aw_both_q : 3 / 20000 ≤ Sboth3.ml 0 - 2 * PairPhase.pw ∧ 3 / 20000 ≤ Sboth3.ml 1 - 2 * PairPhase.pw := by
  decide +kernel
theorem aw_own_q : 3 / 20000 ≤ (PairPhase.next Town2 R3own).ml 0 - 2 * PairPhase.pw ∧
    (PairPhase.next Town2 R3own).mh 1 + 2 * PairPhase.pw < 1 / 100000 := by decide +kernel
theorem aw_ret_q : (PairPhase.next Tret2 R3ret).mh 0 + 2 * PairPhase.pw < 1 / 100000 ∧
    3 / 20000 ≤ (PairPhase.next Tret2 R3ret).ml 1 - 2 * PairPhase.pw := by decide +kernel
theorem aw_none_q : (PairPhase.next Tnone2 R3none).mh 0 + 2 * PairPhase.pw < 1 / 100000 ∧
    (PairPhase.next Tnone2 R3none).mh 1 + 2 * PairPhase.pw < 1 / 100000 := by decide +kernel

end MindFormal.A705SharedDescriptions.PairChain

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set MeasureTheory CountableContinuationRepair PairChain
open scoped NNReal

section run
variable {k : Bool} (G : SharpPath 3 2 Unit Unit) (hG : G.data = pairDrift k) {H : ℝ}
  (hH : 19 / 2 ≤ H) (hξ : ∀ t ∈ Icc (0 : ℝ) H, ∀ c, |G.driver t.toNNReal c| ≤ 1 / 10 ^ 6)
include hG hH hξ

/-- Both bits arrived: the own and returned contents are at least `3/20000` at `19/2`. -/
theorem aware_both (hq : BandsAt G Son (13 / 2))
    (hu : ∀ s ∈ Ico (13 / 2 : ℝ) (19 / 2), ∀ i, G.input s i = pairQuery 1 1 i) :
    3 / 20000 ≤ mindActivity (G.state (19 / 2)) 0 ∧ 3 / 20000 ≤ mindActivity (G.state (19 / 2)) 1 := by
  have hb := base_both_bands G hG hH hξ hq hu
  have h0 := act_ge_of_bands G hξ ⟨by norm_num, hH⟩ hb 0
  have h1 := act_ge_of_bands G hξ ⟨by norm_num, hH⟩ hb 1
  have hm0 := (Rat.cast_le (K := ℝ)).mpr aw_both_q.1
  have hm1 := (Rat.cast_le (K := ℝ)).mpr aw_both_q.2
  push_cast [pw_cast] at hm0 hm1
  constructor <;> linarith

/-- Own bit one, no return: the own content is at least `3/20000` at `19/2`, the returned content
below `10⁻⁵`. -/
theorem aware_own (hq : BandsAt G Son (13 / 2))
    (hu : ∀ s ∈ Ico (13 / 2 : ℝ) (19 / 2), ∀ i, G.input s i = pairQuery 1 0 i) :
    3 / 20000 ≤ mindActivity (G.state (19 / 2)) 0 ∧ mindActivity (G.state (19 / 2)) 1 < 1 / 100000 := by
  have hξ' : ∀ t ∈ Icc (0 : ℝ) (19 / 2), ∀ c, |G.driver t.toNNReal c| ≤ 1 / 10 ^ 6 :=
    fun t ht c ↦ hξ t ⟨ht.1, ht.2.trans hH⟩ c
  have a2 : ((R2own.a : ℚ) : ℝ) = 13 / 2 := by norm_num [R2own]
  have b2 : ((R2own.b : ℚ) : ℝ) = 15 / 2 := by norm_num [R2own]
  have a3 : ((R3own.a : ℚ) : ℝ) = 15 / 2 := by norm_num [R3own]
  have b3 : ((R3own.b : ℚ) : ℝ) = 19 / 2 := by norm_num [R3own]
  have r2 := phase_sound G hG Son R2own check_R2own (by rw [b2]; norm_num) hξ'
    (by rw [a2, b2, show (-4 : ℝ) * (15 / 2 - 13 / 2) = -4 by norm_num]; exact exp_e4)
    (fun s hs i ↦ by
      rw [a2, b2] at hs
      rw [hu s ⟨hs.1, by linarith [hs.2]⟩ i]
      fin_cases i <;> norm_num [R2own, v3, uC, pairQuery])
    (by rw [a2]; exact hq)
  have r3 := phase_sound G hG Town2 R3own check_R3own b3.le hξ'
    (by rw [a3, b3, show (-4 : ℝ) * (19 / 2 - 15 / 2) = -8 by norm_num]; exact exp_e8)
    (fun s hs i ↦ by
      rw [a3, b3] at hs
      rw [hu s ⟨by linarith [hs.1], hs.2⟩ i]
      fin_cases i <;> norm_num [R3own, v3, uC, pairQuery])
    (bands_time (b2.trans a3.symm) r2.1)
  have hb := bands_time b3 r3.1
  have h0 := act_ge_of_bands G hξ ⟨by norm_num, hH⟩ hb 0
  have h1 := act_le_of_bands G hξ ⟨by norm_num, hH⟩ hb 1
  have hm0 := (Rat.cast_le (K := ℝ)).mpr aw_own_q.1
  have hm1 := (Rat.cast_lt (K := ℝ)).mpr aw_own_q.2
  push_cast [pw_cast] at hm0 hm1
  constructor <;> linarith

/-- Own bit zero, the partner's bit returned: the own content is below `10⁻⁵` at `19/2`, the
returned content at least `3/20000`. -/
theorem aware_ret (hq : BandsAt G Soff (13 / 2))
    (hu : ∀ s ∈ Ico (13 / 2 : ℝ) (19 / 2), ∀ i, G.input s i = pairQuery 0 1 i) :
    mindActivity (G.state (19 / 2)) 0 < 1 / 100000 ∧ 3 / 20000 ≤ mindActivity (G.state (19 / 2)) 1 := by
  have hξ' : ∀ t ∈ Icc (0 : ℝ) (19 / 2), ∀ c, |G.driver t.toNNReal c| ≤ 1 / 10 ^ 6 :=
    fun t ht c ↦ hξ t ⟨ht.1, ht.2.trans hH⟩ c
  have a2 : ((R2ret.a : ℚ) : ℝ) = 13 / 2 := by norm_num [R2ret]
  have b2 : ((R2ret.b : ℚ) : ℝ) = 15 / 2 := by norm_num [R2ret]
  have a3 : ((R3ret.a : ℚ) : ℝ) = 15 / 2 := by norm_num [R3ret]
  have b3 : ((R3ret.b : ℚ) : ℝ) = 19 / 2 := by norm_num [R3ret]
  have r2 := phase_sound G hG Soff R2ret check_R2ret (by rw [b2]; norm_num) hξ'
    (by rw [a2, b2, show (-4 : ℝ) * (15 / 2 - 13 / 2) = -4 by norm_num]; exact exp_e4)
    (fun s hs i ↦ by
      rw [a2, b2] at hs
      rw [hu s ⟨hs.1, by linarith [hs.2]⟩ i]
      fin_cases i <;> norm_num [R2ret, v3, uC, pairQuery])
    (by rw [a2]; exact hq)
  have r3 := phase_sound G hG Tret2 R3ret check_R3ret b3.le hξ'
    (by rw [a3, b3, show (-4 : ℝ) * (19 / 2 - 15 / 2) = -8 by norm_num]; exact exp_e8)
    (fun s hs i ↦ by
      rw [a3, b3] at hs
      rw [hu s ⟨by linarith [hs.1], hs.2⟩ i]
      fin_cases i <;> norm_num [R3ret, v3, uC, pairQuery])
    (bands_time (b2.trans a3.symm) r2.1)
  have hb := bands_time b3 r3.1
  have h0 := act_le_of_bands G hξ ⟨by norm_num, hH⟩ hb 0
  have h1 := act_ge_of_bands G hξ ⟨by norm_num, hH⟩ hb 1
  have hm0 := (Rat.cast_lt (K := ℝ)).mpr aw_ret_q.1
  have hm1 := (Rat.cast_le (K := ℝ)).mpr aw_ret_q.2
  push_cast [pw_cast] at hm0 hm1
  constructor <;> linarith

/-- Neither bit: the own and returned contents are below `10⁻⁵` at `19/2`. -/
theorem aware_none (hq : BandsAt G Soff (13 / 2))
    (hu : ∀ s ∈ Ico (13 / 2 : ℝ) (19 / 2), ∀ i, G.input s i = 0) :
    mindActivity (G.state (19 / 2)) 0 < 1 / 100000 ∧ mindActivity (G.state (19 / 2)) 1 < 1 / 100000 := by
  have hξ' : ∀ t ∈ Icc (0 : ℝ) (19 / 2), ∀ c, |G.driver t.toNNReal c| ≤ 1 / 10 ^ 6 :=
    fun t ht c ↦ hξ t ⟨ht.1, ht.2.trans hH⟩ c
  have a2 : ((R2none.a : ℚ) : ℝ) = 13 / 2 := by norm_num [R2none]
  have b2 : ((R2none.b : ℚ) : ℝ) = 15 / 2 := by norm_num [R2none]
  have a3 : ((R3none.a : ℚ) : ℝ) = 15 / 2 := by norm_num [R3none]
  have b3 : ((R3none.b : ℚ) : ℝ) = 19 / 2 := by norm_num [R3none]
  have r2 := phase_sound G hG Soff R2none check_R2none (by rw [b2]; norm_num) hξ'
    (by rw [a2, b2, show (-4 : ℝ) * (15 / 2 - 13 / 2) = -4 by norm_num]; exact exp_e4)
    (fun s hs i ↦ by
      rw [a2, b2] at hs
      rw [hu s ⟨hs.1, by linarith [hs.2]⟩ i]
      norm_num [R2none])
    (by rw [a2]; exact hq)
  have r3 := phase_sound G hG Tnone2 R3none check_R3none b3.le hξ'
    (by rw [a3, b3, show (-4 : ℝ) * (19 / 2 - 15 / 2) = -8 by norm_num]; exact exp_e8)
    (fun s hs i ↦ by
      rw [a3, b3] at hs
      rw [hu s ⟨by linarith [hs.1], hs.2⟩ i]
      norm_num [R3none])
    (bands_time (b2.trans a3.symm) r2.1)
  have hb := bands_time b3 r3.1
  have h0 := act_le_of_bands G hξ ⟨by norm_num, hH⟩ hb 0
  have h1 := act_le_of_bands G hξ ⟨by norm_num, hH⟩ hb 1
  have hm0 := (Rat.cast_lt (K := ℝ)).mpr aw_none_q.1
  have hm1 := (Rat.cast_lt (K := ℝ)).mpr aw_none_q.2
  push_cast [pw_cast] at hm0 hm1
  constructor <;> linarith

end run

end
end MindFormal.A705SharedDescriptions
