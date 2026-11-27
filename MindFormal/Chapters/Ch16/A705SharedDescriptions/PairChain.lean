import MindFormal.Chapters.Ch16.A705SharedDescriptions.PairSound

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.29 part 6: the calendar of the acquired two-bit stream as checked phases. Training
`[0,4)` at input `1/40` on all three contents (in two phases), a blank `[4, 11/2)` (in two
phases), then the query: the own cue `1/20` on content `0` from `11/2` when the own bit is one,
and from `13/2` the partner's returned act `1/20` on content `1`. The query has three cases:
own bit one with a returned act ("both"), own bit one without ("own"), and own bit zero with
any returned input on content `1` ("off"). The kernel decides every phase's closure. -/

namespace MindFormal.A705SharedDescriptions.PairChain

/-- Three rationals as a function of the content. -/
def v3 (a b c : ℚ) (i : Fin 3) : ℚ := if i.val = 0 then a else if i.val = 1 then b else c

/-- Link bounds by row. -/
def r3 (a b c : ℚ) (i _ : Fin 3) : ℚ := v3 a b c i

/-- The prepared entering activity and trace: the training fixed point with no links. -/
def xStart : ℚ := 1 / 43 - 13 / 100000

/-- The entering bands: activities and traces at the prepared level, links at zero. -/
def S0 : PairBands := ⟨fun _ ↦ xStart, fun _ ↦ xStart, fun _ ↦ xStart, fun _ ↦ xStart,
  fun _ _ ↦ 0, fun _ _ ↦ 0⟩

/-- Rational bounds on `e^{-1}`, `e^{-2}`, `e^{-4}`, `e^{-8}`. -/
def e1l : ℚ := 3678794 / 10 ^ 7
def e1h : ℚ := 3678795 / 10 ^ 7
def e2l : ℚ := 1353352 / 10 ^ 7
def e2h : ℚ := 1353353 / 10 ^ 7
def e4l : ℚ := 183156 / 10 ^ 7
def e4h : ℚ := 183157 / 10 ^ 7
def e8l : ℚ := 335462 / 10 ^ 9
def e8h : ℚ := 335463 / 10 ^ 9

def uT : ℚ := 1 / 40
def uC : ℚ := 1 / 20
def m1 : ℚ := -1 / 1000

def P1 : PairPhase := ⟨0, 2, fun _ ↦ uT, fun _ ↦ uT, fun _ ↦ 230 / 10000, fun _ ↦ 235 / 10000,
  fun _ _ ↦ -3 / 10 ^ 6, fun _ _ ↦ 13 / 10000, e8l, e8h⟩
def P2 : PairPhase := ⟨2, 4, fun _ ↦ uT, fun _ ↦ uT, fun _ ↦ 230 / 10000, fun _ ↦ 235 / 10000,
  fun _ _ ↦ 10 / 10000, fun _ _ ↦ 24 / 10000, e8l, e8h⟩
def B1 : PairPhase := ⟨4, 9 / 2, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ m1, fun _ ↦ 235 / 10000,
  fun _ _ ↦ 20 / 10000, fun _ _ ↦ 26 / 10000, e2l, e2h⟩
def B2 : PairPhase := ⟨9 / 2, 11 / 2, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ m1, fun _ ↦ 90 / 10000,
  fun _ _ ↦ 20 / 10000, fun _ _ ↦ 26 / 10000, e4l, e4h⟩
def Q1on : PairPhase := ⟨11 / 2, 13 / 2, v3 uC 0 0, v3 uC 0 0, fun _ ↦ m1,
  v3 (482 / 10000) (6 / 10000) (2 / 10000), r3 0 0 (205 / 100000),
  r3 (60 / 10000) (40 / 10000) (26 / 10000), e4l, e4h⟩
def Q1off : PairPhase := ⟨11 / 2, 13 / 2, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ m1,
  v3 (6 / 10000) (6 / 10000) (2 / 10000), r3 0 0 (205 / 100000),
  r3 (60 / 10000) (40 / 10000) (26 / 10000), e4l, e4h⟩
def Q2both : PairPhase := ⟨13 / 2, 15 / 2, v3 uC uC 0, v3 uC uC 0, v3 (400 / 10000) m1 m1,
  v3 (482 / 10000) (482 / 10000) (2 / 10000), r3 0 0 (205 / 100000),
  r3 (90 / 10000) (60 / 10000) (26 / 10000), e4l, e4h⟩
def Q2own : PairPhase := ⟨13 / 2, 15 / 2, v3 uC 0 0, v3 uC 0 0, v3 (400 / 10000) m1 m1,
  v3 (482 / 10000) (6 / 10000) (2 / 10000), r3 0 0 (205 / 100000),
  r3 (90 / 10000) (60 / 10000) (26 / 10000), e4l, e4h⟩
def Q2off : PairPhase := ⟨13 / 2, 15 / 2, fun _ ↦ 0, v3 0 uC 0, fun _ ↦ m1,
  v3 (6 / 10000) (482 / 10000) (2 / 10000), r3 0 0 (205 / 100000),
  r3 (90 / 10000) (60 / 10000) (26 / 10000), e4l, e4h⟩
def Q3both : PairPhase := ⟨15 / 2, 19 / 2, v3 uC uC 0, v3 uC uC 0, v3 (444 / 10000) (444 / 10000) m1,
  v3 (482 / 10000) (482 / 10000) (2 / 10000), r3 0 0 (205 / 100000),
  r3 (140 / 10000) (110 / 10000) (26 / 10000), e8l, e8h⟩
def Q3own : PairPhase := ⟨15 / 2, 19 / 2, v3 uC 0 0, v3 uC 0 0, v3 (444 / 10000) m1 m1,
  v3 (482 / 10000) (6 / 10000) (2 / 10000), r3 0 0 (205 / 100000),
  r3 (140 / 10000) (110 / 10000) (26 / 10000), e8l, e8h⟩
def Q3off : PairPhase := ⟨15 / 2, 19 / 2, fun _ ↦ 0, v3 0 uC 0, fun _ ↦ m1,
  v3 (6 / 10000) (482 / 10000) (2 / 10000), r3 0 0 (205 / 100000),
  r3 (140 / 10000) (110 / 10000) (26 / 10000), e8l, e8h⟩

def S1 : PairBands := PairPhase.next S0 P1
def S2 : PairBands := PairPhase.next S1 P2
def S3 : PairBands := PairPhase.next S2 B1
def Sq : PairBands := PairPhase.next S3 B2
def Son : PairBands := PairPhase.next Sq Q1on
def Soff : PairBands := PairPhase.next Sq Q1off
def Sboth2 : PairBands := PairPhase.next Son Q2both
def Sown2 : PairBands := PairPhase.next Son Q2own
def Soff2 : PairBands := PairPhase.next Soff Q2off

theorem check_P1 : PairPhase.Check S0 P1 := by decide +kernel
theorem check_P2 : PairPhase.Check S1 P2 := by decide +kernel
theorem check_B1 : PairPhase.Check S2 B1 := by decide +kernel
theorem check_B2 : PairPhase.Check S3 B2 := by decide +kernel
theorem check_Q1on : PairPhase.Check Sq Q1on := by decide +kernel
theorem check_Q1off : PairPhase.Check Sq Q1off := by decide +kernel
theorem check_Q2both : PairPhase.Check Son Q2both := by decide +kernel
theorem check_Q2own : PairPhase.Check Son Q2own := by decide +kernel
theorem check_Q2off : PairPhase.Check Soff Q2off := by decide +kernel
theorem check_Q3both : PairPhase.Check Sboth2 Q3both := by decide +kernel
theorem check_Q3own : PairPhase.Check Sown2 Q3own := by decide +kernel
theorem check_Q3off : PairPhase.Check Soff2 Q3off := by decide +kernel

end MindFormal.A705SharedDescriptions.PairChain
