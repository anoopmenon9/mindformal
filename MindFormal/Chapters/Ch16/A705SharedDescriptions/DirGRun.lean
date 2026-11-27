import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirGChain
import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirBaseRun

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.29.38: a gain-family chain record and its run on a mind's sharp path: the training chain
with its value sums, the blank and query at the crude gain range, the race margins of the first act
and the bands at the read. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set MeasureTheory CountableContinuationRepair PairChain
open scoped NNReal

/-- The values' start bands: all zero. -/
def YB0 : YBand := ⟨0, 0, fun _ ↦ 0, fun _ ↦ 0⟩

/-- The first step's start, `-1` for no step. -/
def TChain.headA : List TStep → ℚ
  | [] => -1
  | st :: _ => st.P.a

/-- A gain-family chain: training steps, blank, both query starts and the three query cases. -/
structure GChain where
  K : GConst
  train : List TStep
  Strain : PairBands
  S3 : PairBands
  Sq : PairBands
  Son : PairBands
  Soff : PairBands
  PB1 : PairPhase
  PB2 : PairPhase
  Pon : PairPhase
  Poff : PairPhase
  P2b : PairPhase
  S2b : PairBands
  P3b : PairPhase
  S3b : PairBands
  P2o : PairPhase
  S2o : PairBands
  P3o : PairPhase
  S3o : PairBands
  P2f : PairPhase
  S2f : PairBands
  P3f : PairPhase
  S3f : PairBands

/-- A checked crude-gain phase with its time, input band, exponential bounds and rounded exit. -/
def CrudeOK (K : GConst) (S : PairBands) (P : PairPhase) (a b : ℚ) (ul uh : Fin 3 → ℚ) (el eh : ℚ)
    (S' : PairBands) : Prop :=
  P.a = a ∧ P.b = b ∧ (∀ i, P.ul i = ul i ∧ P.uh i = uh i) ∧ P.el = el ∧ P.eh = eh ∧
  PairPhase.GCheck S P K.gF (K.gF + 2 * K.gW * K.gC) ∧
  BandsSub (PairPhase.gnext S P K.gF (K.gF + 2 * K.gW * K.gC)) S'

instance (K : GConst) (S : PairBands) (P : PairPhase) (a b : ℚ) (ul uh : Fin 3 → ℚ) (el eh : ℚ)
    (S' : PairBands) : Decidable (CrudeOK K S P a b ul uh el eh S') := by unfold CrudeOK; infer_instance

/-- All of a chain's closures, decided by the kernel. -/
def GChainOK (C : GChain) : Prop :=
  TChain C.K S0 YB0 YB0 C.train ∧ TChain.headA C.train = 0 ∧
  TChain.lastB 0 C.train = 4 ∧ BandsSub (TChain.last S0 YB0 YB0 C.train).1 C.Strain ∧
  (∀ st ∈ C.train, 0 ≤ st.P.a ∧ st.P.b ≤ 4 ∧ ∀ i, st.P.Xh i < 7 / 200) ∧
  CrudeOK C.K C.Strain C.PB1 4 (9 / 2) (fun _ ↦ 0) (fun _ ↦ 0) e2l e2h C.S3 ∧
  CrudeOK C.K C.S3 C.PB2 (9 / 2) (11 / 2) (fun _ ↦ 0) (fun _ ↦ 0) e4l e4h C.Sq ∧
  (∀ i, C.PB1.Xh i < 7 / 200 ∧ C.PB2.Xh i < 7 / 200) ∧
  CrudeOK C.K C.Sq C.Pon (11 / 2) (13 / 2) (v3 uC 0 0) (v3 uC 0 0) e4l e4h C.Son ∧
  CrudeOK C.K C.Sq C.Poff (11 / 2) (13 / 2) (fun _ ↦ 0) (fun _ ↦ 0) e4l e4h C.Soff ∧
  CrudeOK C.K C.Son C.P2b (13 / 2) (15 / 2) (v3 uC uC 0) (v3 uC uC 0) e4l e4h C.S2b ∧
  CrudeOK C.K C.S2b C.P3b (15 / 2) (19 / 2) (v3 uC uC 0) (v3 uC uC 0) e8l e8h C.S3b ∧
  CrudeOK C.K C.Son C.P2o (13 / 2) (15 / 2) (v3 uC 0 0) (v3 uC 0 0) e4l e4h C.S2o ∧
  CrudeOK C.K C.S2o C.P3o (15 / 2) (19 / 2) (v3 uC 0 0) (v3 uC 0 0) e8l e8h C.S3o ∧
  CrudeOK C.K C.Soff C.P2f (13 / 2) (15 / 2) (fun _ ↦ 0) (v3 0 uC 0) e4l e4h C.S2f ∧
  CrudeOK C.K C.S2f C.P3f (15 / 2) (19 / 2) (fun _ ↦ 0) (v3 0 uC 0) e8l e8h C.S3f ∧
  C.Pon.Xh 1 < 7 / 200 ∧ C.Pon.Xh 2 < 7 / 200 ∧ (∀ i, C.Poff.Xh i < 7 / 200) ∧
  PairPhase.Th C.Pon 0 - e1l * (PairPhase.Th C.Pon 0 - C.Sq.mh 0) + 2 * PairPhase.pw < 7 / 200 ∧
  C.Sq.mh 0 ≤ PairPhase.Th C.Pon 0 ∧
  7 / 200 ≤ PairPhase.Tl C.Pon 0 - e2h * (PairPhase.Tl C.Pon 0 - C.Sq.ml 0) - 2 * PairPhase.pw ∧
  C.Sq.ml 0 ≤ PairPhase.Tl C.Pon 0

instance (C : GChain) : Decidable (GChainOK C) := by unfold GChainOK; infer_instance

/-- Consecutive steps from `a` to their end cover every time between. -/
theorem tchain_cover (K : GConst) : ∀ (L : List TStep) (S : PairBands) (E0 E1 : YBand) (a : ℚ),
    TChain K S E0 E1 L → (match L with | [] => True | st :: _ => st.P.a = a) →
    ∀ t ∈ Icc (a : ℝ) (TChain.lastB a L), (t = a) ∨ ∃ st ∈ L, t ∈ Icc (st.P.a : ℝ) st.P.b
  | [], _, _, _, a, _, _, t, ht => Or.inl (le_antisymm ht.2 ht.1)
  | st :: rest, S, E0, E1, a, hc, ha, t, ht => by
      obtain ⟨-, hcons, hrest⟩ := hc
      have ha' : st.P.a = a := ha
      by_cases htb : t ≤ st.P.b
      · exact Or.inr ⟨st, List.mem_cons_self, ⟨by rw [ha']; exact ht.1, htb⟩⟩
      · have hrec := tchain_cover K rest st.Sr st.E0 st.E1 st.P.b hrest
          (by cases rest with | nil => trivial | cons st' _ => exact hcons) t
          ⟨(not_le.mp htb).le, ht.2⟩
        rcases hrec with h | ⟨st', hm, h⟩
        · exact absurd (le_of_eq h) htb
        · exact Or.inr ⟨st', List.mem_cons_of_mem _ hm, h⟩

end
end MindFormal.A705SharedDescriptions
