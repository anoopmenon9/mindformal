import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirValue
import MindFormal.Chapters.Ch16.A705SharedDescriptions.PairRun

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.29.38: one training phase of the gain family. The phase's boxes are closed at the crude gain
range; both value kinds' sums then bound their surprises through the phase, the surprises bound
the write gain, and the links are carried at that tight gain. The training chain composes the
phases from the prepared start. -/

namespace MindFormal.A705SharedDescriptions
open Set MeasureTheory CountableContinuationRepair
open scoped NNReal

/-- The bounds of `|δ|` for `δ ∈ [lo, hi]`. -/
def absLo (lo hi : ℚ) : ℚ := if lo ≤ 0 ∧ 0 ≤ hi then 0 else min |lo| |hi|
def absHi (lo hi : ℚ) : ℚ := max |lo| |hi|

/-- Componentwise inclusion of bands. -/
def BandsSub (S S' : PairBands) : Prop :=
  (∀ i, S'.ml i ≤ S.ml i ∧ S.mh i ≤ S'.mh i ∧ S'.rl i ≤ S.rl i ∧ S.rh i ≤ S'.rh i) ∧
  (∀ i j, S'.wl i j ≤ S.wl i j ∧ S.wh i j ≤ S'.wh i j)

instance (S S' : PairBands) : Decidable (BandsSub S S') := by unfold BandsSub; infer_instance

/-- One training phase's data: its box, its tight gain, both rates' value-sum data and exits, and
the rounded exit bands. -/
structure TStep where
  P : PairPhase
  Ml : ℚ
  Mh : ℚ
  Y0 : YPhase
  Y1 : YPhase
  E0 : YBand
  E1 : YBand
  d0l : ℚ
  d0h : ℚ
  d1l : ℚ
  d1h : ℚ
  Sr : PairBands

/-- The gain family's constants: value horizon, rate scale, gain floor, weight, cap, value-noise
allowance. -/
structure GConst where
  tau : ℚ
  lam : ℚ
  gF : ℚ
  gW : ℚ
  gC : ℚ
  pv : ℚ

/-- A training phase's kernel-decided closure. -/
def TCheck (K : GConst) (S : PairBands) (Ein0 Ein1 : YBand) (st : TStep) : Prop :=
  st.P.b - st.P.a = 1 / 4 ∧ st.P.el = PairChain.e1l ∧ st.P.eh = PairChain.e1h ∧
  (∀ i, st.P.ul i = 1 / 40 ∧ st.P.uh i = 1 / 40) ∧
  PairPhase.GCheck S st.P K.gF (K.gF + 2 * K.gW * K.gC) ∧
  YPhase.Check S st.P K.tau K.lam (1 / 400) K.pv st.Y0 Ein0 st.E0 st.d0l st.d0h ∧
  YPhase.Check S st.P K.tau (2 * K.lam) (1 / 400) K.pv st.Y1 Ein1 st.E1 st.d1l st.d1h ∧
  0 < st.Ml ∧
  st.Ml ≤ K.gF + K.gW * (min (absLo st.d0l st.d0h) K.gC + min (absLo st.d1l st.d1h) K.gC) ∧
  K.gF + K.gW * (min (absHi st.d0l st.d0h) K.gC + min (absHi st.d1l st.d1h) K.gC) ≤ st.Mh ∧
  BandsSub (PairPhase.gnext S st.P st.Ml st.Mh) st.Sr

instance (K : GConst) (S : PairBands) (Ein0 Ein1 : YBand) (st : TStep) :
    Decidable (TCheck K S Ein0 Ein1 st) := by unfold TCheck; infer_instance

/-- A training chain's closure: consecutive checked phases. -/
def TChain (K : GConst) : PairBands → YBand → YBand → List TStep → Prop
  | _, _, _, [] => True
  | S, E0, E1, st :: rest => TCheck K S E0 E1 st ∧
      (match rest with
        | [] => True
        | st' :: _ => st'.P.a = st.P.b) ∧ TChain K st.Sr st.E0 st.E1 rest

instance (K : GConst) : ∀ S E0 E1 L, Decidable (TChain K S E0 E1 L)
  | _, _, _, [] => isTrue trivial
  | S, E0, E1, st :: rest => by
      unfold TChain
      have := (inferInstance : Decidable (TCheck K S E0 E1 st))
      have := (instDecidableTChain K st.Sr st.E0 st.E1 rest)
      cases rest <;> infer_instance

/-- The chain's end bands. -/
def TChain.last : PairBands → YBand → YBand → List TStep → PairBands × YBand × YBand
  | S, E0, E1, [] => (S, E0, E1)
  | _, _, _, st :: rest => TChain.last st.Sr st.E0 st.E1 rest

noncomputable section

theorem bandsAt_mono {G : SharpPath 3 2 Unit Unit} {S S' : PairBands} {t : ℝ} (h : BandsSub S S')
    (hb : BandsAt G S t) : BandsAt G S' t := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i j ↦ ⟨?_, ?_⟩, fun i ↦ ⟨?_, ?_⟩⟩
  · exact (show ((S'.ml i : ℚ) : ℝ) ≤ S.ml i by exact_mod_cast (h1 i).1).trans (hb.1 i).1
  · exact (hb.1 i).2.trans (by exact_mod_cast (h1 i).2.1)
  · exact (show ((S'.wl i j : ℚ) : ℝ) ≤ S.wl i j by exact_mod_cast (h2 i j).1).trans (hb.2.1 i j).1
  · exact (hb.2.1 i j).2.trans (by exact_mod_cast (h2 i j).2)
  · exact (show ((S'.rl i : ℚ) : ℝ) ≤ S.rl i by exact_mod_cast (h1 i).2.2.1).trans (hb.2.2 i).1
  · exact (hb.2.2 i).2.trans (by exact_mod_cast (h1 i).2.2.2)

/-- The gain of a mind of the family from its two surprise bands. -/
theorem gain_of_deltas (Pm : DirParams) (k : Bool) (h : (dirData Pm k).Admissible)
    (hC : 0 ≤ Pm.gC) (hW : 0 ≤ Pm.gW) (u : Fin 3 → ℝ) (s : MindState (Fin 3) 2 Unit Unit)
    {d0l d0h d1l d1h : ℚ}
    (h0 : (d0l : ℝ) ≤ assembledResidual ((dirData Pm k).drift h) u s () 0 ∧
      assembledResidual ((dirData Pm k).drift h) u s () 0 ≤ d0h)
    (h1 : (d1l : ℝ) ≤ assembledResidual ((dirData Pm k).drift h) u s () 1 ∧
      assembledResidual ((dirData Pm k).drift h) u s () 1 ≤ d1h) :
    ((Pm.gF + Pm.gW * (min (absLo d0l d0h) Pm.gC + min (absLo d1l d1h) Pm.gC) : ℚ) : ℝ) ≤
      ((dirData Pm k).drift h).gain (fun a b ↦ |assembledResidual ((dirData Pm k).drift h) u s a b|) ∧
    ((dirData Pm k).drift h).gain (fun a b ↦ |assembledResidual ((dirData Pm k).drift h) u s a b|) ≤
      ((Pm.gF + Pm.gW * (min (absHi d0l d0h) Pm.gC + min (absHi d1l d1h) Pm.gC) : ℚ) : ℝ) := by
  rw [dir_gain]
  have habs (lo hi : ℚ) (x : ℝ) (hx : (lo : ℝ) ≤ x ∧ x ≤ hi) :
      ((absLo lo hi : ℚ) : ℝ) ≤ |x| ∧ |x| ≤ ((absHi lo hi : ℚ) : ℝ) := by
    unfold absLo absHi
    push_cast
    constructor
    · split_ifs with hz
      · push_cast; exact abs_nonneg _
      · push Not at hz
        push_cast
        by_cases hl : lo ≤ 0
        · have hh := hz hl
          have hh' : (hi : ℝ) < 0 := by exact_mod_cast hh
          rw [abs_of_neg (by linarith [hx.2] : x < 0)]
          exact (min_le_right _ _).trans (by rw [abs_of_neg hh']; linarith [hx.2])
        · have hl' : (0 : ℝ) < lo := by exact_mod_cast not_le.mp hl
          rw [abs_of_pos (by linarith [hx.1] : 0 < x)]
          exact (min_le_left _ _).trans (by rw [abs_of_pos hl']; linarith [hx.1])
    · rcases le_total 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0]; exact (hx.2.trans (le_abs_self _)).trans (le_max_right _ _)
      · rw [abs_of_nonpos hx0]; exact (neg_le_neg hx.1 |>.trans (neg_le_abs _)).trans (le_max_left _ _)
  have a0 := habs _ _ _ h0
  have a1 := habs _ _ _ h1
  have hC' : (0 : ℝ) ≤ Pm.gC := by exact_mod_cast hC
  have hW' : (0 : ℝ) ≤ Pm.gW := by exact_mod_cast hW
  push_cast
  constructor
  · have := min_le_min_right (Pm.gC : ℝ) a0.1
    have := min_le_min_right (Pm.gC : ℝ) a1.1
    nlinarith
  · have := min_le_min_right (Pm.gC : ℝ) a0.2
    have := min_le_min_right (Pm.gC : ℝ) a1.2
    nlinarith

/-- With the boxes established on a phase, a tighter gain on it carries the links at that gain. -/
theorem like_links_tight {d : MindDriftData (Fin 3) 2 Unit Unit} (hd : PairLike d)
    (G : SharpPath 3 2 Unit Unit) (hG : G.data = d) (S : PairBands) (P : PairPhase) (Ml Mh : ℚ)
    (hM0 : 0 < Ml) (hab : (P.a : ℝ) ≤ P.b) (ha0 : (0 : ℝ) ≤ P.a)
    (hx : ∀ t ∈ Icc (P.a : ℝ) P.b, ∀ i, (P.Xl i : ℝ) < mindActivity (G.state t) i ∧ mindActivity (G.state t) i < P.Xh i)
    (hW : ∀ t ∈ Icc (P.a : ℝ) P.b, ∀ i j, (P.Wl i j : ℝ) < mindRelation (G.state t) i j ∧ mindRelation (G.state t) i j < P.Wh i j)
    (hr : ∀ t ∈ Icc (P.a : ℝ) P.b, ∀ j, ((PairPhase.Rl S P j : ℚ) : ℝ) ≤ mindTrace (G.state t) j () ∧
      mindTrace (G.state t) j () ≤ (PairPhase.Rh S P j : ℝ))
    (hu : ∀ s ∈ Ico (P.a : ℝ) P.b, ∀ i, (P.ul i : ℝ) ≤ G.input s i ∧ G.input s i ≤ P.uh i)
    (hg : ∀ s ∈ Ico (P.a : ℝ) P.b, (Ml : ℝ) ≤ d.gain (fun a b ↦ |assembledResidual d (G.input s) (G.state s) a b|) ∧
      d.gain (fun a b ↦ |assembledResidual d (G.input s) (G.state s) a b|) ≤ Mh)
    (hS : BandsAt G S P.a)
    (hconv : ∀ i, ((PairPhase.gnext S P Ml Mh).ml i : ℝ) ≤ G.targetConv i P.b ∧
      G.targetConv i P.b ≤ (PairPhase.gnext S P Ml Mh).mh i) :
    BandsAt G (PairPhase.gnext S P Ml Mh) P.b := by
  have hb : (P.b : ℝ) ∈ Icc (P.a : ℝ) P.b := ⟨hab, le_rfl⟩
  refine ⟨hconv, fun i j ↦ ?_, fun j ↦ hr P.b hb j⟩
  have hinc := G.increment (.inl (i, j)) rfl ha0 hab
  have hint := G.drift_integrable (.inl (i, j)) ha0 hab
  have hband : ∀ s ∈ Ioo (P.a : ℝ) P.b, (PairPhase.GFl S P Ml Mh i j : ℝ) ≤
      assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j)) ∧
      assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j)) ≤ PairPhase.GFh S P Ml Mh i j := by
    intro s hs
    have hs' : s ∈ Icc (P.a : ℝ) P.b := ⟨hs.1.le, hs.2.le⟩
    have h := like_box_bands hd S P Ml Mh hM0 (G.state s) (G.input s) (G.pulse s)
      (fun i ↦ ⟨by simp only [PairPhase.X0]; push_cast; exact max_le (hx s hs' i).1.le ((G.physical s).1 i),
        (hx s hs' i).2.le⟩)
      (fun i j ↦ ⟨(hW s hs' i j).1.le, (hW s hs' i j).2.le⟩)
      (hr s hs') (fun j ↦ (G.physical s).2 j ()) (hu s ⟨hs.1.le, hs.2⟩) (G.pulse_mem s)
      (hg s ⟨hs.1.le, hs.2⟩)
    rw [hG]; exact h.2 i j
  have hlo : (PairPhase.GFl S P Ml Mh i j : ℝ) * (P.b - P.a) ≤ ∫ s in (P.a : ℝ)..P.b,
      assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j)) := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo hab intervalIntegrable_const hint
      (fun s hs ↦ (hband s hs).1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have hhi : ∫ s in (P.a : ℝ)..P.b, assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j)) ≤
      (PairPhase.GFh S P Ml Mh i j : ℝ) * (P.b - P.a) := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo hab hint intervalIntegrable_const
      (fun s hs ↦ (hband s hs).2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have hw := hS.2.1 i j
  change G.state P.b (.inl (i, j)) - G.state P.a (.inl (i, j)) = _ at hinc
  change (S.wl i j : ℝ) ≤ G.state P.a (.inl (i, j)) - G.driver (P.a : ℝ).toNNReal (.inl (i, j)) ∧
    G.state P.a (.inl (i, j)) - G.driver (P.a : ℝ).toNNReal (.inl (i, j)) ≤ S.wh i j at hw
  simp only [PairPhase.gnext]
  push_cast
  change (S.wl i j : ℝ) + _ ≤ G.state P.b (.inl (i, j)) - G.driver (P.b : ℝ).toNNReal (.inl (i, j)) ∧
    G.state P.b (.inl (i, j)) - G.driver (P.b : ℝ).toNNReal (.inl (i, j)) ≤ _
  constructor <;> linarith [hw.1, hw.2]

end
end MindFormal.A705SharedDescriptions
