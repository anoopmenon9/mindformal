import MindFormal.Chapters.Ch16.A705SharedDescriptions.PairSound
import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirSpec

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.29.38: a checked phase for any drift with the pair's activity, drive, presence and binding,
and a write gain bounded on the phase by `[Ml, Mh]`. The bounds of `PairPhase` with `1` and
`1002/1000` replaced by the phase's gain bounds; only activity and link innovations are bounded. -/

namespace MindFormal.A705SharedDescriptions
open Set MeasureTheory CountableContinuationRepair
open scoped NNReal

/-- The drift has the pair's activity law, drive, residue, presence and binding fraction. -/
structure PairLike (d : MindDriftData (Fin 3) 2 Unit Unit) : Prop where
  nu : d.activity.ν = 4
  sigma : d.activity.σ = 1
  g : d.activity.g = 13 / 100000
  psi : ∀ z, d.transform.ψ z = max z 0
  beta : d.β = 1 / 2
  drive : ∀ u q v, d.drive u q v = u + q / 10 ^ 8
  residue : ∀ r, d.residue r = 0
  presence : ∀ r, d.presence r = r ()

theorem pairLike_dir (P : DirParams) (k : Bool) (h : (dirData P k).Admissible) :
    PairLike ((dirData P k).drift h) :=
  ⟨dir_nu P k h, dir_sigma P k h, dir_g P k h, dir_psi P k h, dir_beta P k h, dir_drive P k h,
    dir_residue P k h, dir_presence P k h⟩

theorem pairLike_pair (k : Bool) : PairLike (pairDrift k) :=
  ⟨pair_nu k, pair_sigma k, pair_g k, pair_psi k, pair_beta k, pair_drive k, pair_residue k,
    pair_presence k⟩

namespace PairPhase

variable (S : PairBands) (P : PairPhase) (Ml Mh : ℚ)

def GFl (i j : Fin 3) : ℚ := min (Ml * Bl S P i j) (Mh * Bl S P i j)
def GFh (i j : Fin 3) : ℚ := max (Ml * Bh S P i j) (Mh * Bh S P i j)

/-- The phase's closure at gain bounds `[Ml, Mh]`. -/
def GCheck : Prop :=
  0 ≤ P.a ∧ P.a ≤ P.b ∧ 0 < Ml ∧ Ml ≤ Mh ∧
  (∀ i, P.Xl i < min (S.ml i) (Tl P i) - 2 * pw ∧ max (S.mh i) (Th P i) + 2 * pw < P.Xh i) ∧
  (∀ i j, P.Wl i j < S.wl i j + min 0 (GFl S P Ml Mh i j * (P.b - P.a)) - pw ∧
    S.wh i j + max 0 (GFh S P Ml Mh i j * (P.b - P.a)) + pw < P.Wh i j)

instance : Decidable (GCheck S P Ml Mh) := by unfold GCheck; infer_instance

/-- The carried bands at the phase's end at gain bounds `[Ml, Mh]`. -/
def gnext : PairBands where
  ml i := min (P.el * S.ml i + (1 - P.el) * Tl P i) (P.eh * S.ml i + (1 - P.eh) * Tl P i)
  mh i := max (P.el * S.mh i + (1 - P.el) * Th P i) (P.eh * S.mh i + (1 - P.eh) * Th P i)
  rl := Rl S P
  rh := Rh S P
  wl i j := S.wl i j + GFl S P Ml Mh i j * (P.b - P.a)
  wh i j := S.wh i j + GFh S P Ml Mh i j * (P.b - P.a)

theorem gcheck_of_check (h : Check S P) : GCheck S P 1 MQ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, by norm_num, by norm_num [MQ], h3, fun i j ↦ ?_⟩
  simpa [GFl, GFh, Fl, Fh, one_mul] using h4 i j

theorem gnext_of_next : gnext S P 1 MQ = next S P := by
  simp [gnext, next, GFl, GFh, Fl, Fh, one_mul]

end PairPhase

noncomputable section

/-- On a state in the phase's box, with the received input in its band, any binary focus and the
gain in `[Ml, Mh]`, every target and every link drift of a pair-like mind lies in the bands. -/
theorem like_box_bands {d : MindDriftData (Fin 3) 2 Unit Unit} (hd : PairLike d) (S : PairBands)
    (P : PairPhase) (Ml Mh : ℚ) (hM0 : 0 < Ml)
    (s : MindState (Fin 3) 2 Unit Unit) (u q : Fin 3 → ℝ)
    (hx : ∀ i, ((PairPhase.X0 P i : ℚ) : ℝ) ≤ mindActivity s i ∧ mindActivity s i ≤ (P.Xh i : ℝ))
    (hW : ∀ i j, (P.Wl i j : ℝ) ≤ mindRelation s i j ∧ mindRelation s i j ≤ P.Wh i j)
    (hr : ∀ j, ((PairPhase.Rl S P j : ℚ) : ℝ) ≤ mindTrace s j () ∧
      mindTrace s j () ≤ (PairPhase.Rh S P j : ℝ))
    (hr0 : ∀ j, 0 ≤ mindTrace s j ())
    (hu : ∀ i, (P.ul i : ℝ) ≤ u i ∧ u i ≤ P.uh i) (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ))
    (hg : (Ml : ℝ) ≤ d.gain (fun a b ↦ |assembledResidual d u s a b|) ∧
      d.gain (fun a b ↦ |assembledResidual d u s a b|) ≤ Mh) :
    (∀ i, ((PairPhase.Tl P i : ℚ) : ℝ) ≤ normalizedTarget d.activity.σ
        d.activity.g (assembledInputs d u q s) i ∧
      normalizedTarget d.activity.σ d.activity.g
        (assembledInputs d u q s) i ≤ (PairPhase.Th P i : ℝ)) ∧
    (∀ i j, ((PairPhase.GFl S P Ml Mh i j : ℚ) : ℝ) ≤ assembledDrift d u q s (.inl (i, j)) ∧
      assembledDrift d u q s (.inl (i, j)) ≤ (PairPhase.GFh S P Ml Mh i j : ℝ)) := by
  have hX0 (i : Fin 3) : (0 : ℝ) ≤ (PairPhase.X0 P i : ℝ) := by
    have : (0 : ℚ) ≤ PairPhase.X0 P i := le_max_right _ _
    exact_mod_cast this
  have hx0 (i : Fin 3) : 0 ≤ mindActivity s i := (hX0 i).trans (hx i).1
  have hD (i : Fin 3) : (P.ul i : ℝ) ≤ d.drive (u i) (q i) (mindValue s i) ∧
      d.drive (u i) (q i) (mindValue s i) ≤ (P.uh i : ℝ) + (PairPhase.dQ : ℝ) := by
    rw [hd.drive]
    have hdQ : (PairPhase.dQ : ℝ) = 1 / 10 ^ 8 := by norm_num [PairPhase.dQ]
    rw [hdQ]
    have hq' : q i = 0 ∨ q i = 1 := by simpa using hq i
    rcases hq' with h | h <;> rw [h] <;> constructor <;> linarith [(hu i).1, (hu i).2]
  have hP (i : Fin 3) : (PairPhase.Pl P i : ℝ) ≤ ∑ l, mindRelation s i l * mindActivity s l ∧
      ∑ l, mindRelation s i l * mindActivity s l ≤ (PairPhase.Ph P i : ℝ) := by
    rw [Fin.sum_univ_three]
    simp only [PairPhase.Pl, PairPhase.Ph, PairPhase.prodLo, PairPhase.prodHi, Rat.cast_add,
      Rat.cast_min, Rat.cast_max, Rat.cast_mul]
    have t (l : Fin 3) : min ((PairPhase.X0 P l : ℝ) * P.Wl i l) ((P.Xh l : ℝ) * P.Wl i l) ≤
        mindRelation s i l * mindActivity s l ∧ mindRelation s i l * mindActivity s l ≤
        max ((PairPhase.X0 P l : ℝ) * P.Wh i l) ((P.Xh l : ℝ) * P.Wh i l) := by
      have h1 := mul_lo_of (hx0 l) (hx l).1 (hx l).2 (hW i l).1
      have h2 := mul_hi_of (hx0 l) (hx l).1 (hx l).2 (hW i l).2
      rw [mul_comm (mindActivity s l)] at h1 h2
      exact ⟨h1, h2⟩
    constructor <;> linarith [(t 0).1, (t 1).1, (t 2).1, (t 0).2, (t 1).2, (t 2).2]
  have hJ (i : Fin 3) : (PairPhase.pl P i : ℝ) ≤ assembledInputs d u q s i ∧
      assembledInputs d u q s i ≤ (PairPhase.ph P i : ℝ) := by
    unfold assembledInputs rawInput
    simp only [hd.psi, hd.residue, add_zero, PairPhase.pl, PairPhase.ph, Rat.cast_max,
      Rat.cast_add, Rat.cast_zero]
    constructor
    · exact max_le_max (by linarith [(hD i).1, (hP i).1]) le_rfl
    · exact max_le_max (by linarith [(hD i).2, (hP i).2]) le_rfl
  have hpl0 (i : Fin 3) : (0 : ℝ) ≤ (PairPhase.pl P i : ℝ) := by
    have : (0 : ℚ) ≤ PairPhase.pl P i := le_max_right _ _
    exact_mod_cast this
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · have h := target3_bounds (σ := d.activity.σ) (g := d.activity.g)
      (by rw [hd.sigma]; norm_num) (assembledInputs d u q s)
      (fun i ↦ (PairPhase.pl P i : ℝ)) (fun i ↦ (PairPhase.ph P i : ℝ)) hpl0 hJ i
    rw [hd.sigma, hd.g] at h ⊢
    have eT : ((PairPhase.Tl P i : ℚ) : ℝ) = max ((PairPhase.pl P i : ℝ) / (1 + PairPhase.pl P i +
        (PairPhase.ph P 0 + PairPhase.ph P 1 + PairPhase.ph P 2 - PairPhase.ph P i)) - 13 / 100000) 0 := by
      simp only [PairPhase.Tl, PairPhase.gQ]; push_cast; ring_nf
    have eH : ((PairPhase.Th P i : ℚ) : ℝ) = max ((PairPhase.ph P i : ℝ) / (1 + PairPhase.ph P i +
        (PairPhase.pl P 0 + PairPhase.pl P 1 + PairPhase.pl P 2 - PairPhase.pl P i)) - 13 / 100000) 0 := by
      simp only [PairPhase.Th, PairPhase.gQ]; push_cast; ring_nf
    rw [eT, eH]
    exact h
  · set M := d.gain (fun a b ↦ |assembledResidual d u s a b|) with hM
    have hdrift : assembledDrift d u q s (.inl (i, j)) =
        M * ((1 / 2) * (mindTrace s j () * (d.drive (u i) (q i) (mindValue s i) -
          ∑ l, mindRelation s i l * mindActivity s l)) +
          (1 / 2) * (mindActivity s i * (mindTrace s j () - mindRelation s i j))) := by
      simp only [assembledDrift, Sum.elim_inl]
      rw [hd.beta, hd.presence, hM]
      ring
    rw [hdrift]
    have hE1 : (PairPhase.El P i : ℝ) ≤ d.drive (u i) (q i) (mindValue s i) -
        ∑ l, mindRelation s i l * mindActivity s l := by
      simp only [PairPhase.El, Rat.cast_sub]; linarith [(hD i).1, (hP i).2]
    have hE2 : d.drive (u i) (q i) (mindValue s i) -
        ∑ l, mindRelation s i l * mindActivity s l ≤ (PairPhase.Eh P i : ℝ) := by
      simp only [PairPhase.Eh, Rat.cast_sub, Rat.cast_add]; linarith [(hD i).2, (hP i).1]
    have t1l := mul_lo_of (hr0 j) (hr j).1 (hr j).2 hE1
    have t1h := mul_hi_of (hr0 j) (hr j).1 (hr j).2 hE2
    have hG1 : ((PairPhase.Rl S P j : ℚ) : ℝ) - P.Wh i j ≤ mindTrace s j () - mindRelation s i j := by
      linarith [(hr j).1, (hW i j).2]
    have hG2 : mindTrace s j () - mindRelation s i j ≤ ((PairPhase.Rh S P j : ℚ) : ℝ) - P.Wl i j := by
      linarith [(hr j).2, (hW i j).1]
    have t2l := mul_lo_of (hx0 i) (hx i).1 (hx i).2 hG1
    have t2h := mul_hi_of (hx0 i) (hx i).1 (hx i).2 hG2
    have hBl : ((PairPhase.Bl S P i j : ℚ) : ℝ) ≤ (1 / 2) * (mindTrace s j () *
        (d.drive (u i) (q i) (mindValue s i) - ∑ l, mindRelation s i l * mindActivity s l)) +
        (1 / 2) * (mindActivity s i * (mindTrace s j () - mindRelation s i j)) := by
      simp only [PairPhase.Bl]; push_cast; linarith
    have hBh : (1 / 2) * (mindTrace s j () *
        (d.drive (u i) (q i) (mindValue s i) - ∑ l, mindRelation s i l * mindActivity s l)) +
        (1 / 2) * (mindActivity s i * (mindTrace s j () - mindRelation s i j)) ≤
        ((PairPhase.Bh S P i j : ℚ) : ℝ) := by
      simp only [PairPhase.Bh]; push_cast; linarith
    have hM0' : (0 : ℝ) ≤ M := (show (0 : ℝ) ≤ Ml by exact_mod_cast hM0.le).trans hg.1
    constructor
    · have := mul_lo_of hM0' hg.1 hg.2 hBl
      simp only [PairPhase.GFl, Rat.cast_min, Rat.cast_mul]
      exact this
    · have := mul_hi_of hM0' hg.1 hg.2 hBh
      simp only [PairPhase.GFh, Rat.cast_max, Rat.cast_mul]
      exact this

set_option maxHeartbeats 1000000 in
-- the soundness proof assembles many interval estimates in one elaboration
/-- A checked phase at gain bounds `[Ml, Mh]` is sound on the sharp path of a pair-like mind with
every activity and link innovation within `10⁻⁶` and the gain in `[Ml, Mh]` on the phase. -/
theorem like_phase_sound {d : MindDriftData (Fin 3) 2 Unit Unit} (hd : PairLike d)
    (G : SharpPath 3 2 Unit Unit) (hG : G.data = d) {H : ℝ}
    (S : PairBands) (P : PairPhase) (Ml Mh : ℚ) (hc : PairPhase.GCheck S P Ml Mh) (hbH : (P.b : ℝ) ≤ H)
    (hξx : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, |G.driver t.toNNReal (.inr (.inl i))| ≤ 1 / 10 ^ 6)
    (hξW : ∀ t ∈ Icc (0 : ℝ) H, ∀ i j, |G.driver t.toNNReal (.inl (i, j))| ≤ 1 / 10 ^ 6)
    (he : (P.el : ℝ) ≤ Real.exp (-4 * ((P.b : ℝ) - P.a)) ∧ Real.exp (-4 * ((P.b : ℝ) - P.a)) ≤ P.eh)
    (hu : ∀ s ∈ Ico (P.a : ℝ) P.b, ∀ i, (P.ul i : ℝ) ≤ G.input s i ∧ G.input s i ≤ P.uh i)
    (hg : ∀ s ∈ Ico (P.a : ℝ) P.b, (Ml : ℝ) ≤ d.gain (fun a b ↦ |assembledResidual d (G.input s) (G.state s) a b|) ∧
      d.gain (fun a b ↦ |assembledResidual d (G.input s) (G.state s) a b|) ≤ Mh)
    (hS : BandsAt G S P.a) :
    BandsAt G (PairPhase.gnext S P Ml Mh) P.b ∧
    (∀ t ∈ Icc (P.a : ℝ) P.b, ∀ i,
      (P.Xl i : ℝ) < mindActivity (G.state t) i ∧ mindActivity (G.state t) i < P.Xh i) ∧
    (∀ t ∈ Icc (P.a : ℝ) P.b, ∀ i j,
      (P.Wl i j : ℝ) < mindRelation (G.state t) i j ∧ mindRelation (G.state t) i j < P.Wh i j) ∧
    (∀ t ∈ Icc (P.a : ℝ) P.b, ∀ j,
      ((PairPhase.Rl S P j : ℚ) : ℝ) ≤ mindTrace (G.state t) j () ∧
        mindTrace (G.state t) j () ≤ (PairPhase.Rh S P j : ℝ)) ∧
    (∀ t ∈ Icc (P.a : ℝ) P.b, ∀ i,
      Real.exp (-4 * (t - P.a)) * S.ml i + (1 - Real.exp (-4 * (t - P.a))) * PairPhase.Tl P i ≤
        G.targetConv i t ∧
      G.targetConv i t ≤
        Real.exp (-4 * (t - P.a)) * S.mh i + (1 - Real.exp (-4 * (t - P.a))) * PairPhase.Th P i) := by
  obtain ⟨ha0, hab, hM0, hMM, hxc, hwc⟩ := hc
  have ha0' : (0 : ℝ) ≤ P.a := by exact_mod_cast ha0
  have hab' : (P.a : ℝ) ≤ P.b := by exact_mod_cast hab
  have hpw : ((PairPhase.pw : ℚ) : ℝ) = 1 / 10 ^ 6 := by norm_num [PairPhase.pw]
  have hxc' (i : Fin 3) : (P.Xl i : ℝ) < min (S.ml i : ℝ) (PairPhase.Tl P i) - 2 * (1 / 10 ^ 6) ∧
      max (S.mh i : ℝ) (PairPhase.Th P i) + 2 * (1 / 10 ^ 6) < P.Xh i := by
    rw [← hpw]; exact_mod_cast hxc i
  have hwc' (i j : Fin 3) : (P.Wl i j : ℝ) < S.wl i j + min 0 ((PairPhase.GFl S P Ml Mh i j : ℝ) * (P.b - P.a)) -
      1 / 10 ^ 6 ∧ (S.wh i j : ℝ) + max 0 ((PairPhase.GFh S P Ml Mh i j : ℝ) * (P.b - P.a)) + 1 / 10 ^ 6 <
      P.Wh i j := by
    rw [← hpw]; exact_mod_cast hwc i j
  have hν : G.data.activity.ν = 4 := by rw [hG]; exact hd.nu
  let Q : ℝ → Prop := fun s ↦
    (∀ i, (P.Xl i : ℝ) < mindActivity (G.state s) i ∧ mindActivity (G.state s) i < P.Xh i) ∧
    (∀ i j, (P.Wl i j : ℝ) < mindRelation (G.state s) i j ∧ mindRelation (G.state s) i j < P.Wh i j)
  have hxcont (i : Fin 3) : Continuous fun s ↦ mindActivity (G.state s) i :=
    (continuous_apply _).comp G.state.continuous
  have hWcont (i j : Fin 3) : Continuous fun s ↦ mindRelation (G.state s) i j :=
    (continuous_apply _).comp G.state.continuous
  have hQo : IsOpen {s | Q s} := by
    have h1 : IsOpen (⋂ i : Fin 3, {s | (P.Xl i : ℝ) < mindActivity (G.state s) i} ∩
        {s | mindActivity (G.state s) i < P.Xh i}) :=
      isOpen_iInter_of_finite fun i ↦
        (isOpen_lt continuous_const (hxcont i)).inter (isOpen_lt (hxcont i) continuous_const)
    have h2 : IsOpen (⋂ i : Fin 3, ⋂ j : Fin 3, {s | (P.Wl i j : ℝ) < mindRelation (G.state s) i j} ∩
        {s | mindRelation (G.state s) i j < P.Wh i j}) :=
      isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
        (isOpen_lt continuous_const (hWcont i j)).inter (isOpen_lt (hWcont i j) continuous_const)
    convert h1.inter h2 using 1
    ext s
    simp only [Q, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  have hQc : IsClosed {s | ¬ Q s} := by
    have := hQo.isClosed_compl
    rwa [Set.compl_ofPred] at this
  have htr : ∀ s ∈ Icc (P.a : ℝ) P.b, (∀ s' ∈ Icc (P.a : ℝ) s, Q s') → ∀ j,
      ((PairPhase.Rl S P j : ℚ) : ℝ) ≤ mindTrace (G.state s) j () ∧
        mindTrace (G.state s) j () ≤ (PairPhase.Rh S P j : ℝ) := by
    intro s hs hQ j
    constructor
    · apply trace_lower_of G ha0' hs.1 j ()
      · have : ((PairPhase.Rl S P j : ℚ) : ℝ) ≤ S.rl j := by
          simp only [PairPhase.Rl]; push_cast; exact min_le_left _ _
        exact this.trans (hS.2.2 j).1
      · intro s' hs'
        have hq := (hQ s' hs').1 j
        have hx0 := (G.physical s').1 j
        simp only [PairPhase.Rl, PairPhase.X0]; push_cast
        exact (min_le_right _ _).trans (max_le hq.1.le hx0)
    · apply trace_upper_of G ha0' hs.1 j ()
      · have : (S.rh j : ℝ) ≤ ((PairPhase.Rh S P j : ℚ) : ℝ) := by
          simp only [PairPhase.Rh]; push_cast; exact le_max_left _ _
        exact (hS.2.2 j).2.trans this
      · intro s' hs'
        have hq := (hQ s' hs').1 j
        simp only [PairPhase.Rh]; push_cast
        exact hq.2.le.trans (le_max_right _ _)
  have hband : ∀ s ∈ Ico (P.a : ℝ) P.b, (∀ s' ∈ Icc (P.a : ℝ) s, Q s') →
      (∀ i, (PairPhase.Tl P i : ℝ) ≤ G.target i s ∧ G.target i s ≤ PairPhase.Th P i) ∧
      (∀ i j, (PairPhase.GFl S P Ml Mh i j : ℝ) ≤
          assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j)) ∧
        assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j)) ≤
          PairPhase.GFh S P Ml Mh i j) := by
    intro s hs hQ
    have hQs := hQ s ⟨hs.1, le_rfl⟩
    have h := like_box_bands hd S P Ml Mh hM0 (G.state s) (G.input s) (G.pulse s)
      (fun i ↦ ⟨by simp only [PairPhase.X0]; push_cast; exact max_le (hQs.1 i).1.le ((G.physical s).1 i),
        (hQs.1 i).2.le⟩)
      (fun i j ↦ ⟨(hQs.2 i j).1.le, (hQs.2 i j).2.le⟩)
      (htr s ⟨hs.1, hs.2.le⟩ hQ) (fun j ↦ (G.physical s).2 j ()) (hu s hs) (G.pulse_mem s) (hg s hs)
    unfold SharpPath.target
    rw [hG]
    exact h
  have hkey : ∀ σ ∈ Icc (P.a : ℝ) P.b, (∀ s ∈ Ico (P.a : ℝ) σ, Q s) →
      (∀ i, Real.exp (-4 * (σ - P.a)) * S.ml i + (1 - Real.exp (-4 * (σ - P.a))) * PairPhase.Tl P i ≤
          G.targetConv i σ ∧
        G.targetConv i σ ≤
          Real.exp (-4 * (σ - P.a)) * S.mh i + (1 - Real.exp (-4 * (σ - P.a))) * PairPhase.Th P i) ∧
      (∀ i j, (S.wl i j : ℝ) + PairPhase.GFl S P Ml Mh i j * (σ - P.a) ≤
          mindRelation (G.state σ) i j - G.driver σ.toNNReal (.inl (i, j)) ∧
        mindRelation (G.state σ) i j - G.driver σ.toNNReal (.inl (i, j)) ≤
          (S.wh i j : ℝ) + PairPhase.GFh S P Ml Mh i j * (σ - P.a)) := by
    intro σ hσ hQ
    have hQ' : ∀ s ∈ Ico (P.a : ℝ) σ, ∀ s' ∈ Icc (P.a : ℝ) s, Q s' :=
      fun s hs s' hs' ↦ hQ s' ⟨hs'.1, hs'.2.trans_lt hs.2⟩
    have hσ0 : 0 ≤ σ := ha0'.trans hσ.1
    constructor
    · intro i
      have hTi := G.target_integrable i hσ0
      have hT1 : IntervalIntegrable (G.target i) volume 0 P.a :=
        hTi.mono_set (by rw [uIcc_of_le ha0', uIcc_of_le hσ0]; exact Icc_subset_Icc le_rfl hσ.1)
      have hT2 : IntervalIntegrable (G.target i) volume P.a (P.a + (σ - P.a)) := by
        rw [add_sub_cancel]
        exact hTi.mono_set (by rw [uIcc_of_le hσ.1, uIcc_of_le hσ0]; exact Icc_subset_Icc ha0' le_rfl)
      have hrest := A595Carried.expConv_restart (ν := G.data.activity.ν)
        (x := mindActivity (G.state 0) i) (G.target i) hT1 hT2
      rw [add_sub_cancel] at hrest
      have hint : IntervalIntegrable (fun w ↦ G.target i (P.a + w)) volume 0 (σ - P.a) := by
        have := hT2.comp_add_left (P.a : ℝ)
        simpa only [sub_self, add_sub_cancel_left] using this
      have hb := expConv_band (x₀ := G.targetConv i P.a) G.data.activity.ν_pos
        (sub_nonneg.mpr hσ.1) hint
        (fun w hw ↦ ((hband (P.a + w) ⟨by linarith [hw.1], by linarith [hw.2, hσ.2]⟩
          (hQ' _ ⟨by linarith [hw.1], by linarith [hw.2]⟩)).1 i).1)
        (fun w hw ↦ ((hband (P.a + w) ⟨by linarith [hw.1], by linarith [hw.2, hσ.2]⟩
          (hQ' _ ⟨by linarith [hw.1], by linarith [hw.2]⟩)).1 i).2)
      have hm := hS.1 i
      have hconv : G.targetConv i σ = expConv G.data.activity.ν (G.targetConv i P.a)
          (fun w ↦ G.target i (P.a + w)) (σ - P.a) := hrest
      rw [hconv]
      rw [hν] at hb ⊢
      have he0 : 0 ≤ Real.exp (-4 * (σ - P.a)) := (Real.exp_pos _).le
      constructor <;> nlinarith [hb.1, hb.2, hm.1, hm.2]
    · intro i j
      have hinc := G.increment (.inl (i, j)) rfl ha0' hσ.1
      have hint := G.drift_integrable (.inl (i, j)) ha0' hσ.1
      have hlo : (PairPhase.GFl S P Ml Mh i j : ℝ) * (σ - P.a) ≤ ∫ s in (P.a : ℝ)..σ,
          assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j)) := by
        have := intervalIntegral.integral_mono_on_of_le_Ioo hσ.1 intervalIntegrable_const hint
          (fun s hs ↦ ((hband s ⟨hs.1.le, hs.2.trans_le hσ.2⟩ (hQ' s ⟨hs.1.le, hs.2⟩)).2 i j).1)
        rw [intervalIntegral.integral_const, smul_eq_mul] at this
        linarith
      have hhi : ∫ s in (P.a : ℝ)..σ,
          assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j)) ≤
            (PairPhase.GFh S P Ml Mh i j : ℝ) * (σ - P.a) := by
        have := intervalIntegral.integral_mono_on_of_le_Ioo hσ.1 hint intervalIntegrable_const
          (fun s hs ↦ ((hband s ⟨hs.1.le, hs.2.trans_le hσ.2⟩ (hQ' s ⟨hs.1.le, hs.2⟩)).2 i j).2)
        rw [intervalIntegral.integral_const, smul_eq_mul] at this
        linarith
      have hw := hS.2.1 i j
      change G.state σ (.inl (i, j)) - G.state P.a (.inl (i, j)) = _ at hinc
      change (S.wl i j : ℝ) ≤ G.state P.a (.inl (i, j)) - G.driver (P.a : ℝ).toNNReal (.inl (i, j)) ∧
        G.state P.a (.inl (i, j)) - G.driver (P.a : ℝ).toNNReal (.inl (i, j)) ≤ S.wh i j at hw
      change (S.wl i j : ℝ) + _ ≤ G.state σ (.inl (i, j)) - G.driver σ.toNNReal (.inl (i, j)) ∧
        G.state σ (.inl (i, j)) - G.driver σ.toNNReal (.inl (i, j)) ≤ _
      constructor <;> linarith [hw.1, hw.2]
  have hQall : ∀ s ∈ Icc (P.a : ℝ) P.b, Q s := by
    apply bootstrap_Icc Q hQc
    intro σ hσ hbefore
    obtain ⟨hm, hw⟩ := hkey σ hσ hbefore
    have hσ0 : 0 ≤ σ := ha0'.trans hσ.1
    have hσH : σ ≤ H := hσ.2.trans hbH
    have he0 : 0 ≤ Real.exp (-4 * (σ - P.a)) := (Real.exp_pos _).le
    have he1 : Real.exp (-4 * (σ - P.a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hσ.1])
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
    · have hnear := G.activity_near_targetConv i (t1 := H) (ϖ := 1 / 10 ^ 6)
        (fun s hs ↦ hξx s hs i) σ ⟨hσ0, hσH⟩
      have hm' := hm i
      have hc' := hxc' i
      have hmin : min (S.ml i : ℝ) (PairPhase.Tl P i) ≤ Real.exp (-4 * (σ - P.a)) * S.ml i +
          (1 - Real.exp (-4 * (σ - P.a))) * PairPhase.Tl P i := by
        have h1 := min_le_left (S.ml i : ℝ) (PairPhase.Tl P i)
        have h2 := min_le_right (S.ml i : ℝ) (PairPhase.Tl P i)
        nlinarith
      have hmax : Real.exp (-4 * (σ - P.a)) * S.mh i + (1 - Real.exp (-4 * (σ - P.a))) *
          PairPhase.Th P i ≤ max (S.mh i : ℝ) (PairPhase.Th P i) := by
        have h1 := le_max_left (S.mh i : ℝ) (PairPhase.Th P i)
        have h2 := le_max_right (S.mh i : ℝ) (PairPhase.Th P i)
        nlinarith
      rw [abs_le] at hnear
      constructor <;> linarith [hm'.1, hm'.2, hnear.1, hnear.2, hc'.1, hc'.2]
    · have hw' := hw i j
      have hc' := hwc' i j
      have hξij := hξW σ ⟨hσ0, hσH⟩ i j
      rw [abs_le] at hξij
      have hFl : min 0 ((PairPhase.GFl S P Ml Mh i j : ℝ) * (P.b - P.a)) ≤
          (PairPhase.GFl S P Ml Mh i j : ℝ) * (σ - P.a) := by
        rcases le_total 0 (PairPhase.GFl S P Ml Mh i j : ℝ) with h | h
        · exact (min_le_left _ _).trans (mul_nonneg h (by linarith [hσ.1]))
        · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (by linarith [hσ.2]) h)
      have hFh : (PairPhase.GFh S P Ml Mh i j : ℝ) * (σ - P.a) ≤
          max 0 ((PairPhase.GFh S P Ml Mh i j : ℝ) * (P.b - P.a)) := by
        rcases le_total 0 (PairPhase.GFh S P Ml Mh i j : ℝ) with h | h
        · exact (mul_le_mul_of_nonneg_left (by linarith [hσ.2]) h).trans (le_max_right _ _)
        · have : (PairPhase.GFh S P Ml Mh i j : ℝ) * (σ - P.a) ≤ 0 := by nlinarith [hσ.1]
          exact this.trans (le_max_left _ _)
      constructor <;> linarith [hw'.1, hw'.2, hξij.1, hξij.2, hc'.1, hc'.2]
  have hkeyall : ∀ t ∈ Icc (P.a : ℝ) P.b, _ := fun t ht ↦
    hkey t ht (fun s hs ↦ hQall s ⟨hs.1, hs.2.le.trans ht.2⟩)
  have hb : (P.b : ℝ) ∈ Icc (P.a : ℝ) P.b := ⟨hab', le_rfl⟩
  refine ⟨⟨fun i ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩, fun t ht i ↦ (hQall t ht).1 i,
    fun t ht i j ↦ (hQall t ht).2 i j, fun t ht j ↦ htr t ht (fun s hs ↦ hQall s ⟨hs.1, hs.2.trans ht.2⟩) j,
    fun t ht i ↦ (hkeyall t ht).1 i⟩
  · have h := (hkeyall P.b hb).1 i
    simp only [PairPhase.gnext]
    push_cast
    have hel := he.1
    have heh := he.2
    constructor
    · rcases le_total (S.ml i : ℝ) (PairPhase.Tl P i) with h' | h'
      · exact (min_le_right _ _).trans (by nlinarith [h.1])
      · exact (min_le_left _ _).trans (by nlinarith [h.1])
    · rcases le_total (S.mh i : ℝ) (PairPhase.Th P i) with h' | h'
      · exact (by nlinarith [h.2] : _ ≤ _).trans (le_max_left _ _)
      · exact (by nlinarith [h.2] : _ ≤ _).trans (le_max_right _ _)
  · have h := (hkeyall P.b hb).2 i j
    simp only [PairPhase.gnext]
    push_cast
    exact h
  · have h := htr P.b hb (fun s hs ↦ hQall s hs) i
    simp only [PairPhase.gnext]
    exact h

end
end MindFormal.A705SharedDescriptions
