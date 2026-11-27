import MindFormal.Chapters.Ch16.A705SharedDescriptions.PairMind
import MindFormal.Chapters.Ch16.A705SharedDescriptions.PairTools

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.29 part 6: one phase of a pair mind's run, checked by rational interval arithmetic.
A phase carries rational bands on each activity's convolution of its own actual target, each
trace and each link less its own innovation. With every innovation within `10⁻⁶`, the received
input in its band and any binary focus, the run stays in the phase's box (activities and links
strictly inside), every target and link drift stays in the bands the box gives, and the
carried quantities leave the phase in the computed bands. The rational check is decided by
the kernel; the soundness theorem is proved once on the actual sharp path. -/

namespace MindFormal.A705SharedDescriptions
open Set MeasureTheory CountableContinuationRepair
open scoped NNReal

/-- Rational bands on the carried quantities at a phase's entry. -/
structure PairBands where
  ml : Fin 3 → ℚ
  mh : Fin 3 → ℚ
  rl : Fin 3 → ℚ
  rh : Fin 3 → ℚ
  wl : Fin 3 → Fin 3 → ℚ
  wh : Fin 3 → Fin 3 → ℚ

/-- One phase: its interval, the band of its received input, its box, and rational bounds
on `e^{-4(b-a)}`. -/
structure PairPhase where
  a : ℚ
  b : ℚ
  ul : Fin 3 → ℚ
  uh : Fin 3 → ℚ
  Xl : Fin 3 → ℚ
  Xh : Fin 3 → ℚ
  Wl : Fin 3 → Fin 3 → ℚ
  Wh : Fin 3 → Fin 3 → ℚ
  el : ℚ
  eh : ℚ

namespace PairPhase

/-- The pair's threshold, focus weight, gain ceiling and innovation allowance. -/
def gQ : ℚ := 13 / 100000
def dQ : ℚ := 1 / 10 ^ 8
def MQ : ℚ := 1002 / 1000
def pw : ℚ := 1 / 10 ^ 6

variable (S : PairBands) (P : PairPhase)

def X0 (i : Fin 3) : ℚ := max (P.Xl i) 0
def Rl (j : Fin 3) : ℚ := min (S.rl j) (X0 P j)
def Rh (j : Fin 3) : ℚ := max (S.rh j) (P.Xh j)
def prodLo (w : ℚ) (l : Fin 3) : ℚ := min (X0 P l * w) (P.Xh l * w)
def prodHi (w : ℚ) (l : Fin 3) : ℚ := max (X0 P l * w) (P.Xh l * w)
def Pl (i : Fin 3) : ℚ := prodLo P (P.Wl i 0) 0 + prodLo P (P.Wl i 1) 1 + prodLo P (P.Wl i 2) 2
def Ph (i : Fin 3) : ℚ := prodHi P (P.Wh i 0) 0 + prodHi P (P.Wh i 1) 1 + prodHi P (P.Wh i 2) 2
def pl (i : Fin 3) : ℚ := max (P.ul i + Pl P i) 0
def ph (i : Fin 3) : ℚ := max (P.uh i + dQ + Ph P i) 0
def Tl (i : Fin 3) : ℚ :=
  max (pl P i / (1 + pl P i + (ph P 0 + ph P 1 + ph P 2 - ph P i)) - gQ) 0
def Th (i : Fin 3) : ℚ :=
  max (ph P i / (1 + ph P i + (pl P 0 + pl P 1 + pl P 2 - pl P i)) - gQ) 0
def El (i : Fin 3) : ℚ := P.ul i - Ph P i
def Eh (i : Fin 3) : ℚ := P.uh i + dQ - Pl P i
def Bl (i j : Fin 3) : ℚ := (min (Rl S P j * El P i) (Rh S P j * El P i) +
  min (X0 P i * (Rl S P j - P.Wh i j)) (P.Xh i * (Rl S P j - P.Wh i j))) / 2
def Bh (i j : Fin 3) : ℚ := (max (Rl S P j * Eh P i) (Rh S P j * Eh P i) +
  max (X0 P i * (Rh S P j - P.Wl i j)) (P.Xh i * (Rh S P j - P.Wl i j))) / 2
def Fl (i j : Fin 3) : ℚ := min (Bl S P i j) (MQ * Bl S P i j)
def Fh (i j : Fin 3) : ℚ := max (Bh S P i j) (MQ * Bh S P i j)

/-- The phase's closure: the box strictly contains every carried band widened by the
innovation allowance. -/
def Check : Prop :=
  0 ≤ P.a ∧ P.a ≤ P.b ∧
  (∀ i, P.Xl i < min (S.ml i) (Tl P i) - 2 * pw ∧ max (S.mh i) (Th P i) + 2 * pw < P.Xh i) ∧
  (∀ i j, P.Wl i j < S.wl i j + min 0 (Fl S P i j * (P.b - P.a)) - pw ∧
    S.wh i j + max 0 (Fh S P i j * (P.b - P.a)) + pw < P.Wh i j)

instance : Decidable (Check S P) := by unfold Check; infer_instance

/-- The carried bands at the phase's end. -/
def next : PairBands where
  ml i := min (P.el * S.ml i + (1 - P.el) * Tl P i) (P.eh * S.ml i + (1 - P.eh) * Tl P i)
  mh i := max (P.el * S.mh i + (1 - P.el) * Th P i) (P.eh * S.mh i + (1 - P.eh) * Th P i)
  rl := Rl S P
  rh := Rh S P
  wl i j := S.wl i j + Fl S P i j * (P.b - P.a)
  wh i j := S.wh i j + Fh S P i j * (P.b - P.a)

end PairPhase

noncomputable section

theorem mul_lo_of {r E rl rh e : ℝ} (hr0 : 0 ≤ r) (hrl : rl ≤ r) (hrh : r ≤ rh) (hE : e ≤ E) :
    min (rl * e) (rh * e) ≤ r * E := by
  have h1 : r * e ≤ r * E := mul_le_mul_of_nonneg_left hE hr0
  rcases le_total 0 e with he | he
  · exact (min_le_left _ _).trans ((mul_le_mul_of_nonneg_right hrl he).trans h1)
  · exact (min_le_right _ _).trans ((mul_le_mul_of_nonpos_right hrh he).trans h1)

theorem mul_hi_of {r E rl rh e : ℝ} (hr0 : 0 ≤ r) (hrl : rl ≤ r) (hrh : r ≤ rh) (hE : E ≤ e) :
    r * E ≤ max (rl * e) (rh * e) := by
  have h1 : r * E ≤ r * e := mul_le_mul_of_nonneg_left hE hr0
  rcases le_total 0 e with he | he
  · exact h1.trans ((mul_le_mul_of_nonneg_right hrh he).trans (le_max_right _ _))
  · exact h1.trans ((mul_le_mul_of_nonpos_right hrl he).trans (le_max_left _ _))

theorem share_le_of {a a' b b' : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') (hb : 0 < b') (hbb : b' ≤ b) :
    a / (a + b) ≤ a' / (a' + b') := by
  have hp : 0 < a + b := add_pos_of_nonneg_of_pos ha (hb.trans_le hbb)
  have hp' : 0 < a' + b' := add_pos_of_nonneg_of_pos (ha.trans haa) hb
  rw [div_le_div_iff₀ hp hp']
  nlinarith [mul_le_mul haa hbb hb.le (ha.trans haa)]

/-- The normalized target of three contents between the rectangle's share bounds. -/
theorem target3_bounds {σ g : ℝ} (hσ : 0 < σ) (J lo hi : Fin 3 → ℝ) (hlo : ∀ i, 0 ≤ lo i)
    (hJ : ∀ i, lo i ≤ J i ∧ J i ≤ hi i) (i : Fin 3) :
    max (lo i / (σ + lo i + (hi 0 + hi 1 + hi 2 - hi i)) - g) 0 ≤ normalizedTarget σ g J i ∧
      normalizedTarget σ g J i ≤ max (hi i / (σ + hi i + (lo 0 + lo 1 + lo 2 - lo i)) - g) 0 := by
  obtain ⟨a0, b0⟩ := hJ 0
  obtain ⟨a1, b1⟩ := hJ 1
  obtain ⟨a2, b2⟩ := hJ 2
  have l0 := hlo 0
  have l1 := hlo 1
  have l2 := hlo 2
  have hR : (lo 0 + lo 1 + lo 2 - lo i) ≤ (J 0 + J 1 + J 2 - J i) ∧
      (J 0 + J 1 + J 2 - J i) ≤ (hi 0 + hi 1 + hi 2 - hi i) ∧ 0 ≤ lo 0 + lo 1 + lo 2 - lo i := by
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    all_goals refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hJi := hJ i
  have hloi := hlo i
  have hpool : pool σ J = J i + (σ + (J 0 + J 1 + J 2 - J i)) := by
    unfold pool; rw [Fin.sum_univ_three]; ring
  unfold normalizedTarget
  rw [hpool]
  have e1 : σ + lo i + (hi 0 + hi 1 + hi 2 - hi i) = lo i + (σ + (hi 0 + hi 1 + hi 2 - hi i)) := by ring
  have e2 : σ + hi i + (lo 0 + lo 1 + lo 2 - lo i) = hi i + (σ + (lo 0 + lo 1 + lo 2 - lo i)) := by ring
  rw [e1, e2]
  constructor
  · apply max_le_max _ le_rfl
    apply sub_le_sub_right
    exact share_le_of hloi hJi.1 (by linarith [hR.2.2]) (by linarith [hR.2.1])
  · apply max_le_max _ le_rfl
    apply sub_le_sub_right
    exact share_le_of (hloi.trans hJi.1) hJi.2 (by linarith [hR.2.2]) (by linarith [hR.1])

/-- On a state in the phase's box, with the received input in its band and any binary focus,
every target and every link drift of a pair mind lies in the phase's rational bands. -/
theorem pair_box_bands (k : Bool) (S : PairBands) (P : PairPhase)
    (s : MindState (Fin 3) 2 Unit Unit) (u q : Fin 3 → ℝ)
    (hx : ∀ i, ((PairPhase.X0 P i : ℚ) : ℝ) ≤ mindActivity s i ∧ mindActivity s i ≤ (P.Xh i : ℝ))
    (hW : ∀ i j, (P.Wl i j : ℝ) ≤ mindRelation s i j ∧ mindRelation s i j ≤ P.Wh i j)
    (hr : ∀ j, ((PairPhase.Rl S P j : ℚ) : ℝ) ≤ mindTrace s j () ∧
      mindTrace s j () ≤ (PairPhase.Rh S P j : ℝ))
    (hr0 : ∀ j, 0 ≤ mindTrace s j ())
    (hu : ∀ i, (P.ul i : ℝ) ≤ u i ∧ u i ≤ P.uh i) (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) :
    (∀ i, ((PairPhase.Tl P i : ℚ) : ℝ) ≤ normalizedTarget (pairDrift k).activity.σ
        (pairDrift k).activity.g (assembledInputs (pairDrift k) u q s) i ∧
      normalizedTarget (pairDrift k).activity.σ (pairDrift k).activity.g
        (assembledInputs (pairDrift k) u q s) i ≤ (PairPhase.Th P i : ℝ)) ∧
    (∀ i j, ((PairPhase.Fl S P i j : ℚ) : ℝ) ≤ assembledDrift (pairDrift k) u q s (.inl (i, j)) ∧
      assembledDrift (pairDrift k) u q s (.inl (i, j)) ≤ (PairPhase.Fh S P i j : ℝ)) := by
  have hX0 (i : Fin 3) : (0 : ℝ) ≤ (PairPhase.X0 P i : ℝ) := by
    have : (0 : ℚ) ≤ PairPhase.X0 P i := le_max_right _ _
    exact_mod_cast this
  have hx0 (i : Fin 3) : 0 ≤ mindActivity s i := (hX0 i).trans (hx i).1
  -- drives
  have hD (i : Fin 3) : (P.ul i : ℝ) ≤ (pairDrift k).drive (u i) (q i) (mindValue s i) ∧
      (pairDrift k).drive (u i) (q i) (mindValue s i) ≤ (P.uh i : ℝ) + (PairPhase.dQ : ℝ) := by
    rw [pair_drive]
    have hd : (PairPhase.dQ : ℝ) = 1 / 10 ^ 8 := by norm_num [PairPhase.dQ]
    rw [hd]
    have hq' : q i = 0 ∨ q i = 1 := by simpa using hq i
    rcases hq' with h | h <;> rw [h] <;> constructor <;> linarith [(hu i).1, (hu i).2]
  -- predictions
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
  -- transformed inputs
  have hJ (i : Fin 3) : (PairPhase.pl P i : ℝ) ≤ assembledInputs (pairDrift k) u q s i ∧
      assembledInputs (pairDrift k) u q s i ≤ (PairPhase.ph P i : ℝ) := by
    unfold assembledInputs rawInput
    simp only [pair_psi, pair_residue, add_zero, PairPhase.pl, PairPhase.ph, Rat.cast_max,
      Rat.cast_add, Rat.cast_zero]
    constructor
    · exact max_le_max (by linarith [(hD i).1, (hP i).1]) le_rfl
    · exact max_le_max (by linarith [(hD i).2, (hP i).2]) le_rfl
  have hpl0 (i : Fin 3) : (0 : ℝ) ≤ (PairPhase.pl P i : ℝ) := by
    have : (0 : ℚ) ≤ PairPhase.pl P i := le_max_right _ _
    exact_mod_cast this
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · have h := target3_bounds (σ := (pairDrift k).activity.σ) (g := (pairDrift k).activity.g)
      (by rw [pair_sigma]; norm_num) (assembledInputs (pairDrift k) u q s)
      (fun i ↦ (PairPhase.pl P i : ℝ)) (fun i ↦ (PairPhase.ph P i : ℝ)) hpl0 hJ i
    rw [pair_sigma, pair_g] at h ⊢
    have eT : ((PairPhase.Tl P i : ℚ) : ℝ) = max ((PairPhase.pl P i : ℝ) / (1 + PairPhase.pl P i +
        (PairPhase.ph P 0 + PairPhase.ph P 1 + PairPhase.ph P 2 - PairPhase.ph P i)) - 13 / 100000) 0 := by
      simp only [PairPhase.Tl, PairPhase.gQ]; push_cast; ring_nf
    have eH : ((PairPhase.Th P i : ℚ) : ℝ) = max ((PairPhase.ph P i : ℝ) / (1 + PairPhase.ph P i +
        (PairPhase.pl P 0 + PairPhase.pl P 1 + PairPhase.pl P 2 - PairPhase.pl P i)) - 13 / 100000) 0 := by
      simp only [PairPhase.Th, PairPhase.gQ]; push_cast; ring_nf
    rw [eT, eH]
    exact h
  · -- the link writer
    have hg := pair_gain k (fun a b ↦ |assembledResidual (pairDrift k) u s a b|)
      (fun a b ↦ abs_nonneg _)
    set M := (pairDrift k).gain (fun a b ↦ |assembledResidual (pairDrift k) u s a b|) with hM
    have hdrift : assembledDrift (pairDrift k) u q s (.inl (i, j)) =
        M * ((1 / 2) * (mindTrace s j () * ((pairDrift k).drive (u i) (q i) (mindValue s i) -
          ∑ l, mindRelation s i l * mindActivity s l)) +
          (1 / 2) * (mindActivity s i * (mindTrace s j () - mindRelation s i j))) := by
      simp only [assembledDrift, Sum.elim_inl]
      rw [pair_beta, pair_presence, hM]
      ring
    rw [hdrift]
    have hE1 : (PairPhase.El P i : ℝ) ≤ (pairDrift k).drive (u i) (q i) (mindValue s i) -
        ∑ l, mindRelation s i l * mindActivity s l := by
      simp only [PairPhase.El, Rat.cast_sub]; linarith [(hD i).1, (hP i).2]
    have hE2 : (pairDrift k).drive (u i) (q i) (mindValue s i) -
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
        ((pairDrift k).drive (u i) (q i) (mindValue s i) - ∑ l, mindRelation s i l * mindActivity s l)) +
        (1 / 2) * (mindActivity s i * (mindTrace s j () - mindRelation s i j)) := by
      simp only [PairPhase.Bl]; push_cast; linarith
    have hBh : (1 / 2) * (mindTrace s j () *
        ((pairDrift k).drive (u i) (q i) (mindValue s i) - ∑ l, mindRelation s i l * mindActivity s l)) +
        (1 / 2) * (mindActivity s i * (mindTrace s j () - mindRelation s i j)) ≤
        ((PairPhase.Bh S P i j : ℚ) : ℝ) := by
      simp only [PairPhase.Bh]; push_cast; linarith
    have hM0 : (0 : ℝ) ≤ M := zero_le_one.trans hg.1
    have hMQ : (PairPhase.MQ : ℝ) = 1002 / 1000 := by norm_num [PairPhase.MQ]
    constructor
    · have := mul_lo_of hM0 hg.1 hg.2 hBl
      simp only [PairPhase.Fl, Rat.cast_min, Rat.cast_mul, hMQ]
      simpa only [one_mul] using this
    · have := mul_hi_of hM0 hg.1 hg.2 hBh
      simp only [PairPhase.Fh, Rat.cast_max, Rat.cast_mul, hMQ]
      simpa only [one_mul] using this

/-- The carried quantities of a sharp path at time `t` lie in the bands `S`. -/
def BandsAt (G : SharpPath 3 2 Unit Unit) (S : PairBands) (t : ℝ) : Prop :=
  (∀ i, (S.ml i : ℝ) ≤ G.targetConv i t ∧ G.targetConv i t ≤ S.mh i) ∧
  (∀ i j, (S.wl i j : ℝ) ≤ mindRelation (G.state t) i j - G.driver t.toNNReal (.inl (i, j)) ∧
    mindRelation (G.state t) i j - G.driver t.toNNReal (.inl (i, j)) ≤ S.wh i j) ∧
  (∀ i, (S.rl i : ℝ) ≤ mindTrace (G.state t) i () ∧ mindTrace (G.state t) i () ≤ S.rh i)

end
end MindFormal.A705SharedDescriptions
