import MindFormal.Tools.RationalExpr
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
02.20: one piece of a certificate for a differential equation whose field is a vector of
expressions in the state and some parameters. On [0,h] the approximate path and the parameters are
polynomials with rational coefficients. The checker computes, by rational arithmetic only, a box
holding every state within r of the path and every parameter within η of its polynomial; each
field coordinate's Lipschitz constant on that box; and the defect at the M+1 points of a uniform
grid, with the change between neighbouring points bounded by the polynomials' slopes and
curvatures. Its soundness theorem gives the two hypotheses of the enclosure theorem on the piece:
the defect is at most ε at every time, and the field is K-Lipschitz on the tube of width r. No mind.
-/

namespace MindFormal
open Set

universe u

/-- 02.20: the largest value of f over a list, and at least zero. -/
def listMax {α : Type*} (L : List α) (f : α → ℚ) : ℚ := L.foldr (fun a acc ↦ max (f a) acc) 0

theorem le_listMax {α : Type*} {L : List α} {f : α → ℚ} {a : α} (ha : a ∈ L) :
    f a ≤ listMax L f := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    change f a ≤ max (f b) (listMax L f)
    rcases List.mem_cons.mp ha with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem listMax_nonneg {α : Type*} (L : List α) (f : α → ℚ) : 0 ≤ listMax L f := by
  induction L with
  | nil => exact le_rfl
  | cons b L ih => exact ih.trans (le_max_right _ _)

/-- 02.20: the data of one piece: its length h, the tube's width r, the parameters' tolerance η,
the claimed Lipschitz constant K and defect bound ε, the grid's number of cells M, and the path's
and parameters' polynomials in the time since the piece began. -/
structure PieceData (S P : Type u) where
  h : ℚ
  r : ℚ
  η : ℚ
  K : ℚ
  ε : ℚ
  M : ℕ
  path : S → List ℚ
  param : P → List ℚ

namespace PieceData

variable {S P : Type u} (d : PieceData S P)

/-- 02.20: how far a polynomial can move over [0,h]. -/
def travel (cs : List ℚ) : ℚ := pabs (pderiv cs) d.h * d.h

/-- 02.20: the box: each state variable within its path's travel plus r of the path's start, each
parameter within its travel plus η of its start. -/
def box : S ⊕ P → ℚ × ℚ
  | .inl v => (qeval (d.path v) 0 - (d.travel (d.path v) + d.r),
      qeval (d.path v) 0 + (d.travel (d.path v) + d.r))
  | .inr v => (qeval (d.param v) 0 - (d.travel (d.param v) + d.η),
      qeval (d.param v) 0 + (d.travel (d.param v) + d.η))

/-- 02.20: the variables' values at a rational time of the piece. -/
def env (x : ℚ) : S ⊕ P → ℚ :=
  Sum.elim (fun v ↦ qeval (d.path v) x) (fun v ↦ qeval (d.param v) x)

/-- 02.20: the defect of field coordinate c at a rational time: the path's derivative minus the
field at the path and the parameters. -/
def defect (F : S → RExpr (S ⊕ P)) (c : S) (x : ℚ) : ℚ :=
  qeval (pderiv (d.path c)) x - (F c).evalQ (d.env x)

/-- 02.20: a bound on every variable's speed over the piece. -/
def slope (Svars : List S) (Pvars : List P) : ℚ :=
  max (listMax Svars fun v ↦ pabs (pderiv (d.path v)) d.h)
    (listMax Pvars fun v ↦ pabs (pderiv (d.param v)) d.h)

/-- 02.20: a bound on every path coordinate's curvature over the piece. -/
def curve (Svars : List S) : ℚ := listMax Svars fun v ↦ pabs (pderiv (pderiv (d.path v))) d.h

/-- 02.20: THE PIECE CHECKER, by rational arithmetic only. Each field coordinate is defined on the
box with Lipschitz constant at most K; at each grid cell [x_j, x_{j+1}] the mean of the two end
defects plus half the cell's possible change, plus K·η for the parameters' tolerance, is at most
ε. -/
def check (Svars : List S) (Pvars : List P) (F : S → RExpr (S ⊕ P)) : Bool :=
  decide (0 < d.h) && decide (0 ≤ d.r) && decide (0 ≤ d.η) && decide (0 ≤ d.K) &&
    decide (0 ≤ d.ε) && decide (0 < d.M) &&
  Svars.all (fun c ↦ ((F c).bound d.box).ok && decide (((F c).bound d.box).lip ≤ d.K)) &&
  (List.range d.M).all (fun j ↦ Svars.all (fun c ↦
    decide ((|d.defect F c (j * (d.h / d.M))| + |d.defect F c ((j + 1) * (d.h / d.M))| +
      (d.curve Svars + d.K * d.slope Svars Pvars) * (d.h / d.M)) / 2 + d.K * d.η ≤ d.ε)))

/-- 02.20: the path read in the reals at local time x. -/
noncomputable def pathR (x : ℝ) : S → ℝ := fun v ↦ reval (d.path v) x

/-- 02.20: the path's derivative at local time x. -/
noncomputable def velR (x : ℝ) : S → ℝ := fun v ↦ reval (pderiv (d.path v)) x

/-- 02.20: the parameters' polynomials at local time x. -/
noncomputable def paramR (x : ℝ) : P → ℝ := fun v ↦ reval (d.param v) x

end PieceData

/-- 02.20: the field read in the reals, at parameters π and state z. -/
noncomputable def fieldR {S P : Type u} (F : S → RExpr (S ⊕ P)) (π : P → ℝ) (z : S → ℝ) :
    S → ℝ := fun c ↦ (F c).eval (Sum.elim z π)

namespace PieceData

variable {S P : Type u} (d : PieceData S P)

theorem reval_start (cs : List ℚ) : reval cs 0 = ((qeval cs 0 : ℚ) : ℝ) := by
  simpa using reval_cast cs 0

/-- 02.20: at every time of the piece, a state within r of the path and parameters within η of
theirs lie in the box. -/
theorem inBox {x : ℝ} (hx : x ∈ Icc (0 : ℝ) d.h) (z : S → ℝ) (π : P → ℝ)
    (hz : ∀ v, |z v - d.pathR x v| ≤ d.r) (hπ : ∀ v, |π v - d.paramR x v| ≤ d.η) :
    RExpr.InBox d.box (Sum.elim z π) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) d.h := ⟨le_rfl, hx.1.trans hx.2⟩
  have hh0 : (0 : ℚ) ≤ d.h := by exact_mod_cast (hx.1.trans hx.2 : (0 : ℝ) ≤ d.h)
  have hmove (cs : List ℚ) : |reval cs x - reval cs 0| ≤ (d.travel cs : ℝ) := by
    have h := reval_sub_le cs h0 hx
    rw [sub_zero, abs_of_nonneg hx.1] at h
    have hp : (0 : ℝ) ≤ pabs (pderiv cs) d.h := by exact_mod_cast pabs_nonneg _ hh0
    unfold travel; push_cast
    exact h.trans (mul_le_mul_of_nonneg_left hx.2 hp)
  intro v
  rcases v with v | v
  · have h1 := hz v
    have h2 := hmove (d.path v)
    rw [reval_start] at h2
    simp only [box, Sum.elim_inl]
    push_cast
    constructor <;> [skip; skip] <;>
      linarith [abs_le.mp h1, abs_le.mp h2, show d.pathR x v = reval (d.path v) x from rfl]
  · have h1 := hπ v
    have h2 := hmove (d.param v)
    rw [reval_start] at h2
    simp only [box, Sum.elim_inr]
    push_cast
    constructor <;>
      linarith [abs_le.mp h1, abs_le.mp h2, show d.paramR x v = reval (d.param v) x from rfl]

/-- 02.20: soundness of the piece checker. If it passes (with lists that name every state variable
and every parameter), then at every time x of the piece and for parameters π within η of their
polynomials: the path's defect against the field is at most ε, and the field is K-Lipschitz on the
tube of width r around the path. -/
theorem check_sound [Fintype S] {Svars : List S} {Pvars : List P} {F : S → RExpr (S ⊕ P)}
    (hS : ∀ v, v ∈ Svars) (hP : ∀ v, v ∈ Pvars) (hc : d.check Svars Pvars F = true) :
    (∀ x ∈ Icc (0 : ℝ) d.h, ∀ π : P → ℝ, (∀ v, |π v - d.paramR x v| ≤ d.η) →
      ‖d.velR x - fieldR F π (d.pathR x)‖ ≤ d.ε) ∧
    (∀ x ∈ Icc (0 : ℝ) d.h, ∀ π : P → ℝ, (∀ v, |π v - d.paramR x v| ≤ d.η) →
      LipschitzOnWith (Real.toNNReal d.K) (fieldR F π) {z | ‖z - d.pathR x‖ ≤ d.r}) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hh, hr⟩, hη⟩, hK⟩, hε⟩, hM⟩, hlip⟩, hgrid⟩ := hc
  have hhR : (0 : ℝ) < d.h := by exact_mod_cast hh
  have hrR : (0 : ℝ) ≤ d.r := by exact_mod_cast hr
  have hKR : (0 : ℝ) ≤ d.K := by exact_mod_cast hK
  -- each coordinate's enclosure
  have henc (c : S) := RExpr.bound_sound d.box (F c) (hlip c (hS c)).1
  have hlipK (c : S) : (((F c).bound d.box).lip : ℝ) ≤ d.K := by exact_mod_cast (hlip c (hS c)).2
  -- the slope and curvature bounds
  set sl := d.slope Svars Pvars with hsl
  set cu := d.curve Svars with hcu
  have hsl0 : (0 : ℝ) ≤ sl := by
    have := listMax_nonneg Svars fun v ↦ pabs (pderiv (d.path v)) d.h
    exact_mod_cast this.trans (le_max_left _ _)
  have hslS (v : S) : (pabs (pderiv (d.path v)) d.h : ℝ) ≤ sl := by
    exact_mod_cast (le_listMax (f := fun v ↦ pabs (pderiv (d.path v)) d.h) (hS v)).trans
      (le_max_left _ _)
  have hslP (v : P) : (pabs (pderiv (d.param v)) d.h : ℝ) ≤ sl := by
    exact_mod_cast (le_listMax (f := fun v ↦ pabs (pderiv (d.param v)) d.h) (hP v)).trans
      (le_max_right _ _)
  have hcuS (v : S) : (pabs (pderiv (pderiv (d.path v))) d.h : ℝ) ≤ cu := by
    exact_mod_cast le_listMax (f := fun v ↦ pabs (pderiv (pderiv (d.path v))) d.h) (hS v)
  -- the schedule's defect in the reals, and its change along the piece
  let G (c : S) (y : ℝ) : ℝ := d.velR y c - fieldR F (d.paramR y) (d.pathR y) c
  have hbox0 {y : ℝ} (hy : y ∈ Icc (0 : ℝ) d.h) :
      RExpr.InBox d.box (Sum.elim (d.pathR y) (d.paramR y)) :=
    d.inBox hy _ _ (fun v ↦ by simpa using hrR) (fun v ↦ by simpa using (by exact_mod_cast hη))
  have hGchange (c : S) {y w : ℝ} (hy : y ∈ Icc (0 : ℝ) d.h) (hw : w ∈ Icc (0 : ℝ) d.h) :
      |G c y - G c w| ≤ (cu + d.K * sl) * |y - w| := by
    have h1 : |d.velR y c - d.velR w c| ≤ cu * |y - w| :=
      (reval_sub_le (pderiv (d.path c)) hw hy).trans
        (mul_le_mul_of_nonneg_right (hcuS c) (abs_nonneg _))
    have hvar : ∀ v, |Sum.elim (d.pathR y) (d.paramR y) v - Sum.elim (d.pathR w) (d.paramR w) v| ≤
        sl * |y - w| := by
      intro v
      rcases v with v | v
      · exact (reval_sub_le (d.path v) hw hy).trans
          (mul_le_mul_of_nonneg_right (hslS v) (abs_nonneg _))
      · exact (reval_sub_le (d.param v) hw hy).trans
          (mul_le_mul_of_nonneg_right (hslP v) (abs_nonneg _))
    have h2 := (henc c).2 _ _ _ (hbox0 hy) (hbox0 hw) hvar
    have h3 : (((F c).bound d.box).lip : ℝ) * (sl * |y - w|) ≤ d.K * (sl * |y - w|) :=
      mul_le_mul_of_nonneg_right (hlipK c) (by positivity)
    change |(d.velR y c - (F c).eval (Sum.elim (d.pathR y) (d.paramR y))) -
      (d.velR w c - (F c).eval (Sum.elim (d.pathR w) (d.paramR w)))| ≤ _
    calc _ ≤ |d.velR y c - d.velR w c| + |(F c).eval (Sum.elim (d.pathR y) (d.paramR y)) -
          (F c).eval (Sum.elim (d.pathR w) (d.paramR w))| := by
          rw [show ∀ a b e f : ℝ, (a - e) - (b - f) = (a - b) - (e - f) from
            fun _ _ _ _ ↦ by ring]
          exact abs_sub _ _
      _ ≤ cu * |y - w| + d.K * (sl * |y - w|) := add_le_add h1 (h2.trans h3)
      _ = _ := by ring
  have henv (q : ℚ) : Sum.elim (d.pathR q) (d.paramR q) = fun v ↦ ((d.env q v : ℚ) : ℝ) := by
    funext v
    rcases v with v | v <;> simp [env, pathR, paramR, reval_cast]
  have hGgrid (c : S) (q : ℚ) : G c q = (d.defect F c q : ℝ) := by
    change reval (pderiv (d.path c)) q - (F c).eval (Sum.elim (d.pathR q) (d.paramR q)) = _
    rw [henv, reval_cast, defect, Rat.cast_sub, RExpr.evalQ_cast]
  refine ⟨fun x hx π hπ ↦ ?_, fun x hx π hπ ↦ ?_⟩
  · -- the grid cell holding x
    set step : ℚ := d.h / d.M with hstep
    have hMpos : (0 : ℚ) < d.M := by exact_mod_cast hM
    have hstep0 : (0 : ℝ) < step := by
      rw [hstep]; push_cast; exact div_pos hhR (by exact_mod_cast hM)
    have hMstep : ((d.M : ℚ) * step : ℝ) = d.h := by
      rw [hstep]; push_cast; field_simp
    obtain ⟨j, hjM, hj1, hj2⟩ :
        ∃ j : ℕ, j < d.M ∧ (j : ℝ) * step ≤ x ∧ x ≤ ((j : ℝ) + 1) * step := by
      by_cases hlt : ⌊x / step⌋₊ < d.M
      · refine ⟨⌊x / step⌋₊, hlt, ?_, ?_⟩
        · have := Nat.floor_le (div_nonneg hx.1 hstep0.le)
          rwa [le_div_iff₀ hstep0] at this
        · have := Nat.lt_floor_add_one (x / step)
          rw [div_lt_iff₀ hstep0] at this
          exact this.le
      · push Not at hlt
        refine ⟨d.M - 1, by omega, ?_, ?_⟩
        · have h1 : (d.M : ℝ) ≤ x / step :=
            (Nat.cast_le.mpr hlt).trans (Nat.floor_le (div_nonneg hx.1 hstep0.le))
          rw [le_div_iff₀ hstep0] at h1
          have h2 : ((d.M - 1 : ℕ) : ℝ) ≤ d.M := by exact_mod_cast Nat.sub_le _ _
          nlinarith
        · have : ((d.M - 1 : ℕ) : ℝ) + 1 = d.M := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [this, mul_comm]
          push_cast at hMstep
          linarith [hx.2, hMstep]
    have hxj : ((j : ℚ) * step : ℝ) ∈ Icc (0 : ℝ) d.h := by
      push_cast
      refine ⟨by positivity, ?_⟩
      have : (j : ℝ) ≤ d.M := by exact_mod_cast hjM.le
      push_cast at hMstep
      nlinarith
    have hxj1 : (((j : ℚ) + 1) * step : ℝ) ∈ Icc (0 : ℝ) d.h := by
      push_cast
      refine ⟨by positivity, ?_⟩
      have : (j : ℝ) + 1 ≤ d.M := by exact_mod_cast hjM
      push_cast at hMstep
      nlinarith
    have hnorm : ∀ c, |d.velR x c - fieldR F π (d.pathR x) c| ≤ d.ε := by
      intro c
      have hg := hgrid j hjM c (hS c)
      have hgR : ((|d.defect F c (j * step)| + |d.defect F c ((j + 1) * step)| +
          (cu + d.K * sl) * step) / 2 + d.K * d.η : ℚ) ≤ (d.ε : ℝ) := by exact_mod_cast hg
      push_cast at hgR
      rw [← hGgrid, ← hGgrid] at hgR
      push_cast at hgR
      have ha := hGchange c hx hxj
      have hb := hGchange c hx hxj1
      have hC : (0 : ℝ) ≤ cu + d.K * sl := by
        have : (0 : ℝ) ≤ cu := by
          have := listMax_nonneg Svars fun v ↦ pabs (pderiv (pderiv (d.path v))) d.h
          exact_mod_cast this
        positivity
      push_cast at ha hb
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ x - j * step)] at ha
      rw [abs_of_nonpos (by linarith : x - ((j : ℝ) + 1) * step ≤ 0)] at hb
      have hGx : |G c x| ≤ (|G c (j * step)| + |G c ((j + 1) * step)| +
          (cu + d.K * sl) * step) / 2 := by
        have e1 := abs_sub_abs_le_abs_sub (G c x) (G c (j * step))
        have e2 := abs_sub_abs_le_abs_sub (G c x) (G c ((j + 1) * step))
        nlinarith
      -- the parameters' tolerance
      have hpar : |fieldR F (d.paramR x) (d.pathR x) c - fieldR F π (d.pathR x) c| ≤ d.K * d.η := by
        have hb1 := hbox0 hx
        have hb2 := d.inBox hx (d.pathR x) π (fun v ↦ by simpa using hrR) hπ
        have h := (henc c).2 _ _ (d.η : ℝ) hb1 hb2 (fun v ↦ by
          rcases v with v | v
          · simpa using (by exact_mod_cast hη : (0 : ℝ) ≤ d.η)
          · rw [abs_sub_comm]; exact hπ v)
        exact h.trans (mul_le_mul_of_nonneg_right (hlipK c) (by exact_mod_cast hη))
      calc |d.velR x c - fieldR F π (d.pathR x) c|
          ≤ |G c x| + |fieldR F (d.paramR x) (d.pathR x) c - fieldR F π (d.pathR x) c| := by
            rw [show d.velR x c - fieldR F π (d.pathR x) c = G c x +
              (fieldR F (d.paramR x) (d.pathR x) c - fieldR F π (d.pathR x) c) by simp [G]]
            exact abs_add_le _ _
        _ ≤ _ := by linarith
    exact (pi_norm_le_iff_of_nonneg (by exact_mod_cast hε)).mpr
      (fun c ↦ by simpa [Real.norm_eq_abs] using hnorm c)
  · refine LipschitzOnWith.of_dist_le_mul fun z hz z' hz' ↦ ?_
    have hzv (w : S → ℝ) (hw : ‖w - d.pathR x‖ ≤ d.r) : ∀ v, |w v - d.pathR x v| ≤ d.r :=
      fun v ↦ (norm_le_pi_norm (w - d.pathR x) v).trans hw
    have hb1 := d.inBox hx z π (hzv z hz) hπ
    have hb2 := d.inBox hx z' π (hzv z' hz') hπ
    rw [Real.coe_toNNReal _ hKR, dist_pi_le_iff (mul_nonneg hKR dist_nonneg)]
    intro c
    have h := (henc c).2 _ _ (dist z z') hb1 hb2 (fun v ↦ by
      rcases v with v | v
      · exact (Real.dist_eq _ _ ▸ dist_le_pi_dist z z' v)
      · simp)
    rw [Real.dist_eq]
    exact h.trans (mul_le_mul_of_nonneg_right (hlipK c) dist_nonneg)

end PieceData

end MindFormal
