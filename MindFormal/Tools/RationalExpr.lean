import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.ODE.Gronwall
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
02.20: the general builder's arithmetic. A fixed expression language over named variables with
rational constants (sum, product, positive part, absolute value, reciprocal), read in the reals and
computed in the rationals; box arithmetic giving an expression's range and Lipschitz constant over
a box of its variables; polynomials with rational coefficients in Horner form, their derivatives
and bounds; and rational upper bounds for the exponential on [0,1] and for Grönwall's bound. Every
computation here reduces in the kernel. Pure arithmetic, no mind.
-/

namespace MindFormal
open Set

universe u

/-- 02.20: an expression over variables V with rational constants: sums, products, the positive
part, the absolute value and the reciprocal. -/
inductive RExpr (V : Type u) : Type u
  | const : ℚ → RExpr V
  | var : V → RExpr V
  | add : RExpr V → RExpr V → RExpr V
  | mul : RExpr V → RExpr V → RExpr V
  | pos : RExpr V → RExpr V
  | abs : RExpr V → RExpr V
  | inv : RExpr V → RExpr V

namespace RExpr

variable {V : Type u}

/-- 02.20: an expression read in the reals, at real values of its variables. -/
noncomputable def eval (ρ : V → ℝ) : RExpr V → ℝ
  | const c => c
  | var v => ρ v
  | add a b => a.eval ρ + b.eval ρ
  | mul a b => a.eval ρ * b.eval ρ
  | pos a => max (a.eval ρ) 0
  | abs a => |a.eval ρ|
  | inv a => (a.eval ρ)⁻¹

/-- 02.20: an expression computed exactly in the rationals, at rational values of its variables. -/
def evalQ (ρ : V → ℚ) : RExpr V → ℚ
  | const c => c
  | var v => ρ v
  | add a b => a.evalQ ρ + b.evalQ ρ
  | mul a b => a.evalQ ρ * b.evalQ ρ
  | pos a => max (a.evalQ ρ) 0
  | abs a => |a.evalQ ρ|
  | inv a => (a.evalQ ρ)⁻¹

/-- 02.20: the rational computation is the real reading at rational points. -/
theorem evalQ_cast (ρ : V → ℚ) (e : RExpr V) :
    ((e.evalQ ρ : ℚ) : ℝ) = e.eval (fun v ↦ (ρ v : ℝ)) := by
  induction e with
  | const c => rfl
  | var v => rfl
  | add a b iha ihb => simp only [evalQ, eval, Rat.cast_add, iha, ihb]
  | mul a b iha ihb => simp only [evalQ, eval, Rat.cast_mul, iha, ihb]
  | pos a ih => simp only [evalQ, eval, Rat.cast_max, Rat.cast_zero, ih]
  | abs a ih => simp only [evalQ, eval, Rat.cast_abs, ih]
  | inv a ih => simp only [evalQ, eval, Rat.cast_inv, ih]

/-- 02.20: a difference. -/
def sub (a b : RExpr V) : RExpr V := add a (mul (const (-1)) b)

/-- 02.20: a rational multiple. -/
def smul (c : ℚ) (a : RExpr V) : RExpr V := mul (const c) a

/-- 02.20: the smaller of an expression and a rational cap, as a − [a − c]₊. -/
def minC (a : RExpr V) (c : ℚ) : RExpr V := sub a (pos (sub a (const c)))

/-- 02.20: a finite sum over a list of indices. -/
def sumL {α : Type*} (L : List α) (f : α → RExpr V) : RExpr V :=
  L.foldr (fun x acc ↦ add (f x) acc) (const 0)

@[simp] theorem eval_sub (ρ : V → ℝ) (a b : RExpr V) :
    (sub a b).eval ρ = a.eval ρ - b.eval ρ := by
  simp only [sub, eval, Rat.cast_neg, Rat.cast_one]
  ring

@[simp] theorem eval_minC (ρ : V → ℝ) (a : RExpr V) (c : ℚ) :
    (minC a c).eval ρ = min (a.eval ρ) c := by
  simp only [minC, eval_sub, eval]
  rcases le_total (a.eval ρ) c with h | h
  · rw [max_eq_right (by linarith), min_eq_left h]; ring
  · rw [max_eq_left (by linarith), min_eq_right h]; ring

@[simp] theorem eval_sumL {α : Type*} (ρ : V → ℝ) (L : List α) (f : α → RExpr V) :
    (sumL L f).eval ρ = (L.map (fun x ↦ (f x).eval ρ)).sum := by
  induction L with
  | nil => simp [sumL, eval]
  | cons x L ih =>
    change (f x).eval ρ + (sumL L f).eval ρ = _
    rw [ih, List.map_cons, List.sum_cons]

/-- 02.20: a sum over a list that lists every element of a finite type once is the sum over the
type. -/
theorem list_sum_eq_sum {α : Type*} [Fintype α] {L : List α} (hn : L.Nodup)
    (hc : ∀ a, a ∈ L) (f : α → ℝ) : (L.map f).sum = ∑ a, f a := by
  classical
  rw [← List.sum_toFinset f hn]
  congr 1
  ext a
  simp [hc a]

/-- 02.20: an enclosure of an expression over a box: whether it is defined (every reciprocal's
argument bounded away from zero), its range [lo,hi], and its Lipschitz constant in the largest
change of any variable. -/
structure Enc where
  ok : Bool
  lo : ℚ
  hi : ℚ
  lip : ℚ

/-- 02.20: the largest magnitude in an enclosure's range. -/
def Enc.mag (x : Enc) : ℚ := max (-x.lo) x.hi

/-- 02.20: the sum rule. -/
def Enc.add (x y : Enc) : Enc := ⟨x.ok && y.ok, x.lo + y.lo, x.hi + y.hi, x.lip + y.lip⟩

/-- 02.20: the product rule: the range from the four corner products, the Lipschitz constant
|a|·L_b + |b|·L_a. -/
def Enc.mul (x y : Enc) : Enc :=
  ⟨x.ok && y.ok, min (min (x.lo * y.lo) (x.lo * y.hi)) (min (x.hi * y.lo) (x.hi * y.hi)),
    max (max (x.lo * y.lo) (x.lo * y.hi)) (max (x.hi * y.lo) (x.hi * y.hi)),
    x.mag * y.lip + y.mag * x.lip⟩

/-- 02.20: the positive part keeps the Lipschitz constant. -/
def Enc.pos (x : Enc) : Enc := ⟨x.ok, max x.lo 0, max x.hi 0, x.lip⟩

/-- 02.20: the absolute value keeps the Lipschitz constant. -/
def Enc.abs (x : Enc) : Enc := ⟨x.ok, max (max x.lo (-x.hi)) 0, max (-x.lo) x.hi, x.lip⟩

/-- 02.20: the reciprocal, defined when the range lies above zero, with constant L/lo². -/
def Enc.inv (x : Enc) : Enc := ⟨x.ok && decide (0 < x.lo), x.hi⁻¹, x.lo⁻¹, x.lip / (x.lo * x.lo)⟩

/-- 02.20: box arithmetic. Each variable ranges over its box [lo,hi] with Lipschitz constant one. -/
def bound (B : V → ℚ × ℚ) : RExpr V → Enc
  | const c => ⟨true, c, c, 0⟩
  | var v => ⟨true, (B v).1, (B v).2, 1⟩
  | add a b => (a.bound B).add (b.bound B)
  | mul a b => (a.bound B).mul (b.bound B)
  | pos a => (a.bound B).pos
  | abs a => (a.bound B).abs
  | inv a => (a.bound B).inv

/-- 02.20: a real point lies in a rational box. -/
def InBox (B : V → ℚ × ℚ) (ρ : V → ℝ) : Prop := ∀ v, ((B v).1 : ℝ) ≤ ρ v ∧ ρ v ≤ (B v).2

theorem mul_mem_corners {a b c d x y : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have h1 : min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
    rcases le_total 0 y with hy0 | hy0
    · exact ⟨min_le_left _ _ |>.trans (by nlinarith), (by nlinarith : x * y ≤ b * y).trans
        (le_max_right _ _)⟩
    · exact ⟨min_le_right _ _ |>.trans (by nlinarith), (by nlinarith : x * y ≤ a * y).trans
        (le_max_left _ _)⟩
  have ha : min (a * c) (a * d) ≤ a * y ∧ a * y ≤ max (a * c) (a * d) := by
    rcases le_total 0 a with ha0 | ha0
    · exact ⟨min_le_left _ _ |>.trans (by nlinarith), (by nlinarith : a * y ≤ a * d).trans
        (le_max_right _ _)⟩
    · exact ⟨min_le_right _ _ |>.trans (by nlinarith), (by nlinarith : a * y ≤ a * c).trans
        (le_max_left _ _)⟩
  have hb : min (b * c) (b * d) ≤ b * y ∧ b * y ≤ max (b * c) (b * d) := by
    rcases le_total 0 b with hb0 | hb0
    · exact ⟨min_le_left _ _ |>.trans (by nlinarith), (by nlinarith : b * y ≤ b * d).trans
        (le_max_right _ _)⟩
    · exact ⟨min_le_right _ _ |>.trans (by nlinarith), (by nlinarith : b * y ≤ b * c).trans
        (le_max_left _ _)⟩
  constructor
  · rcases min_choice (a * y) (b * y) with h | h <;> rw [h] at h1
    · exact (min_le_left _ _).trans ha.1 |>.trans h1.1
    · exact (min_le_right _ _).trans hb.1 |>.trans h1.1
  · rcases max_choice (a * y) (b * y) with h | h <;> rw [h] at h1
    · exact h1.2.trans (ha.2.trans (le_max_left _ _))
    · exact h1.2.trans (hb.2.trans (le_max_right _ _))

theorem abs_le_mag {lo hi : ℚ} {x : ℝ} (h : (lo : ℝ) ≤ x ∧ x ≤ hi) :
    |x| ≤ ((max (-lo) hi : ℚ) : ℝ) := by
  push_cast
  exact abs_le.mpr ⟨by linarith [le_max_left (-(lo : ℝ)) hi], h.2.trans (le_max_right _ _)⟩

/-- 02.20: box arithmetic is sound. If the enclosure is defined, every point of the box reads into
its range, and two points of the box whose variables differ by at most δ read at most lip·δ
apart. -/
theorem bound_sound (B : V → ℚ × ℚ) (e : RExpr V) (h : (e.bound B).ok = true) :
    (∀ ρ, InBox B ρ → ((e.bound B).lo : ℝ) ≤ e.eval ρ ∧ e.eval ρ ≤ (e.bound B).hi) ∧
    (∀ ρ ρ' (δ : ℝ), InBox B ρ → InBox B ρ' → (∀ v, |ρ v - ρ' v| ≤ δ) →
      |e.eval ρ - e.eval ρ'| ≤ (e.bound B).lip * δ) := by
  induction e with
  | const c =>
    refine ⟨fun ρ _ ↦ ⟨le_rfl, le_rfl⟩, fun ρ ρ' δ _ _ _ ↦ ?_⟩
    simp [bound, eval]
  | var v =>
    refine ⟨fun ρ hρ ↦ hρ v, fun ρ ρ' δ _ _ hd ↦ ?_⟩
    simpa [bound, eval] using hd v
  | add a b iha ihb =>
    simp only [bound, Enc.add, Bool.and_eq_true] at h ⊢
    obtain ⟨ra, la⟩ := iha h.1
    obtain ⟨rb, lb⟩ := ihb h.2
    refine ⟨fun ρ hρ ↦ ?_, fun ρ ρ' δ hρ hρ' hd ↦ ?_⟩
    · have := ra ρ hρ; have := rb ρ hρ
      simp only [eval, Rat.cast_add]
      constructor <;> linarith
    · have h1 := la ρ ρ' δ hρ hρ' hd
      have h2 := lb ρ ρ' δ hρ hρ' hd
      simp only [eval, Rat.cast_add]
      calc _ = |(a.eval ρ - a.eval ρ') + (b.eval ρ - b.eval ρ')| := by ring_nf
        _ ≤ |a.eval ρ - a.eval ρ'| + |b.eval ρ - b.eval ρ'| := abs_add_le _ _
        _ ≤ _ := by linarith
  | mul a b iha ihb =>
    simp only [bound, Enc.mul, Bool.and_eq_true] at h ⊢
    obtain ⟨ra, la⟩ := iha h.1
    obtain ⟨rb, lb⟩ := ihb h.2
    refine ⟨fun ρ hρ ↦ ?_, fun ρ ρ' δ hρ hρ' hd ↦ ?_⟩
    · have hm := mul_mem_corners (ra ρ hρ) (rb ρ hρ)
      simp only [eval]
      push_cast
      exact hm
    · have h1 := la ρ ρ' δ hρ hρ' hd
      have h2 := lb ρ ρ' δ hρ hρ' hd
      have hma := abs_le_mag (ra ρ hρ)
      have hmb := abs_le_mag (rb ρ' hρ')
      simp only [eval, Enc.mag, Rat.cast_add, Rat.cast_mul] at hma hmb ⊢
      have hδa : 0 ≤ ((a.bound B).lip : ℝ) * δ := (abs_nonneg _).trans h1
      have hδb : 0 ≤ ((b.bound B).lip : ℝ) * δ := (abs_nonneg _).trans h2
      calc _ = |a.eval ρ * (b.eval ρ - b.eval ρ') + b.eval ρ' * (a.eval ρ - a.eval ρ')| := by
              ring_nf
        _ ≤ |a.eval ρ| * |b.eval ρ - b.eval ρ'| + |b.eval ρ'| * |a.eval ρ - a.eval ρ'| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ ((max (-(a.bound B).lo) (a.bound B).hi : ℚ) : ℝ) * (((b.bound B).lip : ℝ) * δ) +
            ((max (-(b.bound B).lo) (b.bound B).hi : ℚ) : ℝ) * (((a.bound B).lip : ℝ) * δ) := by
              gcongr
              · exact (abs_nonneg _).trans hma
              · exact (abs_nonneg _).trans hmb
        _ = _ := by ring
  | pos a ih =>
    simp only [bound, Enc.pos] at h ⊢
    obtain ⟨ra, la⟩ := ih h
    refine ⟨fun ρ hρ ↦ ?_, fun ρ ρ' δ hρ hρ' hd ↦ ?_⟩
    · have := ra ρ hρ
      simp only [eval, Rat.cast_max, Rat.cast_zero]
      exact ⟨max_le_max this.1 le_rfl, max_le_max this.2 le_rfl⟩
    · simp only [eval]
      exact (abs_max_sub_max_le_abs _ _ _).trans (la ρ ρ' δ hρ hρ' hd)
  | abs a ih =>
    simp only [bound, Enc.abs] at h ⊢
    obtain ⟨ra, la⟩ := ih h
    refine ⟨fun ρ hρ ↦ ?_, fun ρ ρ' δ hρ hρ' hd ↦ ?_⟩
    · have := ra ρ hρ
      simp only [eval, Rat.cast_max, Rat.cast_zero, Rat.cast_neg]
      refine ⟨max_le (max_le (this.1.trans (le_abs_self _)) ?_) (abs_nonneg _), ?_⟩
      · linarith [neg_abs_le (a.eval ρ), this.2]
      · exact abs_le.mpr ⟨by linarith [le_max_left (-((a.bound B).lo : ℝ)) (a.bound B).hi],
          this.2.trans (le_max_right _ _)⟩
    · simp only [eval]
      exact (abs_abs_sub_abs_le_abs_sub _ _).trans (la ρ ρ' δ hρ hρ' hd)
  | inv a ih =>
    simp only [bound, Enc.inv, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨ra, la⟩ := ih h.1
    have hlo : (0 : ℝ) < (a.bound B).lo := by exact_mod_cast h.2
    refine ⟨fun ρ hρ ↦ ?_, fun ρ ρ' δ hρ hρ' hd ↦ ?_⟩
    · have := ra ρ hρ
      have hp : 0 < a.eval ρ := hlo.trans_le this.1
      simp only [eval, Rat.cast_inv]
      exact ⟨inv_anti₀ hp this.2, inv_anti₀ hlo this.1⟩
    · have h1 := ra ρ hρ
      have h2 := ra ρ' hρ'
      have hp : 0 < a.eval ρ := hlo.trans_le h1.1
      have hp' : 0 < a.eval ρ' := hlo.trans_le h2.1
      have hl := la ρ ρ' δ hρ hρ' hd
      simp only [eval, Rat.cast_div, Rat.cast_mul]
      rw [inv_sub_inv hp.ne' hp'.ne', abs_div, abs_of_pos (mul_pos hp hp'), abs_sub_comm]
      have hden : ((a.bound B).lo : ℝ) * (a.bound B).lo ≤ a.eval ρ * a.eval ρ' :=
        mul_le_mul h1.1 h2.1 hlo.le hp.le
      calc |a.eval ρ - a.eval ρ'| / (a.eval ρ * a.eval ρ')
          ≤ |a.eval ρ - a.eval ρ'| / (((a.bound B).lo : ℝ) * (a.bound B).lo) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hlo hlo) hden
        _ ≤ ((a.bound B).lip * δ) / (((a.bound B).lo : ℝ) * (a.bound B).lo) := by gcongr
        _ = _ := by ring

end RExpr

/-! Polynomials with rational coefficients, `c₀ + x(c₁ + x(c₂ + …))`. -/

/-- 02.20: a polynomial computed exactly in the rationals. -/
def qeval (cs : List ℚ) (x : ℚ) : ℚ := cs.foldr (fun c acc ↦ c + x * acc) 0

/-- 02.20: a polynomial read in the reals. -/
noncomputable def reval : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => c + x * reval cs x

/-- 02.20: coefficientwise sum. -/
def padd : List ℚ → List ℚ → List ℚ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: padd xs ys

/-- 02.20: the derivative's coefficients: (c + x·p)' = p + x·p'. -/
def pderiv : List ℚ → List ℚ
  | [] => []
  | _ :: cs => padd cs (0 :: pderiv cs)

/-- 02.20: the coefficients' absolute values read at h, a bound for |x| ≤ h. -/
def pabs (cs : List ℚ) (h : ℚ) : ℚ := cs.foldr (fun c acc ↦ |c| + h * acc) 0

/-- 02.20: the rational computation is the real reading at rational points. -/
theorem reval_cast (cs : List ℚ) (x : ℚ) : reval cs (x : ℝ) = ((qeval cs x : ℚ) : ℝ) := by
  induction cs with
  | nil => simp [qeval, reval]
  | cons c cs ih =>
    change (c : ℝ) + x * reval cs x = ((c + x * qeval cs x : ℚ) : ℝ)
    rw [ih]; push_cast; ring

theorem reval_padd (a b : List ℚ) (x : ℝ) : reval (padd a b) x = reval a x + reval b x := by
  induction a generalizing b with
  | nil => simp [padd, reval]
  | cons c cs ih =>
    cases b with
    | nil => simp [padd, reval]
    | cons d ds =>
      simp only [padd, reval, ih, Rat.cast_add]
      ring

/-- 02.20: the polynomial has the derivative pderiv computes. -/
theorem reval_hasDerivAt (cs : List ℚ) (x : ℝ) :
    HasDerivAt (reval cs) (reval (pderiv cs) x) x := by
  induction cs with
  | nil =>
    change HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 x
    exact hasDerivAt_const x 0
  | cons c cs ih =>
    have h := ((hasDerivAt_id x).mul ih).const_add (c : ℝ)
    convert h using 1
    · funext y; simp [reval]
    · simp only [pderiv, reval_padd, reval, Rat.cast_zero, zero_add, id]
      ring

theorem reval_continuous (cs : List ℚ) : Continuous (reval cs) :=
  continuous_iff_continuousAt.mpr fun x ↦ (reval_hasDerivAt cs x).continuousAt

theorem pabs_nonneg (cs : List ℚ) {h : ℚ} (hh : 0 ≤ h) : 0 ≤ pabs cs h := by
  induction cs with
  | nil => simp [pabs]
  | cons c cs ih =>
    change 0 ≤ |c| + h * pabs cs h
    positivity

/-- 02.20: |p(x)| ≤ pabs p h for |x| ≤ h. -/
theorem abs_reval_le (cs : List ℚ) {h : ℚ} {x : ℝ} (hh : 0 ≤ h) (hx : |x| ≤ h) :
    |reval cs x| ≤ pabs cs h := by
  induction cs with
  | nil => simp [pabs, reval]
  | cons c cs ih =>
    change |(c : ℝ) + x * reval cs x| ≤ ((|c| + h * pabs cs h : ℚ) : ℝ)
    push_cast
    calc _ ≤ |(c : ℝ)| + |x| * |reval cs x| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ _ := by gcongr

/-- 02.20: on [0,h] a polynomial moves by at most pabs p' h times the time elapsed (the mean value
theorem). -/
theorem reval_sub_le (cs : List ℚ) {h : ℚ} {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) h)
    (hy : y ∈ Icc (0 : ℝ) h) : |reval cs y - reval cs x| ≤ pabs (pderiv cs) h * |y - x| := by
  have hh : (0 : ℚ) ≤ h := by exact_mod_cast hx.1.trans hx.2
  have h := (convex_Icc (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := reval cs) (f' := reval (pderiv cs))
    (fun z _ ↦ (reval_hasDerivAt cs z).hasDerivWithinAt)
    (fun z hz ↦ by
      rw [Real.norm_eq_abs]
      exact abs_reval_le _ hh (abs_le.mpr ⟨by linarith [hz.1, hz.2], hz.2⟩)) hx hy
  simpa only [Real.norm_eq_abs] using h

/-! The exponential and Grönwall's bound, from above in the rationals. -/

/-- 02.20: a rational upper bound for exp y on [0,1]: eight Taylor terms and Mathlib's remainder. -/
def expUpper (y : ℚ) : ℚ :=
  (∑ i ∈ Finset.range 8, y ^ i / (i.factorial : ℚ)) + y ^ 8 * 9 / ((Nat.factorial 8 : ℚ) * 8)

theorem exp_le_expUpper {y : ℚ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : Real.exp y ≤ expUpper y := by
  have h := Real.exp_bound' (x := (y : ℝ)) (by exact_mod_cast h0) (by exact_mod_cast h1)
    (n := 8) (by norm_num)
  unfold expUpper
  push_cast
  convert h using 2
  norm_num

/-- 02.20: on [0,h] Grönwall's bound is at most δE + (ε/K)(E−1) when E ≥ exp(Kh), K > 0. -/
theorem gronwallBound_le_upper {δ K ε E h x : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hK : 0 < K)
    (hx : x ∈ Icc 0 h) (hE : Real.exp (K * h) ≤ E) :
    gronwallBound δ K ε x ≤ δ * E + ε / K * (E - 1) := by
  calc gronwallBound δ K ε x ≤ gronwallBound δ K ε h :=
        gronwallBound_mono hδ hε hK.le hx.2
    _ = δ * Real.exp (K * h) + ε / K * (Real.exp (K * h) - 1) := by
        rw [gronwallBound_of_K_ne_0 hK.ne']
    _ ≤ _ := by
        have : 0 ≤ ε / K := div_nonneg hε hK.le
        gcongr

end MindFormal
