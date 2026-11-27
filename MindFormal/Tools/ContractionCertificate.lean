import MindFormal.Tools.PieceCertificate
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
02.20: the checkable form of a one-sided Lipschitz constant. A slope enclosure for the expression
language: over a box, an expression's change between two points of the box is a sum over its
variables of a coefficient times that variable's change, each coefficient in an interval computed by
rational arithmetic (a sum adds them; a product A·B weighs B's by A's range and A's by B's; the
positive part and the absolute value scale by a factor in [0,1] or [−1,1], the reciprocal by
−1/(AA′)). For a field of expressions and positive weights w, the quantity the checker certifies
for μ is, for each coordinate i, the upper end of its own coefficient plus Σ_{j≠i} (w_i/w_j) times
the largest magnitude of its coefficient on j. Its soundness theorem gives the contraction
enclosure's hypothesis on the tube of the weighted sup norm max_i w_i|z_i|. No mind.
-/

namespace MindFormal
open Set

universe u

/-- 02.20: exp y ≤ expUpper y for |y| ≤ 1, of either sign (the remainder's eighth power is even). -/
theorem exp_le_expUpper_of_abs_le {y : ℚ} (h : |y| ≤ 1) : Real.exp y ≤ expUpper y := by
  have hb := Real.exp_bound (x := (y : ℝ)) (by exact_mod_cast h) (n := 8) (by norm_num)
  have h1 := (abs_le.mp hb).2
  have h8 : |(y : ℝ)| ^ 8 = (y : ℝ) ^ 8 := by
    rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, pow_mul, sq_abs]
  rw [h8] at h1
  unfold expUpper
  push_cast
  have e : (((Nat.succ 8 : ℕ) : ℝ) / (((Nat.factorial 8 : ℕ) : ℝ) * ((8 : ℕ) : ℝ))) =
      9 / ((Nat.factorial 8 : ℝ) * 8) := by norm_num [Nat.factorial]
  rw [e] at h1
  have e2 : (y : ℝ) ^ 8 * 9 / ((Nat.factorial 8 : ℝ) * 8) =
      (y : ℝ) ^ 8 * (9 / ((Nat.factorial 8 : ℝ) * 8)) := by ring
  rw [e2]
  linarith

/-- 02.20: the product of two rational intervals, from its four corners. -/
def imul (a b : ℚ × ℚ) : ℚ × ℚ :=
  (min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2)),
    max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2)))

/-- 02.20: the sum of two rational intervals. -/
def iadd (a b : ℚ × ℚ) : ℚ × ℚ := (a.1 + b.1, a.2 + b.2)

/-- 02.20: the largest magnitude in a rational interval. -/
def imag (a : ℚ × ℚ) : ℚ := max (-a.1) a.2

theorem imul_mem {a b : ℚ × ℚ} {x y : ℝ} (hx : (a.1 : ℝ) ≤ x ∧ x ≤ a.2)
    (hy : (b.1 : ℝ) ≤ y ∧ y ≤ b.2) : ((imul a b).1 : ℝ) ≤ x * y ∧ x * y ≤ (imul a b).2 := by
  simp only [imul]
  push_cast
  exact RExpr.mul_mem_corners hx hy

theorem abs_le_imag {a : ℚ × ℚ} {x : ℝ} (hx : (a.1 : ℝ) ≤ x ∧ x ≤ a.2) : |x| ≤ imag a := by
  simp only [imag]
  push_cast
  exact abs_le.mpr ⟨by linarith [le_max_left (-(a.1 : ℝ)) a.2], hx.2.trans (le_max_right _ _)⟩

/-- 02.20: the positive part's change is a factor in [0,1] times its argument's. -/
theorem exists_pos_factor (A A' : ℝ) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ max A 0 - max A' 0 = θ * (A - A') := by
  rcases le_total 0 A with hA | hA <;> rcases le_total 0 A' with hA' | hA'
  · exact ⟨1, zero_le_one, le_rfl, by rw [max_eq_left hA, max_eq_left hA']; ring⟩
  · rw [max_eq_left hA, max_eq_right hA', sub_zero]
    rcases eq_or_lt_of_le (show A' ≤ A by linarith) with he | hlt
    · exact ⟨0, le_rfl, zero_le_one, by rw [he] at hA'; linarith⟩
    · refine ⟨A / (A - A'), div_nonneg hA (by linarith), (div_le_one (by linarith)).mpr
        (by linarith), ?_⟩
      field_simp
  · rw [max_eq_right hA, max_eq_left hA', zero_sub]
    rcases eq_or_lt_of_le (show A ≤ A' by linarith) with he | hlt
    · exact ⟨0, le_rfl, zero_le_one, by rw [← he] at hA'; linarith⟩
    · refine ⟨A' / (A' - A), div_nonneg hA' (by linarith), (div_le_one (by linarith)).mpr
        (by linarith), ?_⟩
      field_simp
      ring
  · exact ⟨0, le_rfl, zero_le_one, by rw [max_eq_right hA, max_eq_right hA']; ring⟩

/-- 02.20: the absolute value's change is a factor in [−1,1] times its argument's. -/
theorem exists_abs_factor (A A' : ℝ) :
    ∃ θ : ℝ, |θ| ≤ 1 ∧ |A| - |A'| = θ * (A - A') := by
  rcases eq_or_ne A A' with he | hne
  · exact ⟨0, by simp, by rw [he]; ring⟩
  · have hd : 0 < |A - A'| := abs_pos.mpr (sub_ne_zero.mpr hne)
    refine ⟨(|A| - |A'|) / (A - A'), ?_, ?_⟩
    · rw [abs_div]
      exact (div_le_one hd).mpr (abs_abs_sub_abs_le_abs_sub _ _)
    · field_simp [sub_ne_zero.mpr hne]

namespace RExpr

variable {V : Type u} [DecidableEq V]

/-- 02.20: the positive part's slope interval: its argument's where the argument stays nonnegative,
zero where it stays nonpositive, else the argument's scaled by [0,1]. -/
def posSlope (x : Enc) (s : ℚ × ℚ) : ℚ × ℚ :=
  if 0 ≤ x.lo then s else if x.hi ≤ 0 then (0, 0) else (min 0 s.1, max 0 s.2)

/-- 02.20: the absolute value's slope interval: its argument's, or its negative, where the argument
keeps its sign, else the argument's scaled by [−1,1]. -/
def absSlope (x : Enc) (s : ℚ × ℚ) : ℚ × ℚ :=
  if 0 ≤ x.lo then s else if x.hi ≤ 0 then (-s.2, -s.1) else (-imag s, imag s)

/-- 02.20: the reciprocal's slope interval: its argument's scaled by −1/(AA′) ∈ [−1/lo², −1/hi²]. -/
def invSlope (x : Enc) (s : ℚ × ℚ) : ℚ × ℚ := imul (-(x.lo * x.lo)⁻¹, -(x.hi * x.hi)⁻¹) s

/-- 02.20: THE SLOPE ENCLOSURE of an expression in the variable u over a box B: an interval holding
the coefficient of u's change in the expression's change between any two points of the box. -/
def slope (B : V → ℚ × ℚ) (u : V) : RExpr V → ℚ × ℚ
  | const _ => (0, 0)
  | var v => if v = u then (1, 1) else (0, 0)
  | add a b => iadd (slope B u a) (slope B u b)
  | mul a b => iadd (imul ((a.bound B).lo, (a.bound B).hi) (slope B u b))
      (imul ((b.bound B).lo, (b.bound B).hi) (slope B u a))
  | pos a => posSlope (a.bound B) (slope B u a)
  | abs a => absSlope (a.bound B) (slope B u a)
  | inv a => invSlope (a.bound B) (slope B u a)

/-- 02.20: soundness of the slope enclosure. If the expression's enclosure over the box is defined,
then between any two points of the box its change is Σ_u c_u·(ρ_u − ρ′_u) for coefficients c_u
each in its slope interval. -/
theorem slope_sound [Fintype V] (B : V → ℚ × ℚ) (e : RExpr V) (h : (e.bound B).ok = true)
    {ρ ρ' : V → ℝ} (hρ : InBox B ρ) (hρ' : InBox B ρ') :
    ∃ c : V → ℝ, (∀ u, ((e.slope B u).1 : ℝ) ≤ c u ∧ c u ≤ (e.slope B u).2) ∧
      e.eval ρ - e.eval ρ' = ∑ u, c u * (ρ u - ρ' u) := by
  induction e with
  | const q => exact ⟨0, fun u ↦ by simp [slope], by simp [eval]⟩
  | var v =>
    refine ⟨fun u ↦ if v = u then 1 else 0, fun u ↦ ?_, ?_⟩
    · by_cases hv : v = u <;> simp [slope, hv]
    · simp [eval, ite_mul, Finset.sum_ite_eq]
  | add a b iha ihb =>
    simp only [bound, Enc.add, Bool.and_eq_true] at h
    obtain ⟨ca, hca, hea⟩ := iha h.1
    obtain ⟨cb, hcb, heb⟩ := ihb h.2
    refine ⟨fun u ↦ ca u + cb u, fun u ↦ ?_, ?_⟩
    · simp only [slope, iadd]
      push_cast
      exact ⟨add_le_add (hca u).1 (hcb u).1, add_le_add (hca u).2 (hcb u).2⟩
    · simp only [eval]
      rw [show a.eval ρ + b.eval ρ - (a.eval ρ' + b.eval ρ') =
        (a.eval ρ - a.eval ρ') + (b.eval ρ - b.eval ρ') by ring, hea, heb,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
  | mul a b iha ihb =>
    simp only [bound, Enc.mul, Bool.and_eq_true] at h
    obtain ⟨ca, hca, hea⟩ := iha h.1
    obtain ⟨cb, hcb, heb⟩ := ihb h.2
    have ra := (bound_sound B a h.1).1 ρ hρ
    have rb := (bound_sound B b h.2).1 ρ' hρ'
    refine ⟨fun u ↦ a.eval ρ * cb u + b.eval ρ' * ca u, fun u ↦ ?_, ?_⟩
    · have h1 := imul_mem (a := ((a.bound B).lo, (a.bound B).hi)) ra (hcb u)
      have h2 := imul_mem (a := ((b.bound B).lo, (b.bound B).hi)) rb (hca u)
      simp only [slope, iadd]
      push_cast
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · simp only [eval]
      rw [show a.eval ρ * b.eval ρ - a.eval ρ' * b.eval ρ' =
        a.eval ρ * (b.eval ρ - b.eval ρ') + b.eval ρ' * (a.eval ρ - a.eval ρ') by ring, hea, heb,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
  | pos a ih =>
    simp only [bound, Enc.pos] at h
    obtain ⟨ca, hca, hea⟩ := ih h
    have ra := (bound_sound B a h).1 ρ hρ
    have ra' := (bound_sound B a h).1 ρ' hρ'
    simp only [slope, posSlope]
    split_ifs with h0 h1
    · refine ⟨ca, hca, ?_⟩
      have hA : 0 ≤ a.eval ρ := le_trans (by exact_mod_cast h0) ra.1
      have hA' : 0 ≤ a.eval ρ' := le_trans (by exact_mod_cast h0) ra'.1
      simp only [eval, max_eq_left hA, max_eq_left hA', hea]
    · refine ⟨0, fun u ↦ by simp, ?_⟩
      have hA : a.eval ρ ≤ 0 := ra.2.trans (by exact_mod_cast h1)
      have hA' : a.eval ρ' ≤ 0 := ra'.2.trans (by exact_mod_cast h1)
      simp [eval, max_eq_right hA, max_eq_right hA']
    · obtain ⟨θ, hθ0, hθ1, hθ⟩ := exists_pos_factor (a.eval ρ) (a.eval ρ')
      refine ⟨fun u ↦ θ * ca u, fun u ↦ ?_, ?_⟩
      · obtain ⟨hl, hu⟩ := hca u
        push_cast
        set s1 := ((a.slope B u).1 : ℝ)
        set s2 := ((a.slope B u).2 : ℝ)
        constructor
        · rcases le_total 0 s1 with hs | hs
          · exact (min_le_left _ _).trans (mul_nonneg hθ0 (hs.trans hl))
          · exact (min_le_right _ _).trans (by nlinarith)
        · rcases le_total 0 s2 with hs | hs
          · exact (by nlinarith : θ * ca u ≤ s2).trans (le_max_right _ _)
          · exact (by nlinarith : θ * ca u ≤ 0).trans (le_max_left _ _)
      · simp only [eval, hθ, hea, Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ ↦ by ring
  | abs a ih =>
    simp only [bound, Enc.abs] at h
    obtain ⟨ca, hca, hea⟩ := ih h
    have ra := (bound_sound B a h).1 ρ hρ
    have ra' := (bound_sound B a h).1 ρ' hρ'
    simp only [slope, absSlope]
    split_ifs with h0 h1
    · refine ⟨ca, hca, ?_⟩
      have hA : 0 ≤ a.eval ρ := le_trans (by exact_mod_cast h0) ra.1
      have hA' : 0 ≤ a.eval ρ' := le_trans (by exact_mod_cast h0) ra'.1
      simp only [eval, abs_of_nonneg hA, abs_of_nonneg hA', hea]
    · refine ⟨fun u ↦ -ca u, fun u ↦ ?_, ?_⟩
      · push_cast
        exact ⟨neg_le_neg (hca u).2, neg_le_neg (hca u).1⟩
      · have hA : a.eval ρ ≤ 0 := ra.2.trans (by exact_mod_cast h1)
        have hA' : a.eval ρ' ≤ 0 := ra'.2.trans (by exact_mod_cast h1)
        simp only [eval, abs_of_nonpos hA, abs_of_nonpos hA']
        rw [show -a.eval ρ - -a.eval ρ' = -(a.eval ρ - a.eval ρ') by ring, hea,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ by ring
    · obtain ⟨θ, hθ, hθe⟩ := exists_abs_factor (a.eval ρ) (a.eval ρ')
      refine ⟨fun u ↦ θ * ca u, fun u ↦ ?_, ?_⟩
      · have hm := abs_le_imag (hca u)
        have hb : |θ * ca u| ≤ imag (a.slope B u) := by
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) hθ).trans hm
        push_cast
        exact abs_le.mp hb
      · simp only [eval, hθe, hea, Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ ↦ by ring
  | inv a ih =>
    simp only [bound, Enc.inv, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ca, hca, hea⟩ := ih h.1
    have ra := (bound_sound B a h.1).1 ρ hρ
    have ra' := (bound_sound B a h.1).1 ρ' hρ'
    have hlo : (0 : ℝ) < (a.bound B).lo := by exact_mod_cast h.2
    have hA : 0 < a.eval ρ := hlo.trans_le ra.1
    have hA' : 0 < a.eval ρ' := hlo.trans_le ra'.1
    set θ := -(a.eval ρ * a.eval ρ')⁻¹
    have hθ : ((-((a.bound B).lo * (a.bound B).lo)⁻¹ : ℚ) : ℝ) ≤ θ ∧
        θ ≤ ((-((a.bound B).hi * (a.bound B).hi)⁻¹ : ℚ) : ℝ) := by
      push_cast
      have h1 : ((a.bound B).lo : ℝ) * (a.bound B).lo ≤ a.eval ρ * a.eval ρ' :=
        mul_le_mul ra.1 ra'.1 hlo.le hA.le
      have h2 : a.eval ρ * a.eval ρ' ≤ ((a.bound B).hi : ℝ) * (a.bound B).hi :=
        mul_le_mul ra.2 ra'.2 hA'.le (hA.le.trans ra.2)
      constructor
      · exact neg_le_neg (inv_anti₀ (mul_pos hlo hlo) h1)
      · exact neg_le_neg (inv_anti₀ (mul_pos hA hA') h2)
    refine ⟨fun u ↦ θ * ca u, fun u ↦ ?_, ?_⟩
    · exact imul_mem (a := (-((a.bound B).lo * (a.bound B).lo)⁻¹,
        -((a.bound B).hi * (a.bound B).hi)⁻¹)) hθ (hca u)
    · simp only [eval]
      rw [show (a.eval ρ)⁻¹ - (a.eval ρ')⁻¹ = θ * (a.eval ρ - a.eval ρ') by
        simp only [θ]; field_simp; ring, hea, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by ring

end RExpr

/-- 02.20: the weighted sup norm's map, each coordinate scaled by its weight: ‖weightMap w z‖ is
max_i |w_i z_i|. -/
noncomputable def weightMap {S : Type u} (w : S → ℚ) : (S → ℝ) →L[ℝ] (S → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ (w i : ℝ) • ContinuousLinearMap.proj i

@[simp] theorem weightMap_apply {S : Type u} (w : S → ℚ) (z : S → ℝ) (i : S) :
    weightMap w z i = w i * z i := by
  simp [weightMap]

/-- 02.20: a coordinate of a point in the weighted tube is within r/w of the center's. -/
theorem abs_sub_le_of_weightMap {S : Type u} [Fintype S] {w : S → ℚ} {z c : S → ℝ} {r : ℝ}
    (hz : ‖weightMap w (z - c)‖ ≤ r) {i : S} (hw : (0 : ℝ) < w i) : |z i - c i| ≤ r / w i := by
  rw [le_div_iff₀ hw]
  have h := (norm_le_pi_norm (weightMap w (z - c)) i).trans hz
  rw [weightMap_apply, Real.norm_eq_abs, abs_mul, abs_of_pos hw, Pi.sub_apply] at h
  linarith

/-- 02.20: a sum over a finite type is at most the sum over a list that names every element, when
the terms are nonnegative. -/
theorem sum_le_list_sum {α : Type*} [Fintype α] {L : List α}
    (hL : ∀ a, a ∈ L) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) : ∑ a, f a ≤ (L.map f).sum := by
  classical
  have key : ∀ L : List α, ∑ a ∈ L.toFinset, f a ≤ (L.map f).sum := by
    intro L
    induction L with
    | nil => simp
    | cons b L ih =>
      rw [List.toFinset_cons, List.map_cons, List.sum_cons]
      by_cases hb : b ∈ L.toFinset
      · rw [Finset.insert_eq_of_mem hb]; linarith [hf b]
      · rw [Finset.sum_insert hb]; linarith
  have hu : L.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun a ↦ List.mem_toFinset.mpr (hL a)
  rw [← hu]
  exact key L

namespace PieceData

variable {S P : Type u} (d : PieceData S P)

/-- 02.20: the box holding the weighted tube of width r: each state variable within its path's
travel plus r/w of the path's start, each parameter within its travel plus η of its start. -/
def wbox (w : S → ℚ) (r : ℚ) : S ⊕ P → ℚ × ℚ
  | .inl v => (qeval (d.path v) 0 - (d.travel (d.path v) + r / w v),
      qeval (d.path v) 0 + (d.travel (d.path v) + r / w v))
  | .inr v => (qeval (d.param v) 0 - (d.travel (d.param v) + d.η),
      qeval (d.param v) 0 + (d.travel (d.param v) + d.η))

/-- 02.20: at every time of the piece, a state whose coordinates are within r/w of the path's and
parameters within η of theirs lie in the weighted box. -/
theorem inWBox {w : S → ℚ} {r : ℚ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) d.h) (z : S → ℝ) (π : P → ℝ)
    (hz : ∀ v, |z v - d.pathR x v| ≤ ((r / w v : ℚ) : ℝ))
    (hπ : ∀ v, |π v - d.paramR x v| ≤ d.η) :
    RExpr.InBox (d.wbox w r) (Sum.elim z π) := by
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
    simp only [wbox, Sum.elim_inl]
    push_cast at h1 ⊢
    constructor <;>
      linarith [abs_le.mp h1, abs_le.mp h2, show d.pathR x v = reval (d.path v) x from rfl]
  · have h1 := hπ v
    have h2 := hmove (d.param v)
    rw [reval_start] at h2
    simp only [wbox, Sum.elim_inr]
    push_cast
    constructor <;>
      linarith [abs_le.mp h1, abs_le.mp h2, show d.paramR x v = reval (d.param v) x from rfl]

variable [DecidableEq S] [DecidableEq P]

/-- 02.20: THE QUANTITY CERTIFIED FOR μ, coordinate i's one-sided rate on the weighted box: the
upper end of i's coefficient on itself plus Σ_{j≠i} (w_i/w_j) times the largest magnitude of its
coefficient on j. -/
def oslRate (Svars : List S) (F : S → RExpr (S ⊕ P)) (w : S → ℚ) (r : ℚ) (i : S) : ℚ :=
  ((F i).slope (d.wbox w r) (.inl i)).2 +
    (Svars.map fun j ↦
      if j = i then 0 else w i / w j * imag ((F i).slope (d.wbox w r) (.inl j))).sum

/-- 02.20: THE ONE-SIDED CHECKER, by rational arithmetic only: every weight positive, every field
coordinate defined on the weighted box, and every coordinate's rate at most μ. -/
def oslCheck (Svars : List S) (F : S → RExpr (S ⊕ P)) (w : S → ℚ) (r μ : ℚ) : Bool :=
  Svars.all fun i ↦ decide (0 < w i) && ((F i).bound (d.wbox w r)).ok &&
    decide (d.oslRate Svars F w r i ≤ μ)

/-- 02.20: soundness of the one-sided checker. If it passes (with a list naming every state
variable), then at every time x of the piece, for parameters π within η of their polynomials and
any two states z, z′ within r of the path in the weighted norm, a short Euler step of the field
moves them apart by at most the factor 1 + hμ: for all small h > 0,
‖W(z − z′ + h(F(z) − F(z′)))‖ ≤ (1 + hμ)‖W(z − z′)‖, W the weights' map. -/
theorem oslCheck_sound [Fintype S] [Finite P] {Svars : List S} {F : S → RExpr (S ⊕ P)}
    {w : S → ℚ} {r μ : ℚ} (hS : ∀ v, v ∈ Svars) (hc : d.oslCheck Svars F w r μ = true)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) d.h) {π : P → ℝ} (hπ : ∀ v, |π v - d.paramR x v| ≤ d.η)
    {z z' : S → ℝ} (hz : ‖weightMap w (z - d.pathR x)‖ ≤ r)
    (hz' : ‖weightMap w (z' - d.pathR x)‖ ≤ r) :
    ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, ‖weightMap w (z - z' + h • (fieldR F π z - fieldR F π z'))‖ ≤
      (1 + h * μ) * ‖weightMap w (z - z')‖ := by
  have := Fintype.ofFinite P
  simp only [oslCheck, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hw (i : S) : (0 : ℝ) < w i := by exact_mod_cast (hc i (hS i)).1.1
  set B := d.wbox w r with hB
  have inB (y : S → ℝ) (hy : ‖weightMap w (y - d.pathR x)‖ ≤ r) : RExpr.InBox B (Sum.elim y π) :=
    d.inWBox hx y π (fun v ↦ by push_cast; exact abs_sub_le_of_weightMap hy (hw v)) hπ
  have hcoef (i : S) := RExpr.slope_sound B (F i) (hc i (hS i)).1.2 (inB z hz) (inB z' hz')
  choose c hcb hce using hcoef
  set Mx := listMax Svars fun i ↦ imag ((F i).slope B (.inl i)) with hMx
  have hM0 : (0 : ℝ) ≤ Mx := by exact_mod_cast listMax_nonneg _ _
  have hdiag (i : S) : |c i (.inl i)| ≤ Mx := by
    have h1 := abs_le_imag (hcb i (.inl i))
    have h2 : (imag ((F i).slope B (.inl i)) : ℝ) ≤ Mx := by
      exact_mod_cast le_listMax (f := fun i ↦ imag ((F i).slope B (.inl i))) (hS i)
    exact h1.trans h2
  refine ⟨1 / (1 + Mx), by positivity, fun h hh ↦ ?_⟩
  have hhM : h * Mx < 1 := by
    have h1 : h * (1 + Mx) < 1 := by
      have := hh.2
      rw [lt_div_iff₀ (by positivity)] at this
      linarith
    nlinarith [hh.1]
  set φ := ‖weightMap w (z - z')‖ with hφ
  have hφ0 : 0 ≤ φ := norm_nonneg _
  have hcomp (j : S) : |(w j : ℝ) * (z j - z' j)| ≤ φ := by
    have h := norm_le_pi_norm (weightMap w (z - z')) j
    rwa [weightMap_apply, Real.norm_eq_abs, Pi.sub_apply] at h
  -- the change of each field coordinate, as a sum over the state's coordinates
  have hchange (i : S) : fieldR F π z i - fieldR F π z' i =
      ∑ j, c i (.inl j) * (z j - z' j) := by
    change (F i).eval (Sum.elim z π) - (F i).eval (Sum.elim z' π) = _
    rw [hce i, Fintype.sum_sum_type]
    simp
  -- each coordinate of the Euler step
  have hrow (i : S) : |weightMap w (z - z' + h • (fieldR F π z - fieldR F π z')) i| ≤
      (1 + h * μ) * φ := by
    rw [weightMap_apply]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hchange i]
    set a := fun j ↦ c i (.inl j)
    have hsplit : ∑ j, a j * (z j - z' j) =
        a i * (z i - z' i) + ∑ j, (if j = i then 0 else a j * (z j - z' j)) := by
      have hj (j : S) : a j * (z j - z' j) = (if j = i then a j * (z j - z' j) else 0) +
          (if j = i then 0 else a j * (z j - z' j)) := by
        by_cases h' : j = i <;> simp [h']
      rw [Finset.sum_congr rfl (fun j _ ↦ hj j), Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hsplit]
    have hai : 0 ≤ 1 + h * a i := by
      have := hdiag i
      nlinarith [abs_le.mp this, hh.1]
    -- the off-diagonal terms
    set off : ℚ := (Svars.map fun j ↦
      if j = i then 0 else w i / w j * imag ((F i).slope B (.inl j))).sum
    have hoff : |(w i : ℝ) * ∑ j, (if j = i then 0 else a j * (z j - z' j))| ≤ off * φ := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm (j : S) : |(w i : ℝ) * (if j = i then 0 else a j * (z j - z' j))| ≤
          (((if j = i then 0 else w i / w j * imag ((F i).slope B (.inl j))) : ℚ) : ℝ) * φ := by
        by_cases hj : j = i
        · simp [hj]
        · simp only [hj, ↓reduceIte]
          push_cast
          have hm := abs_le_imag (hcb i (.inl j))
          have hcj := hcomp j
          have hwj := hw j
          have hwi := hw i
          calc |(w i : ℝ) * (a j * (z j - z' j))| =
                (w i / w j) * (|a j| * |(w j : ℝ) * (z j - z' j)|) := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos hwi, abs_of_pos hwj]
                field_simp
            _ ≤ (w i / w j) * (imag ((F i).slope B (.inl j)) * φ) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hm hcj (abs_nonneg _) ((abs_nonneg _).trans hm))
                  (div_nonneg hwi.le hwj.le)
            _ = _ := by ring
      refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ hφ0
      have hnn (j : S) : (0 : ℝ) ≤ (((if j = i then 0 else w i / w j *
          imag ((F i).slope B (.inl j))) : ℚ) : ℝ) := by
        by_cases hj : j = i
        · simp [hj]
        · simp only [hj, ↓reduceIte]
          push_cast
          exact mul_nonneg (div_nonneg (hw i).le (hw j).le)
            ((abs_nonneg _).trans (abs_le_imag (hcb i (.inl j))))
      refine (sum_le_list_sum hS hnn).trans (le_of_eq ?_)
      simp only [off, Rat.cast_list_sum, List.map_map]
      rfl
    have hrate : ((F i).slope B (.inl i)).2 + off ≤ μ := (hc i (hS i)).2
    have hai2 : a i ≤ ((F i).slope B (.inl i)).2 := (hcb i (.inl i)).2
    have hrateR : (((F i).slope B (.inl i)).2 : ℝ) + off ≤ μ := by exact_mod_cast hrate
    calc |(w i : ℝ) * (z i - z' i + h * (a i * (z i - z' i) +
          ∑ j, (if j = i then 0 else a j * (z j - z' j))))|
        = |(1 + h * a i) * ((w i : ℝ) * (z i - z' i)) +
            h * ((w i : ℝ) * ∑ j, (if j = i then 0 else a j * (z j - z' j)))| := by ring_nf
      _ ≤ (1 + h * a i) * |(w i : ℝ) * (z i - z' i)| +
            h * |(w i : ℝ) * ∑ j, (if j = i then 0 else a j * (z j - z' j))| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul (1 + h * a i), abs_mul h, abs_of_nonneg hai, abs_of_pos hh.1]
      _ ≤ (1 + h * a i) * φ + h * (off * φ) := by
          gcongr
          · exact hcomp i
          · exact hh.1.le
      _ ≤ (1 + h * μ) * φ := by
          have hk : a i + (off : ℝ) ≤ μ := by linarith
          nlinarith [mul_le_mul_of_nonneg_left hk (mul_nonneg hh.1.le hφ0)]
  rcases isEmpty_or_nonempty S with hS0 | ⟨⟨i0⟩⟩
  · have : weightMap w (z - z' + h • (fieldR F π z - fieldR F π z')) = 0 := Subsingleton.elim _ _
    rw [this, norm_zero]
    have : weightMap w (z - z') = 0 := Subsingleton.elim _ _
    rw [hφ, this, norm_zero, mul_zero]
  · have hnn : 0 ≤ (1 + h * μ) * φ := (abs_nonneg _).trans (hrow i0)
    exact (pi_norm_le_iff_of_nonneg hnn).mpr fun i ↦ by
      rw [Real.norm_eq_abs]; exact hrow i

end PieceData

end MindFormal
