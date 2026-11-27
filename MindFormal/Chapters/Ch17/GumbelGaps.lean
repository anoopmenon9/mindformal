import MindFormal.Chapters.Ch17.GumbelComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Independence.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Cast
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.GumbelComparison
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

/-- The common-scale Gumbel has no atoms; this follows from the exponential
change of variables on its probability-one positive support. -/
theorem gumbel_singleton {s : ℝ} (hs : 0 < s) (z : ℝ) : (gumbel s) {z} = 0 := by
  unfold gumbel
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton z)]
  change unitExp {x | -s*Real.log x = z} = 0
  have hn : ∀ᵐ x ∂unitExp, x ≠ Real.exp (-z/s) := by simp [ae_iff]
  have hh : ∀ᵐ x ∂unitExp, -s*Real.log x ≠ z := by
    filter_upwards [positive, hn] with x hx hne
    intro hz
    have hl : Real.log x = -z/s := by rw [eq_div_iff hs.ne']; nlinarith
    apply hne
    rw [← hl, Real.exp_log hx]
  simpa only [ae_iff, not_not, mem_preimage, mem_singleton_iff] using hh

/-- The two-option fixed-priority choice is exactly the closed logistic
half-line. Ties are included and then proved null separately. -/
theorem two_choice (u : Fin 2 → ℝ) : Quantal.winner u = 0 ↔ u 1 ≤ u 0 := by
  rw [Quantal.winner_eq_iff]
  constructor
  · exact fun h ↦ h.1 1
  · intro h
    refine ⟨?_, fun b _ ↦ Fin.zero_le b⟩
    intro b
    fin_cases b <;> simp_all

def logistic (s x : ℝ) : ℝ := 1/(1+Real.exp (-x/s))

theorem gap_cdf {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ((gumbel s).prod (gumbel s)).real {p | p.2-p.1 ≤ x} = logistic s x := by
  have hp := measurePreserving_piFinTwo (fun _ : Fin 2 ↦ gumbel s)
  have hm : MeasurableSet {p : ℝ × ℝ | p.2-p.1 ≤ x} := by measurability
  rw [← hp.map_eq, Measure.real, Measure.map_apply hp.measurable hm]
  have he : (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)) ⁻¹'
      {p : ℝ × ℝ | p.2-p.1 ≤ x} =
      {e : Fin 2 → ℝ | Quantal.winner (fun j ↦ (![x,0] : Fin 2 → ℝ) j+e j) = 0} := by
    ext e
    simp only [mem_preimage, MeasurableEquiv.piFinTwo_apply, mem_ofPred_eq, two_choice,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_add]
    constructor <;> intro h <;> linarith
  rw [he]
  change Quantal.response (Measure.pi (fun _ : Fin 2 ↦ gumbel s)) ![x,0] 0 = _
  rw [logit hs]
  change Real.exp (x/s)/(∑ j : Fin 2, Real.exp ((![x,0] : Fin 2 → ℝ) j/s)) = _
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zero_div, Real.exp_zero]
  unfold logistic
  rw [neg_div, Real.exp_neg]
  field_simp

theorem gap_atom {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ((gumbel s).prod (gumbel s)).real {p | p.2-p.1 = x} = 0 := by
  rw [product_event _ _ _ (by measurability)]
  change (∫ a, (gumbel s).real {b : ℝ | b-a = x} ∂gumbel s) = 0
  have he : (fun a ↦ (gumbel s).real {b : ℝ | b-a = x}) = fun _ ↦ (0 : ℝ) := by
    funext a
    have hh : {b : ℝ | b-a = x} = {x+a} := by ext b; simp only [mem_ofPred_eq, mem_singleton_iff]; constructor <;> intro h <;> linarith
    rw [hh, Measure.real, gumbel_singleton hs, ENNReal.toReal_zero]
  rw [he, integral_zero]

theorem gap_strict_cdf {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ((gumbel s).prod (gumbel s)).real {p | p.2-p.1 < x} = logistic s x := by
  have he : {p : ℝ × ℝ | p.2-p.1 < x} =
      {p | p.2-p.1 ≤ x} \ {p | p.2-p.1 = x} := by ext p; simp only [mem_ofPred_eq, mem_sdiff]; constructor <;> intro h <;> grind
  rw [he, measureReal_sdiff_null (gap_atom hs x), gap_cdf hs]

/-- The exact logistic derivative, obtained from the two-option law. -/
theorem logistic_deriv {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (logistic s) (Real.exp (-x/s)/(s*(1+Real.exp (-x/s))^2)) x := by
  have h := (((hasDerivAt_id x).neg.div_const s).exp.const_add 1).inv
    (by positivity : 1+Real.exp (-x/s) ≠ 0)
  have hf : logistic s = (fun t : ℝ ↦ (1+Real.exp (-t/s))⁻¹) := by
    funext t; simp [logistic, one_div]
  rw [hf]
  convert h using 1
  · rfl
  · dsimp
    field_simp

theorem logistic_deriv_bound {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ‖deriv (logistic s) x‖ ≤ 1/(4*s) := by
  rw [(logistic_deriv hs x).deriv, Real.norm_eq_abs, abs_of_pos (by positivity)]
  apply (div_le_div_iff₀ (by positivity : 0 < s*(1+Real.exp (-x/s))^2) (by positivity : 0 < 4*s)).mpr
  nlinarith [sq_nonneg (Real.exp (-x/s)-1)]

theorem logistic_lipschitz {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    |logistic s y-logistic s x| ≤ (1/(4*s))*|y-x| := by
  simpa only [Real.norm_eq_abs] using
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun a _ ↦ (logistic_deriv hs a).differentiableAt)
      (fun a _ ↦ logistic_deriv_bound hs a) (mem_univ x) (mem_univ y)

/-- A pair strip of width four epsilon has mass at most epsilon/scale,
including its boundary and at every center. -/
theorem pair_strip {s ε : ℝ} (hs : 0 < s) (hε : 0 ≤ ε) (center : ℝ) :
    ((gumbel s).prod (gumbel s)).real {p | |p.2-p.1-center| ≤ 2*ε} ≤ ε/s := by
  have hsub : {p : ℝ × ℝ | p.2-p.1 < center-2*ε} ⊆
      {p | p.2-p.1 ≤ center+2*ε} := by intro p hp; dsimp at *; linarith
  have he : {p : ℝ × ℝ | |p.2-p.1-center| ≤ 2*ε} =
      {p | p.2-p.1 ≤ center+2*ε} \ {p | p.2-p.1 < center-2*ε} := by
    ext p; simp only [mem_ofPred_eq, mem_sdiff, not_lt, abs_le]; constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  rw [he, measureReal_sdiff hsub (by measurability), gap_cdf hs, gap_strict_cdf hs]
  have h := logistic_lipschitz hs (center-2*ε) (center+2*ε)
  have ha : |(center+2*ε)-(center-2*ε)| = 4*ε := by rw [abs_of_nonneg (by linarith)]; ring
  rw [ha] at h
  have hb : (1/(4*s))*(4*ε) = ε/s := by field_simp
  exact (le_abs_self _).trans (h.trans_eq hb)

/-- Distinct coordinates of the calibrated finite product retain their
unconditional two-coordinate product law. -/
theorem pair_law {A : Type*} [Fintype A] (s : ℝ) {i j : A} (hij : i ≠ j) :
    (Measure.pi (fun _ : A ↦ gumbel s)).map (fun e ↦ (e i,e j)) =
      (gumbel s).prod (gumbel s) := by
  have hi := iIndepFun_pi (μ := fun _ : A ↦ gumbel s) (X := fun _ ↦ id)
    (fun _ ↦ aemeasurable_id)
  have hp := (hi.indepFun hij).map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
  simpa only [(measurePreserving_eval (fun _ : A ↦ gumbel s) i).map_eq,
    (measurePreserving_eval (fun _ : A ↦ gumbel s) j).map_eq] using hp

/-- The finite unordered-pair danger event used in (3.6). -/
def nearTie {A : Type*} [LinearOrder A] (b e : A → ℝ) (ε : ℝ) : Prop :=
  ∃ i j, i < j ∧ |(b i+e i)-(b j+e j)| ≤ 2*ε

theorem nearTie_measurable {A : Type*} [Finite A] [LinearOrder A]
    (b : A → ℝ) (ε : ℝ) : MeasurableSet {e | nearTie b e ε} := by
  unfold nearTie
  measurability

theorem coordinate_strip {A : Type*} [Fintype A] [LinearOrder A]
    {s ε : ℝ} (hs : 0 < s) (hε : 0 ≤ ε) (b : A → ℝ) {i j : A} (hij : i ≠ j) :
    (Measure.pi (fun _ : A ↦ gumbel s)).real
      {e | |(b i+e i)-(b j+e j)| ≤ 2*ε} ≤ ε/s := by
  have hm : MeasurableSet {p : ℝ × ℝ | |p.2-p.1-(b i-b j)| ≤ 2*ε} := by measurability
  have hp := pair_strip hs hε (b i-b j)
  rw [← pair_law s hij, Measure.real, Measure.map_apply (by fun_prop) hm] at hp
  convert hp using 1
  apply congrArg (Measure.real _)
  ext e
  change (|(b i+e i)-(b j+e j)| ≤ 2*ε) ↔ |e j-e i-(b i-b j)| ≤ 2*ε
  have he : e j-e i-(b i-b j) = -((b i+e i)-(b j+e j)) := by ring
  rw [he, abs_neg]

/-- Summing the sharp strip price over all unordered pairs gives the exact
J(J-1)/2 coefficient, without conditioning on native enclosure success. -/
theorem nearTie_probability {A : Type*} [Fintype A] [LinearOrder A]
    {s ε : ℝ} (hs : 0 < s) (hε : 0 ≤ ε) (b : A → ℝ) :
    (Measure.pi (fun _ : A ↦ gumbel s)).real {e | nearTie b e ε} ≤
      ((Fintype.card A : ℝ)*((Fintype.card A : ℝ)-1)/2)*(ε/s) := by
  let pairs : Finset (A × A) := Finset.univ.filter (fun p ↦ p.1 < p.2)
  let strip := fun p : A × A ↦ {e : A → ℝ | |(b p.1+e p.1)-(b p.2+e p.2)| ≤ 2*ε}
  have he : {e | nearTie b e ε} = ⋃ p ∈ pairs, strip p := by
    ext e
    simp only [nearTie, mem_ofPred_eq, mem_iUnion, pairs, Finset.mem_filter,
      Finset.mem_univ, true_and, strip]
    constructor
    · rintro ⟨i,j,hij,h⟩; exact ⟨(i,j),hij,h⟩
    · rintro ⟨⟨i,j⟩,hij,h⟩; exact ⟨i,j,hij,h⟩
  have hc : pairs.card = (Fintype.card A).choose 2 := by
    convert (Finset.card_product_filter_lt (s := (Finset.univ : Finset A))) using 1
    · congr 1
      ext p
      simp [pairs]
    · simp
  rw [he]
  calc
    _ ≤ ∑ p ∈ pairs, (Measure.pi (fun _ : A ↦ gumbel s)).real (strip p) :=
      measureReal_biUnion_finset_le pairs strip
    _ ≤ ∑ _p ∈ pairs, ε/s := by
      apply Finset.sum_le_sum
      intro p hp
      exact coordinate_strip hs hε b (Finset.mem_filter.mp hp).2.ne
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, hc, Nat.cast_choose_two]

/-- Formula (3.5) with an arbitrary nonempty finite index size. -/
theorem logit_finite {N : ℕ} [Nonempty (Fin N)] {s : ℝ} (hs : 0 < s)
    (b : Fin N → ℝ) (i : Fin N) :
    Quantal.response (Measure.pi (fun _ : Fin N ↦ gumbel s)) b i =
      Real.exp (b i/s)/(∑ j, Real.exp (b j/s)) := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n => exact logit hs b i

/-- Outside the pair strips the computed maximum has a strict 2-epsilon
gap against every competitor, so the native margin is derived. -/
theorem strict_gap {A : Type*} [Fintype A] [Nonempty A] [LinearOrder A]
    {b e : A → ℝ} {ε : ℝ} (h : ¬nearTie b e ε) (j : A)
    (hj : j ≠ Quantal.winner (fun a ↦ b a+e a)) :
    2*ε < (b (Quantal.winner (fun a ↦ b a+e a))+e (Quantal.winner (fun a ↦ b a+e a))) -
      (b j+e j) := by
  let w := Quantal.winner (fun a ↦ b a+e a)
  have hm : b j+e j ≤ b w+e w := Quantal.winner_max (fun a ↦ b a+e a) j
  have hab : ¬ |(b w+e w)-(b j+e j)| ≤ 2*ε := by
    intro ha
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · exact h ⟨j,w,hlt,by rwa [abs_sub_comm]⟩
    · exact h ⟨w,j,hgt,ha⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hm)] at hab
  exact lt_of_not_ge hab

end
end MindFormal.GumbelComparison
