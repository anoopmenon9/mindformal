import MindFormal.Tools.ActivityConvolution
import Mathlib.Analysis.Calculus.Deriv.Prod

set_option linter.style.header false

/-! CT1's full affine block row, reused from the installed RowSolutions
calculation in an Example-independent layer. No bank or path is reset. -/
namespace MindFormal.AstraCarried
noncomputable section
open Set Finset
open scoped BigOperators
variable {N : ℕ}

/-- (C1): the linear part of II's held row equation, w ↦ −m(ζa(aᵀw)+βa_iw), ζ=1−β. -/
def coholdLoss (m β ai : ℝ) (a : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w j ↦ -(m * ((1 - β) * a j * ∑ l, a l * w l + β * ai * w j))
      map_add' := fun w w' ↦ by
        funext j
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c w ↦ by
        funext j
        have : ∑ l, a l * (c * w l) = c * ∑ l, a l * w l := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, this]
        ring }

theorem coholdLoss_apply (m β ai : ℝ) (a w : Fin N → ℝ) (j : Fin N) :
    coholdLoss m β ai a w j = -(m * ((1 - β) * a j * ∑ l, a l * w l + β * ai * w j)) := rfl

/-- (C1): the source of II's held row equation, m(ζU+βa_i)a. -/
def coholdSource (m β U ai : ℝ) (a : Fin N → ℝ) : Fin N → ℝ :=
  fun j ↦ m * ((1 - β) * U + β * ai) * a j

/-- (C1): the closed row w(t)=e^{−mβa_it}Q_aw⁰+e^{−md_it}P_aw⁰+(1−e^{−md_it})k_ia, with
d_i=ζ‖a‖²+βa_i, k_i=(ζU+βa_i)/d_i and P_aw⁰=((aᵀw⁰)/‖a‖²)a. -/
def coholdRow (m β U ai : ℝ) (a w0 : Fin N → ℝ) (t : ℝ) : Fin N → ℝ :=
  fun j ↦ Real.exp (-(m * β * ai * t)) *
      (w0 j - (∑ l, a l * w0 l) / (∑ l, a l ^ 2) * a j) +
    Real.exp (-(m * ((1 - β) * ∑ l, a l ^ 2 + β * ai) * t)) *
      ((∑ l, a l * w0 l) / (∑ l, a l ^ 2) * a j) +
    (1 - Real.exp (-(m * ((1 - β) * ∑ l, a l ^ 2 + β * ai) * t))) *
      (((1 - β) * U + β * ai) / ((1 - β) * ∑ l, a l ^ 2 + β * ai)) * a j

theorem coholdRow_dot (m β U ai : ℝ) (a w0 : Fin N → ℝ) (t : ℝ) (hA : 0 < ∑ l, a l ^ 2) :
    ∑ l, a l * coholdRow m β U ai a w0 t l =
      Real.exp (-(m * ((1 - β) * ∑ l, a l ^ 2 + β * ai) * t)) * ∑ l, a l * w0 l +
      (1 - Real.exp (-(m * ((1 - β) * ∑ l, a l ^ 2 + β * ai) * t))) *
        (((1 - β) * U + β * ai) / ((1 - β) * ∑ l, a l ^ 2 + β * ai)) * ∑ l, a l ^ 2 := by
  set A2 := ∑ l, a l ^ 2
  set S := ∑ l, a l * w0 l
  set e1 := Real.exp (-(m * β * ai * t))
  set e2 := Real.exp (-(m * ((1 - β) * A2 + β * ai) * t))
  set k := ((1 - β) * U + β * ai) / ((1 - β) * A2 + β * ai)
  have h : ∀ l, a l * coholdRow m β U ai a w0 t l =
      e1 * (a l * w0 l - S / A2 * a l ^ 2) + e2 * (S / A2) * a l ^ 2 + (1 - e2) * k * a l ^ 2 :=
    fun l ↦ by simp only [coholdRow]; ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hS : ∑ x, a x * w0 x = S := rfl
  have hA2 : ∑ i, a i ^ 2 = A2 := rfl
  rw [hS, hA2]
  field_simp
  ring

theorem coholdRow_zero (m β U ai : ℝ) (a w0 : Fin N → ℝ) : coholdRow m β U ai a w0 0 = w0 := by
  funext j
  simp [coholdRow]

/-- (C1): the closed row solves II's held row equation ẇ=𝖧w+𝐝 with 𝖧 the loss and 𝐝 the source, when
‖a‖²>0 and d_i ≠ 0. -/
theorem coholdRow_hasDerivAt (m β U ai : ℝ) (a w0 : Fin N → ℝ) (t : ℝ) (hA : 0 < ∑ l, a l ^ 2)
    (hd : (1 - β) * ∑ l, a l ^ 2 + β * ai ≠ 0) :
    HasDerivAt (coholdRow m β U ai a w0)
      (coholdLoss m β ai a (coholdRow m β U ai a w0 t) + coholdSource m β U ai a) t := by
  rw [hasDerivAt_pi]
  intro j
  set A2 := ∑ l, a l ^ 2
  set S := ∑ l, a l * w0 l
  set d := (1 - β) * A2 + β * ai
  set k := ((1 - β) * U + β * ai) / d
  have h1 : HasDerivAt (fun t ↦ Real.exp (-(m * β * ai * t))) (-(m * β * ai) *
      Real.exp (-(m * β * ai * t))) t := by
    have := ((hasDerivAt_id t).const_mul (-(m * β * ai))).exp
    convert this using 1
    · funext s; simp only [id]; ring_nf
    · simp only [id]; ring_nf
  have h2 : HasDerivAt (fun t ↦ Real.exp (-(m * d * t))) (-(m * d) *
      Real.exp (-(m * d * t))) t := by
    have := ((hasDerivAt_id t).const_mul (-(m * d))).exp
    convert this using 1
    · funext s; simp only [id]; ring_nf
    · simp only [id]; ring_nf
  have hfun : (fun t ↦ coholdRow m β U ai a w0 t j) = fun t ↦
      Real.exp (-(m * β * ai * t)) * (w0 j - S / A2 * a j) +
        Real.exp (-(m * d * t)) * (S / A2 * a j) + (1 - Real.exp (-(m * d * t))) * k * a j := by
    funext s; rfl
  have hrow := ((h1.mul_const (w0 j - S / A2 * a j)).add (h2.mul_const (S / A2 * a j))).add
      (((h2.const_sub 1).mul_const k).mul_const (a j))
  rw [hfun]
  refine hrow.congr_deriv ?_
  rw [Pi.add_apply, coholdLoss_apply, coholdRow_dot m β U ai a w0 t hA]
  have hk : (1 - β) * U + β * ai = k * d := by
    simp only [k]; field_simp
  have hS : ∑ x, a x * w0 x = S := rfl
  have hA2 : ∑ i, a i ^ 2 = A2 := rfl
  simp only [coholdSource, coholdRow, hS, hA2]
  change _ = -(m * (((1 - β) * a j * (Real.exp (-(m * d * t)) * S + (1 - Real.exp (-(m * d * t))) *
    k * A2)) + β * ai * (Real.exp (-(m * β * ai * t)) * (w0 j - S / A2 * a j) +
      Real.exp (-(m * d * t)) * (S / A2 * a j) + (1 - Real.exp (-(m * d * t))) * k * a j))) +
    m * ((1 - β) * U + β * ai) * a j
  rw [hk]
  have hA2' : A2 ≠ 0 := hA.ne'
  field_simp
  simp only [d]
  ring

end
end MindFormal.AstraCarried
