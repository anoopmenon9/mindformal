import MindFormal.Tools.A617Choice.TrainingAlgebra
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace MindFormal.A617Choice.Training
noncomputable section
open Finset
open scoped BigOperators

def uniformG (q : ℝ) : ℝ := (2 + q) / (2 * (1 + q) ^ 2)
def uniformC (q : ℝ) : ℝ := 2 / (2 + q)
def meanFactor (τ A x : ℝ) : ℝ := τ / A * (1 - Real.exp (-x))
def contrastFactor (τ A q x : ℝ) : ℝ :=
  τ * uniformC q / A * (1 - Real.exp (-uniformG q * x))

theorem factor_margin {τ A q x : ℝ} (hτ : 0 < τ) (hA : 0 < A)
    (hq : 0 < q) (hq4 : q ≤ 1 / 4) (hx : 0 < x)
    (hex : Real.exp (-uniformG q * x) ≤ q) :
    0 < meanFactor τ A x ∧ 0 < contrastFactor τ A q x ∧
      1 - 2 * q ≤ contrastFactor τ A q x / meanFactor τ A x := by
  have hq1 : q < 1 := by linarith
  have hC : 1 - q ≤ uniformC q := by
    apply (le_div_iff₀ (by positivity : 0 < 2 + q)).2
    nlinarith [sq_nonneg q]
  have hCpos : 0 < uniformC q := by dsimp [uniformC]; positivity
  have hp : 0 < τ / A := div_pos hτ hA
  have he1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hm : 0 < meanFactor τ A x := mul_pos hp (sub_pos.mpr he1)
  have hmu : meanFactor τ A x ≤ τ / A := by
    dsimp [meanFactor]
    nlinarith [Real.exp_pos (-x)]
  have hf : (1 - q) ^ 2 ≤ uniformC q * (1 - Real.exp (-uniformG q * x)) := by
    have h := mul_le_mul hC (show 1 - q ≤ 1 - Real.exp (-uniformG q * x) by linarith)
      (by linarith : 0 ≤ 1 - q) hCpos.le
    nlinarith
  have hlow : (1 - 2 * q) * (τ / A) ≤ contrastFactor τ A q x := by
    have h := mul_le_mul_of_nonneg_left hf hp.le
    calc
      _ ≤ (τ / A) * (1 - q) ^ 2 := by nlinarith [mul_nonneg hp.le (sq_nonneg q)]
      _ ≤ _ := by
        convert h using 1
        dsimp [contrastFactor]
        ring
  have hd : 0 < contrastFactor τ A q x :=
    mul_pos (div_pos (mul_pos hτ hCpos) hA) (by linarith)
  refine ⟨hm, hd, (le_div_iff₀ hm).2 ?_⟩
  exact (mul_le_mul_of_nonneg_left hmu (by linarith)).trans hlow

variable {I : Type*} [Fintype I] [Nonempty I]

/-- Any finite strictly positive two-kind target bank has nonnegative
finite delivered doses under one uniform reset reference. The two positive
learning doses are x and 2x. All means, covariance factors and contrast
response factors remain explicit; no actual-bank enclosure is assumed. -/
theorem finite_two_kind_doses {τ A : ℝ} (hτ : 0 < τ) (hA : 0 < A)
    (v : Fin 2 → I → ℝ) (hv : ∀ b i, 0 < v b i) :
    ∃ q x : ℝ, 0 < q ∧ 0 < x ∧ x ≠ 2 * x ∧
      let dose := fun b : Fin 2 ↦ if b = 0 then x else 2 * x
      let m := fun b ↦ meanFactor τ A (dose b)
      let c := fun b ↦ contrastFactor τ A q (dose b)
      (∀ b, 0 < m b ∧ 0 < c b) ∧
      (∀ b i, 0 ≤ inverseDose (m b) (c b) (v b) i) ∧
      ∀ b i, bank (m b) (c b) (inverseDose (m b) (c b) (v b)) i = v b i := by
  have hmpos (b) : 0 < mean (v b) := by
    apply div_pos _ (by exact_mod_cast Fintype.card_pos)
    exact Finset.sum_pos (fun i _ ↦ hv b i) Finset.univ_nonempty
  let S := ∑ p : Fin 2 × I, 4 * (1 + mean (v p.1)) / v p.1 p.2
  have hS : 0 ≤ S := Finset.sum_nonneg fun p _ ↦
    div_nonneg (by linarith [hmpos p.1]) (hv p.1 p.2).le
  let q := 1 / (4 + S)
  have hq : 0 < q := by dsimp [q]; positivity
  have hq4 : q ≤ 1 / 4 := by
    dsimp [q]
    apply (div_le_iff₀ (by positivity : 0 < 4 + S)).2
    linarith
  have hq1 : q < 1 := by linarith
  have hsmall (b i) : q * (4 * (1 + mean (v b))) < v b i := by
    have hi : 4 * (1 + mean (v b)) / v b i ≤ S := Finset.single_le_sum
      (f := fun p : Fin 2 × I ↦ 4 * (1 + mean (v p.1)) / v p.1 p.2)
      (fun p _ ↦ div_nonneg (by linarith [hmpos p.1]) (hv p.1 p.2).le)
      (Finset.mem_univ (b, i))
    have hh : q * (4 * (1 + mean (v b))) / v b i < 1 := by
      calc
        _ = (4 * (1 + mean (v b)) / v b i) / (4 + S) := by dsimp [q]; ring
        _ < 1 := (div_lt_one (by positivity)).2 (by linarith)
    exact (div_lt_one (hv b i)).mp hh
  have hG : 0 < uniformG q := by dsimp [uniformG]; positivity
  let x := Real.log (1 / q) / uniformG q
  have hx : 0 < x := div_pos (Real.log_pos ((one_lt_div hq).2 hq1)) hG
  have hex : Real.exp (-uniformG q * x) = q := by
    have hi : -uniformG q * x = -Real.log (1 / q) := by dsimp [x]; field_simp
    rw [hi, Real.exp_neg, Real.exp_log (by positivity)]
    simp
  have hex2 : Real.exp (-uniformG q * (2 * x)) ≤ q := by
    rw [show - uniformG q * (2 * x) = (-uniformG q * x) + (-uniformG q * x) by ring,
      Real.exp_add, hex]
    nlinarith
  let dose := fun b : Fin 2 ↦ if b = 0 then x else 2 * x
  let m := fun b ↦ meanFactor τ A (dose b)
  let c := fun b ↦ contrastFactor τ A q (dose b)
  have hf (b) : 0 < m b ∧ 0 < c b ∧ 1 - 2 * q ≤ c b / m b := by
    dsimp [m, c, dose]
    split_ifs
    · exact factor_margin hτ hA hq hq4 hx hex.le
    · exact factor_margin hτ hA hq hq4 (by linarith) hex2
  refine ⟨q, x, hq, hx, by linarith, fun b ↦ ⟨(hf b).1, (hf b).2.1⟩, ?_, ?_⟩
  · intro b i
    apply (inverse_nonnegative (hf b).1 (hf b).2.1 (v b) i).2
    have hh := mul_le_mul_of_nonneg_right (show 1 - c b / m b ≤ 2 * q by linarith [(hf b).2.2])
      (hmpos b).le
    have hs := hsmall b i
    have hp := mul_nonneg hq.le (hmpos b).le
    nlinarith
  · intro b i
    exact (inverse_bank (hf b).1.ne' (hf b).2.1.ne' (v b)).2 i

end
end MindFormal.A617Choice.Training
