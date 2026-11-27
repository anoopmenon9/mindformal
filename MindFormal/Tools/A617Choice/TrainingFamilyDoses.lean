import MindFormal.Tools.A617Choice.TrainingDoses

set_option linter.style.header false

namespace MindFormal.A617Choice.Training
noncomputable section
open Finset
open scoped BigOperators
variable {I J : Type*} [Fintype I] [Nonempty I] [Finite J]

/-- Any finite strictly positive two-kind target bank has nonnegative
finite delivered doses under one uniform reset reference. The two positive
learning doses are x and 2x. All means, covariance factors and contrast
response factors remain explicit; no actual-bank enclosure is assumed. -/
theorem finite_family_two_kind_doses {τ A : ℝ} (hτ : 0 < τ) (hA : 0 < A)
    (v : J → Fin 2 → I → ℝ) (hv : ∀ j b i, 0 < v j b i) :
    ∃ q x : ℝ, 0 < q ∧ 0 < x ∧ x ≠ 2 * x ∧
      let dose := fun b : Fin 2 ↦ if b = 0 then x else 2 * x
      let m := fun b ↦ meanFactor τ A (dose b)
      let c := fun b ↦ contrastFactor τ A q (dose b)
      (∀ b, 0 < m b ∧ 0 < c b) ∧
      (∀ j b i, 0 ≤ inverseDose (m b) (c b) (v j b) i) ∧
      ∀ j b i, bank (m b) (c b) (inverseDose (m b) (c b) (v j b)) i = v j b i := by
  let := Fintype.ofFinite J
  have hmpos (j b) : 0 < mean (v j b) := by
    apply div_pos _ (by exact_mod_cast Fintype.card_pos)
    exact Finset.sum_pos (fun i _ ↦ hv j b i) Finset.univ_nonempty
  let S := ∑ p : J × Fin 2 × I, 4 * (1 + mean (v p.1 p.2.1)) / v p.1 p.2.1 p.2.2
  have hS : 0 ≤ S := Finset.sum_nonneg fun p _ ↦
    div_nonneg (by linarith [hmpos p.1 p.2.1]) (hv p.1 p.2.1 p.2.2).le
  let q := 1 / (4 + S)
  have hq : 0 < q := by dsimp [q]; positivity
  have hq4 : q ≤ 1 / 4 := by
    dsimp [q]
    apply (div_le_iff₀ (by positivity : 0 < 4 + S)).2
    linarith
  have hq1 : q < 1 := by linarith
  have hsmall (j b i) : q * (4 * (1 + mean (v j b))) < v j b i := by
    have hi : 4 * (1 + mean (v j b)) / v j b i ≤ S := Finset.single_le_sum
      (f := fun p : J × Fin 2 × I ↦ 4 * (1 + mean (v p.1 p.2.1)) / v p.1 p.2.1 p.2.2)
      (fun p _ ↦ div_nonneg (by linarith [hmpos p.1 p.2.1]) (hv p.1 p.2.1 p.2.2).le)
      (Finset.mem_univ (j, b, i))
    have hh : q * (4 * (1 + mean (v j b))) / v j b i < 1 := by
      calc
        _ = (4 * (1 + mean (v j b)) / v j b i) / (4 + S) := by dsimp [q]; ring
        _ < 1 := (div_lt_one (by positivity)).2 (by linarith)
    exact (div_lt_one (hv j b i)).mp hh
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
  · intro j b i
    apply (inverse_nonnegative (hf b).1 (hf b).2.1 (v j b) i).2
    have hh := mul_le_mul_of_nonneg_right (show 1 - c b / m b ≤ 2 * q by linarith [(hf b).2.2])
      (hmpos j b).le
    have hs := hsmall j b i
    have hp := mul_nonneg hq.le (hmpos j b).le
    nlinarith
  · intro j b i
    exact (inverse_bank (hf b).1.ne' (hf b).2.1.ne' (v j b)).2 i


end
end MindFormal.A617Choice.Training
