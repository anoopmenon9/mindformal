import MindFormal.Example.A695LogicPaper.WideRead
import MindFormal.Example.A652Semantic.RawCorner

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.WideRead
noncomputable section
open Matrix A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped NNReal BigOperators
variable {N : ℕ} [NeZero N]

omit [NeZero N] in
theorem force_four (P : Parameters) {U X K : ℝ}
    (hX : 0 ≤ X) (hK : 0 ≤ K) :
    PageReductions.Query.force (flat (N := N) P) (4*U) X K ≤
      4*PageReductions.Query.force (flat (N := N) P) U X K := by
  have hβ := P.β_pos
  have hβ1 := P.β_lt_one
  have hβ0 : 0 ≤ 1-P.β := by linarith
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have hloss : 0 ≤ PageReductions.Query.loss (flat (N := N) P) X := by
    unfold PageReductions.Query.loss
    change 0 ≤ (1-P.β)*N*X^2+P.β*X
    positivity
  change X*((1-P.β)*(4*U)+P.β*X)+
    PageReductions.Query.loss (flat (N := N) P) X*K ≤
    4*(X*((1-P.β)*U+P.β*X)+PageReductions.Query.loss (flat (N := N) P) X*K)
  nlinarith [mul_nonneg hloss hK,mul_nonneg hβ.le (sq_nonneg X)]

private theorem exp_bound {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    Real.exp (-ν*a) ≤ ν⁻¹/a := by
  have hh : ν*a ≤ Real.exp (ν*a) := by linarith [Real.add_one_le_exp (ν*a)]
  have hi := (inv_le_inv₀ (Real.exp_pos (ν*a)) (mul_pos hν ha)).mpr hh
  rw [show -ν*a= -(ν*a) by ring,Real.exp_neg]
  simpa only [_root_.mul_inv_rev,div_eq_mul_inv,mul_comm] using hi

set_option maxHeartbeats 800000 in
-- The output retains the complete finite acquisition and continuation fields.
/-- Finite acquisition pays a three-copy display without removing any
of the continuing relation writes. The same parameters serve all words. -/
theorem finite_choice (P : Parameters) (Q : Generator (Fin N))
    (hir : Q.Irreducible) (d : Fin N → ℝ) (hd : d ᵥ* Q.Q=0)
    (hds : ∑ i,d i=1) (hdpos : ∀ i,0 < d i)
    (hg : P.activity.g < 1/4) (hσ : 8*((N:ℝ)+1) < P.activity.σ)
    (q : ℝ≥0) (hq : 0 < (q:ℝ)) (hcap : ∀ i,-(q:ℝ) ≤ Q.Q i i)
    {γ errorGoal rGoal rawGoal qfail : ℝ} (hγ : 0 < γ) (heGoal : 0 < errorGoal)
    (hrGoal : 0 < rGoal) (hrawGoal : 0 < rawGoal) (hqfail : 0 < qfail) :
    ∃ C : TrainingRead Q d,
      C.P.activity.σ=P.activity.σ ∧ C.P.activity.g=P.activity.g ∧ C.P.rate=P.rate ∧
      C.D.U=C.P.activity.ν ∧ C.P.activity.ν⁻¹ < rGoal ∧
      (1-P.activity.g)/2 < amplitude C.P C.D.U ∧
      learnedCeiling C.P Q d C.D.U < 2 ∧
      (∀ i j,0 < C.G i j) ∧
      (∀ i j,|C.G i j-bindingRow Q d (amplitude C.P C.D.U) C.P.rate i j| < γ) ∧
      error C < errorGoal ∧ C.D.bx+C.J.bq < rawGoal ∧ C.price q < qfail ∧
      C.J.M=2 ∧ C.J.K1=4 ∧ C.J.X=3/2 ∧ C.J.Lq=1 ∧ C.J.H=1 ∧
      C.D.bx=C.P.activity.ν⁻¹ ∧ 1 < (C.T:ℝ) ∧ C.D.Kw=3 ∧ C.D.X=3/2 ∧
      learnedCeiling C.P Q d C.D.U+C.delta+
        C.P.m*(C.J.Lq+C.J.H)*PageReductions.Query.force (flat (N := N) C.P)
          (4*C.P.activity.σ) C.J.X C.J.K1+C.J.bw < C.J.K1 := by
  have hσ0 := P.activity.σ_pos
  let a := 1-PageReductions.Query.rate N P.activity.σ 2
  have ha : 0 < a := by
    apply sub_pos.mpr
    apply (div_lt_one P.activity.σ_pos).mpr
    linarith
  let K : ℝ := (3/2+9*(N:ℝ)*(N+1)/P.activity.σ+4)/a
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let r := min rGoal (min (rawGoal/4) (min (1/16) (errorGoal/(2*(K+1)))))
  have hr : 0 < r := by dsimp [r]; positivity
  have hrr : r ≤ rGoal := min_le_left _ _
  have hraw : r ≤ rawGoal/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hr16 : r ≤ 1/16 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrerror : r ≤ errorGoal/(2*(K+1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨C,hCs,hCg,hCr,hCU,hν,hA,hceil,hM,hK1,hX,hLq,hH,hbq,hbw,
      hpositive,hgap,hδ,hwrite,hprice,hbx,hT,hKw,hDX⟩ :=
    A652Semantic.finite_corner_read_raw P Q hir d hd hds hdpos hg hσ q hq hcap
      hγ hr (by linarith) hr hr (by linarith) hr (by linarith) hqfail
  have hf := mul_le_mul_of_nonneg_left
    (force_four (N := N) C.P (U := C.P.activity.σ) (by norm_num : (0:ℝ) ≤ 3/2)
      (by norm_num : (0:ℝ) ≤ 4))
      (show 0 ≤ C.P.m*2 from mul_nonneg C.P.m_pos.le (by norm_num))
  have hsum : C.delta+C.P.m*2*PageReductions.Query.force
      (flat (N := N) C.P) (4*C.P.activity.σ) (3/2) 4+r ≤ 6*r := by
    nlinarith
  have hex : Real.exp (-C.P.activity.ν*a) ≤ r/a :=
    (exp_bound C.P.activity.ν_pos ha).trans
      (div_le_div_of_nonneg_right hν.le ha.le)
  have herror : error C ≤ r*K := by
    have heq : error C=
      ((3/2)*Real.exp (-C.P.activity.ν*a)+
        ((N:ℝ)*(N+1)*(3/2)*(C.delta+C.P.m*2*PageReductions.Query.force
          (flat (N := N) C.P) (4*C.P.activity.σ) (3/2) 4+r)/P.activity.σ+4*r)/a) := by
      simp only [error,hCs,hM,hK1,hX,hLq,hH,hbq,hbw,NNReal.coe_one,
        one_add_one_eq_two,mul_one,a]
    rw [heq]
    calc
      _ ≤ (3/2)*(r/a)+((N:ℝ)*(N+1)*(3/2)*(6*r)/P.activity.σ+4*r)/a := by
        gcongr
      _ = r*K := by dsimp [K]; field_simp; ring
  have hsmall : r*K < errorGoal := by
    have hh := (le_div_iff₀ (show 0 < 2*(K+1) by positivity)).mp hrerror
    nlinarith
  refine ⟨C,hCs,hCg,hCr,hCU,hν.trans_le hrr,hA,hceil,hpositive,hgap,
    herror.trans_lt hsmall,by linarith [hbx,hbq],hprice,hM,hK1,hX,hLq,hH,
    hbx,hT,hKw,hDX,?_⟩
  rw [hLq,hH,hX,hK1,hbw]
  norm_num only [NNReal.coe_one,one_add_one_eq_two]
  linarith

end
end MindFormal.A695LogicPaper.WideRead
