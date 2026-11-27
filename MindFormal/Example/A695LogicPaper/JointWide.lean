import MindFormal.Example.A695LogicPaper.JointRaw
import MindFormal.Example.A695LogicPaper.WideChoice

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.WideRead
noncomputable section
open Matrix A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped NNReal BigOperators
variable {N : ℕ} [NeZero N]

private theorem decay_bound {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    Real.exp (-ν*a) ≤ ν⁻¹/a := by
  have hh : ν*a ≤ Real.exp (ν*a) := by linarith [Real.add_one_le_exp (ν*a)]
  have hi := (inv_le_inv₀ (Real.exp_pos (ν*a)) (mul_pos hν ha)).mpr hh
  rw [show -ν*a= -(ν*a) by ring,Real.exp_neg]
  simpa only [_root_.mul_inv_rev,div_eq_mul_inv,mul_comm] using hi

/-- The acquired read family shares all mind parameters and physical
calendars, while its received generator and occupancy may vary. -/
theorem joint_wide_choice {K : Type*} [Finite K] (k0 : K)
    (P : Parameters) (Qs : K → Generator (Fin N)) (ds : K → Fin N → ℝ)
    (hirs : ∀ k,(Qs k).Irreducible) (hds0 : ∀ k,ds k ᵥ* (Qs k).Q=0)
    (hdss : ∀ k,∑ i,ds k i=1) (hdposs : ∀ k i,0 < ds k i)
    (hg : P.activity.g < 1/4) (hσ : 8*((N:ℝ)+1) < P.activity.σ)
    (qs : K → ℝ≥0) (hqs : ∀ k,0 < (qs k:ℝ))
    (hcaps : ∀ k i,-(qs k:ℝ) ≤ (Qs k).Q i i)
    {γ errorGoal rGoal rawGoal qfail : ℝ} (hγ : 0 < γ) (heGoal : 0 < errorGoal)
    (hrGoal : 0 < rGoal) (hrawGoal : 0 < rawGoal) (hqfail : 0 < qfail) :
    ∃ Cs : (k : K) → TrainingRead (Qs k) (ds k),
      (∀ k,(Cs k).P=(Cs k0).P ∧ (Cs k).T=(Cs k0).T) ∧
      ∀ k,let C := Cs k; let Q := Qs k; let d := ds k; let q := qs k;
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
  obtain ⟨Cs,hcommon,hCs⟩ := joint_corner_read_raw k0 P Qs ds hirs hds0 hdss hdposs
    hg hσ qs hqs hcaps hγ hr (by linarith) hr hr (by linarith) hr (by linarith) hqfail
  refine ⟨Cs,hcommon,?_⟩
  intro k
  let C := Cs k
  obtain ⟨hCs,hCg,hCr,hCU,hν,hA,hceil,hM,hK1,hX,hLq,hH,hbq,hbw,
      hpositive,hgap,hδ,hwrite,hprice,hbx,hT,hKw,hDX⟩ := hCs k
  have hf := mul_le_mul_of_nonneg_left
    (force_four (N := N) C.P (U := C.P.activity.σ) (by norm_num : (0:ℝ) ≤ 3/2)
      (by norm_num : (0:ℝ) ≤ 4))
      (show 0 ≤ C.P.m*2 from mul_nonneg C.P.m_pos.le (by norm_num))
  have hsum : C.delta+C.P.m*2*PageReductions.Query.force
      (flat (N := N) C.P) (4*C.P.activity.σ) (3/2) 4+r ≤ 6*r := by
    nlinarith
  have hex : Real.exp (-C.P.activity.ν*a) ≤ r/a :=
    (decay_bound C.P.activity.ν_pos ha).trans
      (div_le_div_of_nonneg_right hν.le ha.le)
  have herror : error C ≤ r*K := by
    have heq : error C=
      ((3/2)*Real.exp (-C.P.activity.ν*a)+
        ((N:ℝ)*(N+1)*(3/2)*(C.delta+C.P.m*2*PageReductions.Query.force
          (flat (N := N) C.P) (4*C.P.activity.σ) (3/2) 4+r)/P.activity.σ+4*r)/a) := by
      simp only [C,error,hCs,hM,hK1,hX,hLq,hH,hbq,hbw,NNReal.coe_one,
        one_add_one_eq_two,mul_one,a]
    rw [heq]
    calc
      _ ≤ (3/2)*(r/a)+((N:ℝ)*(N+1)*(3/2)*(6*r)/P.activity.σ+4*r)/a := by
        gcongr
      _ = r*K := by dsimp [K]; field_simp; ring
  have hsmall : r*K < errorGoal := by
    have hh := (le_div_iff₀ (show 0 < 2*(K+1) by positivity)).mp hrerror
    nlinarith
  refine ⟨hCs,hCg,hCr,hCU,hν.trans_le hrr,hA,hceil,hpositive,hgap,
    herror.trans_lt hsmall,by linarith [hbx,hbq],hprice,hM,hK1,hX,hLq,hH,
    hbx,hT,hKw,hDX,?_⟩
  rw [hLq,hH,hX,hK1,hbw]
  norm_num only [NNReal.coe_one,one_add_one_eq_two]
  linarith

end
end MindFormal.A695LogicPaper.WideRead
