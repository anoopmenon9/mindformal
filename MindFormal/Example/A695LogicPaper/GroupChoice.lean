import MindFormal.Example.A695LogicPaper.GroupParameters
import MindFormal.Example.A695LogicPaper.GroupAcquisition
import MindFormal.Example.A695LogicPaper.NeutralRead

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Grouped
noncomputable section
open A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped NNReal
variable {G J : ℕ} [NeZero G] [NeZero J]

private theorem exp_bound {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    Real.exp (-ν*a) ≤ ν⁻¹/a := by
  have hh : ν*a ≤ Real.exp (ν*a) := by linarith [Real.add_one_le_exp (ν*a)]
  have hi := (inv_le_inv₀ (Real.exp_pos (ν*a)) (mul_pos hν ha)).mpr hh
  rw [show -ν*a= -(ν*a) by ring,Real.exp_neg]
  simpa only [mul_inv_rev,div_eq_mul_inv,mul_comm] using hi

/-- The same acquired mind pays an arbitrarily small finite read and raw
innovation budget. Its bank is constructed from the two-rate episode
statistics. Learning and both query writers remain positive throughout. -/
theorem finite_read_choice (m : ℕ) {σ g γ rGoal rawGoal qfail : ℝ}
    (hσ : 0 < σ) (hg : 0 < g) (hγ : 0 < γ)
    (B : PrimitiveBudget (G := G) (J := J) m σ g γ)
    (hrGoal : 0 < rGoal) (hrawGoal : 0 < rawGoal) (hqfail : 0 < qfail) :
    ∃ fast slow : ℝ,∃ hf : 0 < fast,∃ hs : 0 < slow,
    ∃ C : TrainingRead (generator (G := G) (J := J) hf hs)
        (occupancy (G := G) (J := J)),
      C.P.activity.σ=σ ∧ C.P.activity.g=g ∧ C.P.rate=1 ∧
      C.D.U=C.P.activity.ν ∧ C.P.activity.ν⁻¹ < rGoal ∧
      (3/8:ℝ) ≤ amplitude C.P C.D.U ∧ amplitude C.P C.D.U ≤ 1 ∧
      (∀ i j,0 < C.G i j) ∧
      (∀ i j,|C.G i j-amplitude C.P C.D.U*within (G := G) (J := J) i j| < γ) ∧
      NativeRead.error C < bar (J := J) (amplitude C.P C.D.U) σ m/16 ∧
      C.D.bx+C.J.bq < rawGoal ∧
      C.price ⟨fast+slow,by positivity⟩ < qfail ∧
      C.J.M=2 ∧ C.J.K1=4 ∧ C.J.X=3/2 ∧ C.J.Lq=1 ∧ C.J.H=1 ∧
      C.D.bx=C.P.activity.ν⁻¹ ∧ 1 < (C.T:ℝ) ∧ C.D.Kw=3 ∧ C.D.X=3/2 := by
  let P := baseParameters σ g hσ hg (by linarith [B.cutoff])
  let L := PageReductions.Query.rate (G*J) σ 2
  have hL0 : 0 ≤ L := by dsimp [L,PageReductions.Query.rate]; positivity
  have hL : L < 1 := by
    dsimp [L,PageReductions.Query.rate]
    apply (div_lt_one hσ).mpr
    linarith [B.sigma]
  let a := 1-L
  have ha : 0 < a := by dsimp [a]; linarith
  let K : ℝ := (3/2)/a+((9/2)*(G*J:ℕ)*((G*J:ℕ)+1:ℝ)/σ+4)/a
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let α0 := bar (J := J) (3/8) σ m
  have hJ : 0 < (J:ℝ) := Nat.cast_pos.mpr (NeZero.pos J)
  have hα0 : 0 < α0 := by dsimp [α0,bar]; positivity
  let r := min rGoal (min (rawGoal/4) (min (1/16) (α0/(64*(K+1)))))
  have hr : 0 < r := by dsimp [r]; positivity
  have hrr : r ≤ rGoal := min_le_left _ _
  have hraw : r ≤ rawGoal/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hr16 : r ≤ 1/16 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrread : r ≤ α0/(64*(K+1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨fast,slow,hf,hs,C,hCs,hCg,hCr,hCU,hν,hA,hceil,hM,hK1,hX,hLq,hH,hbq,hbw,
      hpositive,hgap,hδ,hwrite,hprice,hbx,hT,hKw,hDX⟩ := finite_acquisition
    (G := G) (J := J) P B.cutoff B.sigma hγ hr (by linarith) hr hr (by linarith)
      hr (by linarith) hqfail
  change C.P.activity.σ=σ at hCs
  change C.P.activity.g=g at hCg
  change C.P.rate=1 at hCr
  have hAlow : (3/8:ℝ) ≤ amplitude C.P C.D.U := by
    change (1-g)/2 < amplitude C.P C.D.U at hA
    linarith [B.cutoff]
  have hAhigh : amplitude C.P C.D.U ≤ 1 := by
    have hh : C.D.U/(C.P.activity.σ+C.D.U) < 1 :=
      (div_lt_one (add_pos C.P.activity.σ_pos C.D.U_pos)).mpr
        (by linarith [C.P.activity.σ_pos])
    dsimp [amplitude]
    linarith [C.P.activity.g_pos]
  have hex : Real.exp (-C.P.activity.ν*a) ≤ r/a :=
    (exp_bound C.P.activity.ν_pos ha).trans
      (div_le_div_of_nonneg_right hν.le ha.le)
  have hsum : C.delta+C.P.m*2*PageReductions.Query.force
      (flat (N := G*J) C.P) σ (3/2) 4+r ≤ 3*r := by
    rw [hCs] at hwrite
    linarith
  have hread : NativeRead.error C ≤ r*K := by
    have heq : NativeRead.error C=
        (3/2)*Real.exp (-C.P.activity.ν*a)+
        ((G*J:ℕ)*((G*J:ℕ)+1:ℝ)*(3/2)*(C.delta+C.P.m*2*
          PageReductions.Query.force (flat (N := G*J) C.P) σ (3/2) 4+r)/σ+4*r)/a := by
      simp only [NativeRead.error,hCs,hX,hK1,hM,hLq,hH,hbq,hbw,NNReal.coe_one,
        one_add_one_eq_two,mul_one,a,L]
    rw [heq]
    calc
      _ ≤ (3/2)*(r/a)+
          ((G*J:ℕ)*((G*J:ℕ)+1:ℝ)*(3/2)*(3*r)/σ+4*r)/a := by gcongr
      _ = r*K := by dsimp [K]; ring
  have hreadsmall : r*K < α0/16 := by
    have hh := (le_div_iff₀ (show 0 < 64*(K+1) by positivity)).mp hrread
    nlinarith
  have hbarmono := bar_mono (J := J) hσ m hAlow
  refine ⟨fast,slow,hf,hs,C,hCs,hCg,hCr,hCU,hν.trans_le hrr,hAlow,hAhigh,
    hpositive,hgap,(hread.trans_lt hreadsmall).trans_le ?_,?_,hprice,
    hM,hK1,hX,hLq,hH,hbx,hT,hKw,hDX⟩
  · exact div_le_div_of_nonneg_right hbarmono (by norm_num)
  · linarith [hbx,hbq]

end
end MindFormal.A695LogicPaper.Grouped
