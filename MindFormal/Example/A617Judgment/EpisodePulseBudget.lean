import MindFormal.Example.A617Judgment.EpisodeTwoPulseBalanced
import MindFormal.Example.A617Judgment.EpisodeReadNonnegative
set_option linter.style.header false

/-! A pair of the already constructed equilibrium calibration budgets
also pays the two-pulse leading-read budget. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Episodes PageReductions.Query MindFormal.LikelihoodCalculus
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {E Hport : Type*} [Fintype E] [Fintype Hport] [Nonempty E] [Nonempty Hport]
    {N : ℕ} [NeZero N]

omit [NeZero N] in
theorem pulse_budget_le_calibration_pair (R : Table E Hport) (label : E ⊕ Hport ≃ Fin N)
    (C : TrainingRead (presentationGenerator R label) (presentationOccupancy R label))
    (hG : ∀ i j, 0 ≤ C.G i j) (Hpulse : ℝ≥0) (a b : E) :
    pulseReadError C.P R label C.D.U C.G C.J.M C.Ex Hpulse a b ≤
      balancedReadError C.P R label C.D.U C.G C.J.M C.J.H C.Ex a+
      balancedReadError C.P R label C.D.U C.G C.J.M C.J.H C.Ex b := by
  let A := 1/2-C.P.activity.g
  let c := R.calibrationCoefficient (amplitude C.P C.D.U) C.P.rate
  let d := R.calibrationBackground (amplitude C.P C.D.U) C.P.rate
  let δ := associationGap R label (amplitude C.P C.D.U) C.P.rate C.G
  let w := matrixEntryBound C.G
  let Ca := ∑ j, C.G j (label (.inl a))
  let Cb := ∑ j, C.G j (label (.inl b))
  let σ := C.P.activity.σ
  let L := rate N σ C.J.M
  let s := probabilityUnit A c σ
  let base := C.P.activity.g+A*L^2/(1-L)+C.Ex
  let settle := (1-C.P.activity.g)*Real.exp (-C.P.activity.ν*(1-L)*C.J.H)
  have hA : 0 < A := sub_pos.mpr C.J.cutoff
  have hc : 0 < c := R.calibrationCoefficient_pos C.D.amplitude_pos C.P.rate_pos
  have hd : 0 ≤ d := (R.calibrationBackground_pos C.D.amplitude_pos C.P.rate_pos).le
  have hδ : 0 ≤ δ := norm_nonneg _
  have hw : 0 ≤ w := norm_nonneg _
  have hCa : 0 ≤ Ca := Finset.sum_nonneg fun j _ ↦ hG j _
  have hCb : 0 ≤ Cb := Finset.sum_nonneg fun j _ ↦ hG j _
  have hσ : 0 < σ := C.P.activity.σ_pos
  have hs : 0 < s := by dsimp [s,probabilityUnit]; positivity
  have hden : 0 < 1-L := sub_pos.mpr C.J.query_contract
  have hbase : 0 ≤ base := by
    dsimp [base]
    exact add_nonneg (add_nonneg C.P.activity.g_pos.le (by positivity)) C.Ex_nonneg
  have hsettle : 0 ≤ settle := mul_nonneg
    (sub_nonneg.mpr C.P.activity.g_lt_one.le) (Real.exp_pos _).le
  have hB (e : E) : queryB A C.G (label (.inl e))=A*(∑ j, C.G j (label (.inl e))) := by
    unfold queryB
    simp only [max_eq_left (hG _ _)]
    congr 1
    exact Finset.add_sum_erase Finset.univ (fun j ↦ C.G j (label (.inl e)))
      (Finset.mem_univ _)
  have hweight : oldPulse (C.P.activity.ν*Hpulse)+newPulse (C.P.activity.ν*Hpulse) ≤ 1 := by
    have he := (pulse_factorization (C.P.activity.ν*Hpulse)).2
    have hz : 0 ≤ C.P.activity.ν*(Hpulse : ℝ) := mul_nonneg C.P.activity.ν_pos.le Hpulse.coe_nonneg
    have hh : 0 ≤ (1+2*(C.P.activity.ν*Hpulse))*Real.exp (-(2*(C.P.activity.ν*Hpulse))) := by
        positivity
    linarith
  have hfirst : (oldPulse (C.P.activity.ν*Hpulse)+newPulse (C.P.activity.ν*Hpulse))*(d+δ)/c ≤
      d/c+δ/c := by
    have hh := mul_le_mul_of_nonneg_right hweight (div_nonneg (add_nonneg hd hδ) hc.le)
    convert hh using 1 <;> ring
  have hpool : A^2*w*max Ca Cb/(4*σ^2) ≤ A*w*(A*Ca)/(4*σ^2)+A*w*(A*Cb)/(4*σ^2) := by
    have hh : max Ca Cb ≤ Ca+Cb :=
      max_le (le_add_of_nonneg_right hCb) (le_add_of_nonneg_left hCa)
    have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ A^2*w by positivity)
    have hdv := div_le_div_of_nonneg_right hm (show 0 ≤ 4*σ^2 by positivity)
    convert hdv using 1 ; ring
  have hrest : (A^2*w*max Ca Cb/(4*σ^2)+base)/s ≤
      (A*w*(A*Ca)/(4*σ^2)+base+settle)/s+
      (A*w*(A*Cb)/(4*σ^2)+base+settle)/s := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hs.le
  dsimp only [pulseReadError,balancedReadError,pulsePoolCost]
  rw [hB a,hB b]
  change (oldPulse (C.P.activity.ν*Hpulse)+newPulse (C.P.activity.ν*Hpulse))*(d+δ)/c+
    (C.P.activity.g+A^2*w*max Ca Cb/(4*σ^2)+A*L^2/(1-L)+C.Ex)/s ≤
    d/c+δ/c+(A*w*(A*Ca)/(4*σ^2)+C.P.activity.g+A*L^2/(1-L)+settle+C.Ex)/s+
    (d/c+δ/c+(A*w*(A*Cb)/(4*σ^2)+C.P.activity.g+A*L^2/(1-L)+settle+C.Ex)/s)
  dsimp only [base] at hrest
  have hf0 : 0 ≤ d/c+δ/c := add_nonneg (div_nonneg hd hc.le) (div_nonneg hδ hc.le)
  ring_nf at hfirst hrest hf0 ⊢
  linarith

end
end MindFormal.A617Judgment.EpisodeFamily
