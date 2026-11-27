import MindFormal.Example.A617Judgment.EpisodeCornerCertificate
import MindFormal.Example.A617Judgment.EpisodeBalancedRead
import MindFormal.Tools.A617Judgment.EpisodeCalibrationScale
set_option linter.style.header false

/-! A conservative fixed-unit budget follows from computed N3/N5
quantities. Its tolerances concern coefficients and original excursions;
the native read is obtained only later from the proved common event. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Matrix Episodes PageReductions.Query
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {E H : Type*} [Fintype E] [Fintype H] [Nonempty E] [Nonempty H]
    {N : ℕ} [NeZero N]

namespace TrainingRead
def Ex {Q : Generator (Fin N)} {d : Fin N → ℝ} (C : TrainingRead Q d) : ℝ :=
  continuationActivityError (N := N) C.P C.J.M C.delta (C.J.Lq+C.J.H) C.J.Lq
    C.J.X C.J.K1 C.J.bq C.J.bw
end TrainingRead

structure CalibrationMargins (R : Table E H) (label : E ⊕ H ≃ Fin N)
    (C : TrainingRead (presentationGenerator R label) (presentationOccupancy R label))
    (u : ℝ) : Prop where
  tolerance_pos : 0 < u
  tolerance_lt : u < 1/8
  cutoff_eq : C.P.activity.g = u
  pool_large : 8*((N : ℝ)+1) < C.P.activity.σ
  amplitude_lower : (1-u)/2 < amplitude C.P C.D.U
  M_eq : C.J.M = 2
  K_eq : C.J.K1 = 4
  X_eq : C.J.X = 3/2
  Lq_eq : C.J.Lq = 1
  H_eq : C.J.H = 1
  bq_eq : C.J.bq = u
  bw_eq : C.J.bw = u
  bank_positive : ∀ i j, 0 ≤ C.G i j
  bank_gap : ∀ i j,
    |C.G i j-presentationAssociation R label (amplitude C.P C.D.U) C.P.rate i j| ≤ u
  acquisition_small : C.delta < u
  continuation_small : C.P.m*2*force (flat (N := N) C.P) C.P.activity.σ (3/2) 4 < u
  settling_small : Real.exp (-C.P.activity.ν/2) < u

omit [NeZero N] in
theorem calibration_budget (R : Table E H) (label : E ⊕ H ≃ Fin N)
    (C : TrainingRead (presentationGenerator R label) (presentationOccupancy R label))
    {u : ℝ} (V : CalibrationMargins R label C u) (e : E) :
    balancedReadError C.P R label C.D.U C.G C.J.M C.J.H C.Ex e ≤
      R.a*R.b/((Fintype.card H : ℝ)*C.P.rate*(C.P.rate+R.a+R.b))+
      feedbackPrice N (R.calibrationCoefficient 1 C.P.rate) C.P.activity.σ+
      smallCalibrationPrice N (R.calibrationCoefficient 1 C.P.rate) C.P.activity.σ u := by
  let σ := C.P.activity.σ
  let ν := C.P.activity.ν
  let c0 := R.calibrationCoefficient 1 C.P.rate
  let c := R.calibrationCoefficient (amplitude C.P C.D.U) C.P.rate
  let a := 1/2-u
  let L := ((N : ℝ)+1)*2/σ
  let L0 := (N : ℝ)*4/σ
  let s := probabilityUnit a c σ
  have hσ : 0 < σ := C.P.activity.σ_pos
  have hν : 0 < ν := C.P.activity.ν_pos
  have hu : 0 < u := V.tolerance_pos
  have hu1 : u < 1/8 := V.tolerance_lt
  have hc0 : 0 < c0 := R.calibrationCoefficient_pos (by norm_num) C.P.rate_pos
  have hA : 0 < amplitude C.P C.D.U := C.D.amplitude_pos
  have hc : 0 < c := R.calibrationCoefficient_pos hA C.P.rate_pos
  have ha : 0 < a := by dsimp [a]; linarith
  have ha1 : a ≤ 1 := by dsimp [a]; linarith
  have ha4 : 1/4 ≤ a := by dsimp [a]; linarith
  have hclow : c0/4 ≤ c := by
    have hAc : c = amplitude C.P C.D.U*c0 := by
      dsimp [c,c0,Table.calibrationCoefficient]
      ring
    rw [hAc]
    have hh : 1/4 ≤ amplitude C.P C.D.U := by linarith [V.amplitude_lower]
    nlinarith
  have hs : 0 < s := by dsimp [s,probabilityUnit]; positivity
  have hslow : c0/(32*σ) ≤ s := by
    have hh := mul_le_mul ha4 hclow (by positivity : (0 : ℝ) ≤ c0/4) ha.le
    have hh' := div_le_div_of_nonneg_right hh (show 0 ≤ 2*σ by positivity)
    change c0/(32*σ) ≤ a*c/(2*σ)
    calc
      _ = ((1/4)*(c0/4))/(2*σ) := by ring
      _ ≤ _ := hh'
  have hLhalf : L < 1/2 := by
    dsimp [L]
    apply (div_lt_iff₀ hσ).mpr
    linarith [V.pool_large]
  have hL0half : L0 < 1/2 := by
    dsimp [L0]
    apply (div_lt_iff₀ hσ).mpr
    linarith [V.pool_large]
  have hLpos : 0 ≤ L := by dsimp [L]; positivity
  have hden : 0 < 1-L := by linarith
  have hden0 : 0 < 1-L0 := by linarith
  have hgap : associationGap R label (amplitude C.P C.D.U) C.P.rate C.G ≤ u := by
    apply (pi_norm_le_iff_of_nonneg hu.le).mpr
    intro p
    simpa only [Real.norm_eq_abs] using V.bank_gap p.1 p.2
  have hentry (i j : Fin N) : |C.G i j| ≤ 2 :=
    (Finset.single_le_sum (fun k _ ↦ abs_nonneg (C.G i k)) (Finset.mem_univ j)).trans
      ((C.J.row_bound i).trans_eq V.M_eq)
  have hentrynorm : matrixEntryBound C.G ≤ 2 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mpr
    intro p
    simpa only [Real.norm_eq_abs] using hentry p.1 p.2
  have hB0 : 0 ≤ queryB a C.G (label (.inl e)) := by
    unfold queryB
    exact mul_nonneg ha.le (add_nonneg (V.bank_positive _ _)
      (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _))
  have hB : queryB a C.G (label (.inl e)) ≤ 2*(N : ℝ) := by
    let ep := label (.inl e)
    have heq : C.G ep ep+∑ j ∈ Finset.univ.erase ep, max (C.G j ep) 0 = ∑ j, C.G j ep := by
      simp only [max_eq_left (V.bank_positive _ _)]
      exact Finset.add_sum_erase Finset.univ (fun j ↦ C.G j ep) (Finset.mem_univ ep)
    have hsum : (∑ j, C.G j ep) ≤ 2*(N : ℝ) := by
      calc
        _ ≤ ∑ _ : Fin N, (2 : ℝ) := Finset.sum_le_sum fun j _ ↦
          (le_abs_self _).trans (hentry j ep)
        _ = _ := by simp; ring
    change a*(C.G ep ep+∑ j ∈ Finset.univ.erase ep, max (C.G j ep) 0) ≤ _
    rw [heq]
    exact (mul_le_mul_of_nonneg_left hsum ha.le).trans
      (mul_le_of_le_one_left (by positivity) ha1)
  have hdenom : a*matrixEntryBound C.G*queryB a C.G (label (.inl e))/(4*σ^2) ≤
      (N : ℝ)/σ^2 := by
    have hp := mul_le_mul (mul_le_mul ha1 hentrynorm (norm_nonneg _) (by norm_num))
      hB hB0 (by norm_num : (0 : ℝ) ≤ 1*2)
    have hd := div_le_div_of_nonneg_right hp (show 0 ≤ 4*σ^2 by positivity)
    convert hd using 1
    ring
  have hrec : a*L^2/(1-L) ≤ L^2/(1-L) := by
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg L) ha1) hden.le
  have hexpL : Real.exp (-ν*(1-L)) ≤ Real.exp (-ν/2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hexp0 : Real.exp (-ν*(1-L0)) ≤ Real.exp (-ν/2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hsettle : (1-u)*Real.exp (-ν*(1-L)) ≤ u := by
    have hh := mul_le_of_le_one_left (Real.exp_pos (-ν*(1-L))).le
      (show 1-u ≤ 1 by linarith)
    exact hh.trans (hexpL.trans V.settling_small.le)
  have hblank : blankError (N := N) C.P C.J.Lq C.J.X C.J.K1 C.J.bq ≤ (3/2)*u+4*u := by
    have hh : 2*u/(1-L0) ≤ 4*u := by
      apply (div_le_iff₀ hden0).mpr
      nlinarith
    have he : (3/2)*Real.exp (-ν*(1-L0)) ≤ (3/2)*u :=
      mul_le_mul_of_nonneg_left (hexp0.trans V.settling_small.le) (by norm_num)
    simp only [blankError,V.Lq_eq,V.X_eq,V.K_eq,V.bq_eq,NNReal.coe_one,mul_one]
    change (3/2)*Real.exp (-ν*(1-L0))+2*u/(1-L0) ≤ _
    linarith
  have hdW : continuationMatrixError (N := N) C.P C.delta (C.J.Lq+C.J.H)
      C.J.X C.J.K1 C.J.bw ≤ 3*u := by
    simp only [continuationMatrixError,V.Lq_eq,V.H_eq,V.X_eq,V.K_eq,V.bw_eq,
      NNReal.coe_one,one_add_one_eq_two]
    linarith [V.acquisition_small,V.continuation_small]
  have hEx : C.Ex ≤ 19*u+12*(N : ℝ)*((N : ℝ)+1)*u/σ := by
    rw [V.X_eq,V.K_eq,V.bq_eq] at hblank
    rw [V.X_eq,V.K_eq] at hdW
    have hd := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdW (show 0 ≤ (N : ℝ)*(N+1)*(3/2) by positivity)) hσ.le
    dsimp only [TrainingRead.Ex,continuationActivityError]
    rw [V.M_eq,V.X_eq,V.K_eq,V.bq_eq]
    change (_+_+4*u)/(1-L) ≤ _
    apply (div_le_iff₀ hden).mpr
    have hn : 0 ≤ (N : ℝ)*((N : ℝ)+1)*u/σ := by positivity
    have hz : 0 ≤ 19*u+12*(N : ℝ)*((N : ℝ)+1)*u/σ := by positivity
    have hm := mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-L by linarith) hz
    dsimp only [σ] at hd hn hm ⊢
    ring_nf at hd hn hm ⊢
    nlinarith only [hd,hblank,hm,hn]
  let B0 := (N : ℝ)/σ^2+L^2/(1-L)+21*u+12*(N : ℝ)*((N : ℝ)+1)*u/σ
  have hB0pos : 0 ≤ B0 := by dsimp [B0]; positivity
  have hinner : a*matrixEntryBound C.G*queryB a C.G (label (.inl e))/(4*σ^2)+u+
      a*L^2/(1-L)+(1-u)*Real.exp (-ν*(1-L))+C.Ex ≤ B0 := by
    dsimp only [B0]
    linarith
  have hscale : 1 ≤ (32*σ/c0)*s := by
    have hh := mul_le_mul_of_nonneg_left hslow (show 0 ≤ 32*σ/c0 by positivity)
    convert hh using 1
    field_simp
  have hquot : (a*matrixEntryBound C.G*queryB a C.G (label (.inl e))/(4*σ^2)+u+
      a*L^2/(1-L)+(1-u)*Real.exp (-ν*(1-L))+C.Ex)/s ≤ (32*σ/c0)*B0 := by
    apply (div_le_iff₀ hs).mpr
    nlinarith [mul_le_mul_of_nonneg_right hscale hB0pos]
  have hgapquot : associationGap R label (amplitude C.P C.D.U) C.P.rate C.G/c ≤ 4*u/c0 := by
    calc
      _ ≤ u/c := div_le_div_of_nonneg_right hgap hc.le
      _ ≤ u/(c0/4) := div_le_div_of_nonneg_left hu.le (by positivity) hclow
      _ = _ := by ring
  have hbase := R.background_ratio hA C.P.rate_pos
  dsimp only [balancedReadError]
  rw [hbase,V.cutoff_eq,V.M_eq,V.H_eq]
  change _+_+(a*matrixEntryBound C.G*queryB a C.G (label (.inl e))/(4*σ^2)+u+
    a*L^2/(1-L)+(1-u)*Real.exp (-ν*(1-L)*1)+C.Ex)/s ≤ _
  rw [mul_one]
  calc
    _ ≤ R.a*R.b/((Fintype.card H : ℝ)*C.P.rate*(C.P.rate+R.a+R.b))+
        4*u/c0+(32*σ/c0)*B0 := by linarith
    _ = _ := by
      have he : 4*u/c0+(32*σ/c0)*B0 =
          feedbackPrice N c0 σ+smallCalibrationPrice N c0 σ u := by
        dsimp only [feedbackPrice,smallCalibrationPrice,B0,L]
        field_simp [ne_of_gt hσ,ne_of_gt hc0]
        ring
      linarith

end
end MindFormal.A617Judgment.EpisodeFamily
