import MindFormal.Example.A617Judgment.EpisodeCornerCertificate
import MindFormal.Tools.A617Judgment.EpisodeFixedInputError
set_option linter.style.header false

/-! The N3/N5 assembly with a predeclared input and dose. Conditional
tables may change the finite activity rate and excursion scale, while
the cardinal unit's four training parameters remain fixed. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Matrix Episodes Filter Set PageReductions.Query
open scoped BigOperators NNReal Topology
variable {N : ℕ} [NeZero N]

theorem finite_fixed_corner_read (P : Parameters) (Q : Generator (Fin N))
    (hir : Q.Irreducible) (d : Fin N → ℝ) (hd : d ᵥ* Q.Q = 0)
    (hds : ∑ i, d i = 1) (hdpos : ∀ i, 0 < d i)
    (hg : P.activity.g < 1 / 4) (hσ : 8 * ((N : ℝ) + 1) < P.activity.σ)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ Q.Q i i)
    {U bx dose Alo dmin ρ γ δ rmax bq bwq qfail : ℝ}
    (hU : 0 < U) (hbx : 0 < bx) (hbx1 : bx < 1 / 8) (hdose : 0 < dose)
    (hAlo : 0 < Alo) (hA : Alo ≤ amplitude P U) (hA1 : amplitude P U < 1)
    (hdmin : 0 < dmin) (hfloor : ∀ i, dmin ≤ d i)
    (hρ : 0 < ρ) (hbankfloor : ∀ i j, ρ ≤ bindingRow Q d (amplitude P U) P.rate i j)
    (hγ : 0 < γ) (hδ : 0 < δ) (hδ1 : δ < 1 / 4) (hrmax : 0 < rmax)
    (hbq : 0 < bq) (hbq1 : bq < 1 / 8) (hbwq : 0 < bwq) (hbwq1 : bwq < 1 / 4)
    (hqfail : 0 < qfail) (hclear : (N : ℝ) * 3 * (3 / 2) < U)
    (htail : Real.exp (-(Alo * dmin / 2) * dose) < (min γ (min (ρ / 2) (1 / (N : ℝ)))) / 2)
    (hpop : Real.exp (dose * (3 / 2)) * dose * ((3 / 2) + 3) * activityError P U 3 (3 / 2) bx N <
        δ / 8) :
    ∃ C : TrainingRead Q d,
      C.P.activity.σ = P.activity.σ ∧ C.P.activity.g = P.activity.g ∧ C.P.rate = P.rate ∧
      C.D.U = U ∧ C.P.activity.ν⁻¹ < rmax ∧ amplitude C.P C.D.U = amplitude P U ∧
      C.J.M = 2 ∧ C.J.K1 = 4 ∧ C.J.X = 3/2 ∧ C.J.Lq = 1 ∧ C.J.H = 1 ∧
      C.J.bq = bq ∧ C.J.bw = bwq ∧
      (∀ i j, 0 < C.G i j) ∧
      (∀ i j, |C.G i j-bindingRow Q d (amplitude C.P C.D.U) C.P.rate i j| < γ) ∧
      C.delta < δ ∧ C.P.m*2*force (flat (N := N) C.P) C.P.activity.σ (3/2) 4 < δ ∧
      C.price q < qfail := by
  classical
  let A := amplitude P U
  let dx := activityError P U 3 (3/2) bx N
  let γ' := min γ (min (ρ/2) (1/(N : ℝ)))
  have hN : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hA0 : 0 < A := hAlo.trans_le hA
  have hγ' : 0 < γ' := by dsimp [γ']; positivity
  have hdx : 0 ≤ dx := by
    have hden : 0 < P.activity.σ+U-(N : ℝ)*3*(3/2) := by linarith [P.activity.σ_pos]
    dsimp only [dx,activityError]
    positivity
  have hbank := fixed_input_bank_at_dose Q hir d hd hds hdpos P.rate_pos hAlo hA hA1.le
    hdmin hfloor hdose hγ' htail U q hq hcap
  have hceil : ∀ᶠ t in 𝓝[>] (0 : ℝ), fixedInputCeiling Q d P.rate A U t < 2 :=
    ((fixedInputCeiling_continuousAt Q d hdpos P.rate U hA0).eventually
      (Iio_mem_nhds ((fixedInputCeiling_zero_bound Q d hd hdpos P.rate_pos hA0 U).trans_lt
        (by linarith : A < 2)))).filter_mono nhdsWithin_le_nhds
  have hpop0 : fixedInputPopulationBound N A U dose (3/2) dx 0 < δ/4 := by
    rw [fixedInputPopulationBound_zero]
    have hm := mul_le_mul_of_nonneg_left hA1.le
      (mul_nonneg (mul_nonneg (Real.exp_pos (dose*(3/2))).le hdose.le) hdx)
    dsimp only [A,dx] at hm ⊢
    nlinarith
  have hpop' : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      fixedInputPopulationBound N A U dose (3/2) dx t < δ/4 :=
    ((fixedInputPopulationBound_continuous N A U dose (3/2) dx).continuousAt.eventually
      (Iio_mem_nhds hpop0)).filter_mono nhdsWithin_le_nhds
  have hsmall0 : ∀ᶠ t in 𝓝 (0 : ℝ), t < min 1 rmax :=
    Iio_mem_nhds (show (0 : ℝ) < min 1 rmax by positivity)
  have hsmall := hsmall0.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hsmall,hbank,hceil,hpop'⟩ :=
    (hpos.and (hsmall.and (hbank.and (hceil.and hpop')))).exists
  have ht1 := (lt_min_iff.mp hsmall).1
  have htr := (lt_min_iff.mp hsmall).2
  let P0 := finiteCorner P t ht ht1
  have hA0' : 0 < amplitude P0 U := hA0
  have hceil0 : learnedCeiling P0 Q d U < 2 := by
    change ‖fun i ↦ ‖WithLp.toLp 2 (rowForce Q d t⁻¹ P.rate A U (1-t^2) i)‖/
      ((1-t^2)*A*d i)‖ < 2
    simpa only [fixedInputCeiling,fixedInputForce_eq Q d P.rate A U ht] using hceil
  have hcore : populationBill P0 Q d U dose 3 (3/2) bx < δ/4 := by
    have hm : 0 ≤ matrixError P0 U (3/2) dx N := by
      dsimp only [matrixError]
      have hβ := P0.β_pos
      have hβ1 := P0.β_lt_one
      change 0 ≤ ((N : ℝ)*(1-P0.β)*((3/2)+amplitude P0 U)+P0.β)*dx
      positivity
    have hupper := mul_le_mul_of_nonneg_left hceil0.le hm
    have hscaled := mul_le_mul_of_nonneg_left
      (add_le_add_left hupper (forceError P0 U (3/2) dx))
      (mul_nonneg (Real.exp_pos (dose*matrixBound P0 (3/2) N)).le hdose.le)
    have heq : Real.exp (dose*matrixBound P0 (3/2) N)*dose*
        (forceError P0 U (3/2) dx+matrixError P0 U (3/2) dx N*2) =
        fixedInputPopulationBound N A U dose (3/2) dx t := by
      dsimp only [matrixBound,forceError,matrixError,fixedInputPopulationBound,P0,finiteCorner,
        A,amplitude]
      change _ = Real.exp _*dose*(_+2*_)*dx
      ring
    have hscaled' : populationBill P0 Q d U dose 3 (3/2) bx ≤
        fixedInputPopulationBound N A U dose (3/2) dx t := by
      calc
        _ ≤ Real.exp (dose*matrixBound P0 (3/2) N)*dose*
            (forceError P0 U (3/2) dx+matrixError P0 U (3/2) dx N*2) := by
          have he : activityError P0 U 3 (3/2) bx N = dx := rfl
          dsimp only [populationBill]
          rw [he]
          simpa only [add_comm] using hscaled
        _ = _ := heq
    exact hscaled'.trans_lt hpop'
  let bw := δ/(8*Real.exp (dose*matrixBound P0 (3/2) N))
  have hbw : 0 < bw := by dsimp [bw]; positivity
  obtain ⟨R,hR,hR1,herr,hrel,hprice,hcont⟩ := finite_training_choice P0 Q d hU.le hA0'.le
    hdose hbx hδ (by norm_num : (0 : ℝ) < 2) hbq hbwq hqfail hcore (by linarith) q
    (FW := force (flat (N := N) P0) P0.activity.σ (3/2) 4)
  let P' := slowParameters P0 dose R bx bw hdose hR hbx hbw
  let G := learnedMatrix P' Q d U (R^4)
  have hGeq (i : Fin N) : G i = matrixLearningCoordinates
      (fixedInputMatrix Q d P.rate A t i) 1 (fixedInputForce Q d P.rate A U t i) dose := by
    rw [show G i = learnedMatrix P' Q d U (R^4) i from rfl,
      slow_learnedMatrix P0 Q hir d hd hds hdpos hA0' hdose hR hbx hbw q hq hcap]
    rw [fixedInputMatrix_eq Q d P.rate A ht,fixedInputForce_eq Q d P.rate A U ht]
    rfl
  have hgap (i j : Fin N) : |G i j-bindingRow Q d A P.rate i j| < γ' := by
    rw [hGeq]
    exact hbank i j
  have hpositive (i j : Fin N) : 0 < G i j := by
    have hh := (abs_lt.mp (hgap i j)).1
    have hm := hbankfloor i j
    have hγρ : γ' ≤ ρ/2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hrows (i : Fin N) : ∑ j, |G i j| ≤ 2 := by
    apply approximation_row_bound (bindingRow Q d A P.rate) G
      (fun i j ↦ bindingRow_nonneg Q d hdpos hA0.le P.rate_pos i j)
      (fun i ↦ (bindingRow_sum Q d hd hdpos P.rate_pos A i).le.trans hA1.le)
      (fun i j ↦ (hgap i j).le)
    have hnγ : γ' ≤ 1/(N : ℝ) := (min_le_right _ _).trans (min_le_right _ _)
    simpa only [Fintype.card_fin,mul_one_div_cancel (ne_of_gt hN)] using
      mul_le_mul_of_nonneg_left hnγ hN.le
  let T : ℝ≥0 := ⟨R^4,by positivity⟩
  let D : AcquisitionCertificate P' Q d T := {
    U := U, Kw := 3, X := 3/2, bx := bx, bw := bw, z := fun _ ↦ R^3
    U_pos := hU, Kw_pos := by norm_num, bx_pos := hbx, bw_pos := hbw
    z_pos := fun _ ↦ by positivity
    amplitude_pos := hA0'
    activity_cap := by change 1-P.activity.g+2*bx < 3/2; linarith [P.activity.g_pos]
    quiet_cap := by norm_num, input_clearance := hclear, relation_cap := hrel }
  let J : QueryCertificate P' (learnedMatrix P' Q d D.U T) (learnedCeiling P' Q d D.U)
      (acquisitionError P' Q d D.U T D.Kw D.X D.bx D.bw D.z) D.bx := {
    Lq := 1, H := 1, bq := bq, bw := bwq, X := 3/2, K1 := 4, M := 2
    duration_pos := by norm_num
    bq_pos := hbq, bw_pos := hbwq, K1_pos := by norm_num, M_nonneg := by norm_num
    activity_cap := by change 1-P.activity.g+2*(bx+bq) < 3/2; linarith [P.activity.g_pos]
    quiet_cap := by norm_num
    cutoff := by change P.activity.g < 1/2; linarith
    blank_contract := by
      change (N : ℝ)*4/P.activity.σ < 1
      apply (div_lt_one P.activity.σ_pos).mpr
      linarith
    row_bound := hrows
    query_contract := by
      change ((N : ℝ)+1)*2/P.activity.σ < 1
      apply (div_lt_one P.activity.σ_pos).mpr
      linarith
    relation_cap := by
      change learnedCeiling P0 Q d U+
        (acquisitionError P' Q d U (R^4) 3 (3/2) bx bw (fun _ ↦ R^3)+
          P'.m*(1+1)*force (flat (N := N) P') P'.activity.σ (3/2) 4+bwq) < 4
      change P'.m*2*force (flat (N := N) P') P'.activity.σ (3/2) 4 < δ at hcont
      nlinarith }
  let C : TrainingRead Q d := ⟨P',T,show 0 < T by exact pow_pos hR _,D,J⟩
  refine ⟨C,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hpositive,?_,herr,?_,?_⟩
  · simpa only [C,P',P0,slowParameters,retune,finiteCorner,inv_inv] using htr
  · intro i j
    exact (hgap i j).trans_le (min_le_left _ _)
  · exact hcont
  · change min 1 (acquisitionPrice P' Q d U (R^4) bx bw q (fun _ ↦ R^3)+
      PageReductions.Flat.tubePrice N P'.sx P'.sW bq bwq (1+1)) < qfail
    norm_num only [one_add_one_eq_two]
    exact hprice

end
end MindFormal.A617Judgment.EpisodeFamily
