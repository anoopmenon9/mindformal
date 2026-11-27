import MindFormal.Example.A617Judgment.EpisodeFixedCornerRead
import MindFormal.Example.A617Judgment.EpisodeCalibrationConstruction
import MindFormal.Tools.A617Judgment.EpisodeBalancedFloor
set_option linter.style.header false

/-! A single declared cardinal unit works across all balanced conditional
tables of the fixed dimensions and hold rates. Finite original-noise
certificates are constructed after that unit has been declared. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Matrix Episodes
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {E H : Type*} [Fintype E] [Fintype H] [Nonempty E] [Nonempty H]
    {N : ℕ} [NeZero N]

theorem finite_common_calibration (R0 : Table E H) (label : E ⊕ H ≃ Fin N)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Parameters, ∃ U : ℝ, 0 < U ∧ 0 < amplitude P U ∧ P.activity.g < 1/2 ∧
      ∀ (R : Table E H), R.a = R0.a → R.b = R0.b → R.Balanced →
        ∀ (q : ℝ≥0) (_hq : 0 < (q : ℝ))
          (_hcap : ∀ i, -(q : ℝ) ≤ (presentationGenerator R label).Q i i)
          (qfail : ℝ), 0 < qfail →
        ∃ C : TrainingRead (presentationGenerator R label) (presentationOccupancy R label),
          C.P.activity.σ = P.activity.σ ∧ C.P.activity.g = P.activity.g ∧ C.P.rate = P.rate ∧
          C.D.U = U ∧ (∀ i j, 0 ≤ C.G i j) ∧ C.price q < qfail ∧
          (∀ e, balancedReadError C.P R label C.D.U C.G C.J.M C.J.H C.Ex e < ε) := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  obtain ⟨rate,hrate,hback⟩ := finite_background_rate
    (a := R0.a) (b := R0.b) (n := (Fintype.card H : ℝ))
    (show 0 < ε/3 by positivity)
  let c0 := R0.calibrationCoefficient 1 rate
  obtain ⟨σ,hσ,hσlarge,hfeedback⟩ := finite_feedback_pool N c0
    (show 0 < ε/3 by positivity)
  obtain ⟨u,hu,hu1,hsmall⟩ := finite_calibration_tolerance N c0 σ
    (show 0 < ε/3 by positivity)
  obtain ⟨r,hr,hsettle⟩ := finite_settling_radius hu
  let P := calibrationParameters σ u rate hσ hu (by linarith) hrate
  let Alo := (1-u)/2
  have hAlo : 0 < Alo := by dsimp [Alo]; linarith
  let dmin := R0.balancedOccupancyFloor
  have hdmin : 0 < dmin := R0.balancedOccupancyFloor_pos
  let ρ := Alo*dmin*R0.balancedResolventFloor rate
  have hρ : 0 < ρ := mul_pos (mul_pos hAlo hdmin) (R0.balancedResolventFloor_pos hrate)
  let γ' := min u (min (ρ/2) (1/(N : ℝ)))
  have hγ' : 0 < γ' := by dsimp [γ']; positivity
  obtain ⟨dose,hdose,htail⟩ := finite_common_dose
    (mul_pos (mul_pos hAlo hdmin) (by norm_num : (0 : ℝ) < 1/2)) hγ'
  let rinput := min (1/8) (1/((N : ℝ)*(9/2)+1))
  have hrinput : 0 < rinput := by dsimp [rinput]; positivity
  obtain ⟨v,hv,hv1,hvr,hAv,hpopv⟩ := finite_common_input N σ u dose 3 (3/2)
    (show 0 < u/8 by positivity) hrinput (by linarith)
  let U := v⁻¹
  have hU : 0 < U := inv_pos.mpr hv
  have hv8 : v < 1/8 := hvr.trans_le (min_le_left _ _)
  have hvU : v < 1/((N : ℝ)*(9/2)+1) := hvr.trans_le (min_le_right _ _)
  have hclear : (N : ℝ)*3*(3/2) < U := by
    have hh := (lt_div_iff₀ (show 0 < (N : ℝ)*(9/2)+1 by positivity)).mp hvU
    change (N : ℝ)*3*(3/2) < v⁻¹
    rw [← one_div v]
    apply (lt_div_iff₀ hv).mpr
    nlinarith
  have hAeq : amplitude P U = cornerAmplitude σ u v := by
    exact (cornerAmplitude_eq hσ hv u).symm
  have hA : Alo < amplitude P U := by rwa [hAeq]
  have hA1 : amplitude P U < 1 := by
    rw [hAeq]
    exact cornerAmplitude_lt_one hσ hu hv
  have hpop : Real.exp (dose*(3/2))*dose*((3/2)+3)*activityError P U 3 (3/2) v N < u/8 := by
    have he : activityError P U 3 (3/2) v N = cornerActivityError N σ 3 (3/2) v :=
      finiteCorner_activityError P v 3 (3/2) hv hv1
    rwa [he]
  refine ⟨P,U,hU,hAlo.trans hA,(by change u < 1/2; linarith),?_⟩
  intro R hRa hRb hbal q hq hcap qfail hqfail
  have hdf : R.balancedOccupancyFloor = dmin := by
    simp only [Table.balancedOccupancyFloor,hRa,hRb,dmin]
  have hrf : R.balancedResolventFloor rate = R0.balancedResolventFloor rate := by
    simp only [Table.balancedResolventFloor,hRa,hRb]
  have hfloor (i : Fin N) : dmin ≤ presentationOccupancy R label i := by
    rw [← hdf]
    exact R.balanced_occupancy_floor hbal (label.symm i)
  have hbankfloor (i j : Fin N) :
      ρ ≤ bindingRow (presentationGenerator R label) (presentationOccupancy R label)
        (amplitude P U) P.rate i j := by
    have hh := R.balanced_association_floor hbal hAlo hA.le hrate
      (label.symm i) (label.symm j)
    rw [hdf,hrf] at hh
    change ρ ≤ presentationAssociation R label (amplitude P U) rate i j
    simpa only [presentationAssociation,presentationGenerator,presentationOccupancy,
      Generator.relabel_resolvent,Function.comp_def,Table.association] using hh
  obtain ⟨C,hCσ,hCg,hCr,hCU,hCν,hCA,hM,hK,hX,hLq,hH,hbq,hbw,hpos,hgap,hδ,hm,hprice⟩ :=
    finite_fixed_corner_read P (presentationGenerator R label) (presentation_irreducible R label)
      (presentationOccupancy R label) (presentation_stationary R label)
      (presentation_sum R label) (presentation_positive R label)
      (by change u < 1/4; linarith) hσlarge q hq hcap
      hU hv hv8 hdose hAlo hA.le hA1 hdmin hfloor hρ hbankfloor
      hu hu (by linarith) hr hu hu1 hu (by linarith) hqfail hclear
      (by simpa only [mul_one_div] using htail) hpop
  have hg : C.P.activity.g = u := hCg
  have hs : C.P.activity.σ = σ := hCσ
  have hrateC : C.P.rate = rate := hCr
  have hAc : Alo < amplitude C.P C.D.U := by rw [hCA]; exact hA
  let V : CalibrationMargins R label C u := {
    tolerance_pos := hu, tolerance_lt := hu1, cutoff_eq := hg
    pool_large := by rwa [hs]
    amplitude_lower := by simpa only [Alo,hg] using hAc
    M_eq := hM, K_eq := hK, X_eq := hX, Lq_eq := hLq, H_eq := hH
    bq_eq := hbq, bw_eq := hbw
    bank_positive := fun i j ↦ (hpos i j).le
    bank_gap := fun i j ↦ by
      simpa only [presentationAssociation,bindingRow] using (hgap i j).le
    acquisition_small := hδ, continuation_small := hm
    settling_small := hsettle _ C.P.activity.ν_pos hCν }
  refine ⟨C,hCσ,hCg,hCr,hCU,V.bank_positive,hprice,?_⟩
  intro e
  have hb := calibration_budget R label C V e
  rw [hs,hrateC] at hb
  have hcoeff : R.calibrationCoefficient 1 rate = c0 := by
    simp only [Table.calibrationCoefficient,hRa,hRb,c0]
  rw [hRa,hRb,hcoeff] at hb
  exact hb.trans_lt (by linarith)

end
end MindFormal.A617Judgment.EpisodeFamily
