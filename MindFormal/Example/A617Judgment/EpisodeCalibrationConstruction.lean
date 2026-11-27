import MindFormal.Example.A617Judgment.EpisodeCalibrationBudget
import MindFormal.Example.A617Judgment.EpisodeBalancedEvent
set_option linter.style.header false

/-! Arbitrary finite precision is attained by actual strict N3/N5
certificates. No acquired matrix, native read or successful event is
provided as a premise. The cardinal unit has the printed A3 formula. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Matrix Episodes
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {E H : Type*} [Fintype E] [Fintype H] [Nonempty E] [Nonempty H]
    {N : ℕ} [NeZero N]

def calibrationParameters (σ g rate : ℝ) (hσ : 0 < σ) (hg : 0 < g)
    (hg1 : g < 1) (hrate : 0 < rate) : Parameters where
  activity := ⟨1,σ,g,by norm_num,hσ,hg,hg1⟩
  β := 1/2
  m := 1
  rate := rate
  η := 1
  τ := 1
  sx := 1
  sW := 1
  sv := 1
  β_pos := by norm_num
  β_lt_one := by norm_num
  m_pos := by norm_num
  rate_pos := hrate
  η_pos := by norm_num
  τ_pos := by norm_num
  sx_pos := by norm_num
  sW_pos := by norm_num
  sv_pos := by norm_num

theorem finite_calibration_certificate (R : Table E H) (label : E ⊕ H ≃ Fin N)
    (q : ℝ≥0) (hq : 0 < (q : ℝ))
    (hcap : ∀ i, -(q : ℝ) ≤ (presentationGenerator R label).Q i i)
    {ε qfail : ℝ} (hε : 0 < ε) (hqfail : 0 < qfail) :
    ∃ C : TrainingRead (presentationGenerator R label) (presentationOccupancy R label),
      (∀ i j, 0 ≤ C.G i j) ∧ C.price q < qfail ∧
      (∀ e, balancedReadError C.P R label C.D.U C.G C.J.M C.J.H C.Ex e < ε) := by
  obtain ⟨rate,hrate,hback⟩ := finite_background_rate
    (a := R.a) (b := R.b) (n := (Fintype.card H : ℝ))
    (show 0 < ε/3 by positivity)
  let c0 := R.calibrationCoefficient 1 rate
  obtain ⟨σ,hσ,hσlarge,hfeedback⟩ := finite_feedback_pool N c0
    (show 0 < ε/3 by positivity)
  obtain ⟨u,hu,hu1,hsmall⟩ := finite_calibration_tolerance N c0 σ
    (show 0 < ε/3 by positivity)
  obtain ⟨r,hr,hsettle⟩ := finite_settling_radius hu
  let P := calibrationParameters σ u rate hσ hu (by linarith) hrate
  obtain ⟨C,hCσ,hCg,hCr,hCU,hCν,hCA,hceil,hM,hK,hX,hLq,hH,hbq,hbw,hpos,hgap,hδ,hm,hprice⟩ :=
    finite_corner_read P (presentationGenerator R label) (presentation_irreducible R label)
      (presentationOccupancy R label) (presentation_stationary R label)
      (presentation_sum R label) (presentation_positive R label)
      (by change u < 1/4; linarith) hσlarge q hq hcap
      hu hu (by linarith) hr hu hu1 hu (by linarith) hqfail
  have hg : C.P.activity.g = u := hCg
  have hs : C.P.activity.σ = σ := hCσ
  have hrateC : C.P.rate = rate := hCr
  let V : CalibrationMargins R label C u := {
    tolerance_pos := hu
    tolerance_lt := hu1
    cutoff_eq := hg
    pool_large := by rwa [hs]
    amplitude_lower := hCA
    M_eq := hM, K_eq := hK, X_eq := hX, Lq_eq := hLq, H_eq := hH
    bq_eq := hbq, bw_eq := hbw
    bank_positive := fun i j ↦ (hpos i j).le
    bank_gap := fun i j ↦ by
      simpa only [presentationAssociation,bindingRow] using (hgap i j).le
    acquisition_small := hδ
    continuation_small := hm
    settling_small := hsettle _ C.P.activity.ν_pos hCν }
  refine ⟨C,V.bank_positive,hprice,?_⟩
  intro e
  have hb := calibration_budget R label C V e
  rw [hs,hrateC] at hb
  exact hb.trans_lt (by dsimp only [c0] at hfeedback hsmall; linarith)

end
end MindFormal.A617Judgment.EpisodeFamily
