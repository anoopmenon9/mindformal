import MindFormal.Example.A617Judgment.EpisodePulseRead
import MindFormal.Example.A617Judgment.EpisodePulseBudget
import MindFormal.Example.A617Judgment.EpisodeFastCalibration
import MindFormal.Tools.A617Judgment.EpisodePulseSettling
set_option linter.style.header false

/-! Finite acquisition and fast physical pulses make the last evidence
posterior arbitrarily accurate. The settings, including pulse speed, are
chosen here; successful reading is not an input. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Matrix Episodes
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω E Hport : Type*} [MeasurableSpace Ω] [Fintype E] [Fintype Hport]
    [Nonempty E] [Nonempty Hport] {N : ℕ} [NeZero N]

def NativeLastEvidenceRead
    (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (R : Table E Hport) (label : E ⊕ Hport ≃ Fin N)
    (q : ℝ≥0) (hq : 0 < (q : ℝ))
    (hcap : ∀ i, -(q : ℝ) ≤ (presentationGenerator R label).Q i i)
    (clock : ClockRealization B q ((presentationGenerator R label).markLaw q hq hcap))
    (ε qfail : ℝ) (initial : Fin N) : Prop :=
    ∃ C : TrainingRead (presentationGenerator R label) (presentationOccupancy R label),
      ∃ K : ℕ, ∃ hTK : (C.T : ℝ) < K,
      C.J.H=1 ∧ 0 < calibrationUnit R C ∧ C.price q < qfail ∧
      ∀ a b : E,
        let X := pulseExperiment B hB R label q hq hcap clock C (1/2) hTK initial a b
        ∃ S : Set Ω, MeasurableSet S ∧ 1-qfail ≤ B.μ.real S ∧
          ∀ ω ∈ S, X.own.data.toPhysicalNoiseData.Good ω ∧ Clock.Simple (clock.sample ω) ∧
            (∀ t ∈ Icc (0 : ℝ) C.T, ∀ i j,
              |mindRelation ((X.supportHistory ω).state t) i j-
                learnedMatrix C.P (presentationGenerator R label) (presentationOccupancy R label)
                  C.D.U t i j| ≤ C.delta) ∧
            (∀ t ∈ Icc (0 : ℝ) (C.T+C.J.Lq+C.J.H), ∀ i,
              0 ≤ mindActivity ((X.supportHistory ω).state t) i ∧
                mindActivity ((X.supportHistory ω).state t) i ≤ C.J.X) ∧
            (∀ h, |pulseJudgment B hB R label q hq hcap clock C (1/2) hTK initial a b ω h-
                R.P b h| < ε)

theorem finite_last_evidence_read
    (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (R : Table E Hport) (label : E ⊕ Hport ≃ Fin N) (hbal : R.Balanced)
    (q : ℝ≥0) (hq : 0 < (q : ℝ))
    (hcap : ∀ i, -(q : ℝ) ≤ (presentationGenerator R label).Q i i)
    (clock : ClockRealization B q ((presentationGenerator R label).markLaw q hq hcap))
    {ε qfail : ℝ} (hε : 0 < ε) (hqfail : 0 < qfail) (initial : Fin N) :
    NativeLastEvidenceRead B hB R label q hq hcap clock ε qfail initial := by
  obtain ⟨r,hr,hsettle⟩ := finite_pulse_settling_radius (show 0 < ε/2 by positivity)
  obtain ⟨C,hG,hprice,hH,hν,herr⟩ := finite_fast_calibration_certificate R label q hq hcap
    (show 0 < ε/4 by positivity) hqfail hr
  obtain ⟨K,hTK⟩ := exists_nat_gt (C.T : ℝ)
  refine ⟨C,K,hTK,hH,?_,hprice,?_⟩
  · dsimp only [calibrationUnit,probabilityUnit]
    have ha : 0 < 1/2-C.P.activity.g := sub_pos.mpr C.J.cutoff
    have hc := R.calibrationCoefficient_pos C.D.amplitude_pos C.P.rate_pos
    exact div_pos (mul_pos ha hc) (mul_pos (by norm_num) C.P.activity.σ_pos)
  intro a b X
  have hH' : C.J.H=(1/2 : ℝ≥0)+(1/2 : ℝ≥0) := by rw [hH]; norm_num
  obtain ⟨S,hS,hp,hpoint⟩ := balanced_pulse_event B hB R label hbal q hq hcap clock
    C hG (1/2) hH' hTK initial a b
  refine ⟨S,hS,(sub_le_sub_left hprice.le 1).trans hp,?_⟩
  intro ω hω
  obtain ⟨hg,hsimple,hacq,hact,hread⟩ := hpoint ω hω
  refine ⟨hg,hsimple,hacq,hact,?_⟩
  intro h
  have hp1 (e : E) : R.P e h ≤ 1 := by
    rw [← R.P_sum e]
    exact Finset.single_le_sum (fun k _ ↦ R.P_nonneg e k) (Finset.mem_univ h)
  have hl := pulse_last_error (show 0 ≤ C.P.activity.ν/2 from
      div_nonneg C.P.activity.ν_pos.le (by norm_num))
    (R.P_nonneg a h) (hp1 a) (R.P_nonneg b h) (hp1 b)
  have hs := hsettle C.P.activity.ν C.P.activity.ν_pos hν
  have hb := pulse_budget_le_calibration_pair R label C hG (1/2) a b
  have hsmall : pulseReadError C.P R label C.D.U C.G C.J.M C.Ex (1/2) a b < ε/2 :=
    hb.trans_lt (by linarith [herr a,herr b])
  have ht := abs_sub_le
    (pulseJudgment B hB R label q hq hcap clock C (1/2) hTK initial a b ω h)
    (R.P a h*MindFormal.LikelihoodCalculus.oldPulse (C.P.activity.ν/2)+
      R.P b h*MindFormal.LikelihoodCalculus.newPulse (C.P.activity.ν/2)) (R.P b h)
  have he := hread h
  norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] at he
  simp only [div_eq_mul_inv] at he hl hs ht
  linarith

end
end MindFormal.A617Judgment.EpisodeFamily
