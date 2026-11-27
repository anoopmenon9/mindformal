import MindFormal.Chapters.Ch13.EncounterIncidence.Comparison
import MindFormal.Chapters.Ch13.EncounterIncidence.Symmetry
import MindTag
set_option linter.style.header false

/-! ORDER L524: three full conditional exposure-ratio clauses.
The experiments and complete fields are given, on their original own noise.
The tags are candidates for independent reading, not confirmations. -/
namespace MindFormal.EncounterIncidence
noncomputable section
open Set MeasureTheory Prospect DescriptionWeights DescriptionWeightsAlgebra

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} {p : ℝ}

/-- 16.26.5, DW6.4. P: the given native episode experiment X, its own noise,
actual presence, event and nonevent, read time/code, and p. No finiteness
condition is imposed on the driver index J, traces or horizons. E: X.measurable,
X.integrable and X.duration identify the event probability at the declared
duration accounting; hp,hp1 put it in (0,1), and hd is its positive weighted
denominator. U: none. IncidenceLaw proves both conditional-expectation joint
identities, their sum, the exact normalized ratio, difference from p, all
three sign/equality tests, [0,1] bounds and both one-sided zero cases.
The conditional presences are integrals under conditioned measures, never
products of unconditional means. This is incidence, without a decision
interpretation in the absence of calibration. The final implication uses
R.identity_response, R.moments (the source's integrable stationary balance
with positive mean retention), R.route on the existing native output,
R.residual including the full covariance/other-content terms, R.scale and
R.unit_pos to identify that calibrated read. No stationary regime, zero
noise, equality of learning rates, or finite-sample mean law is constructed.
Finite trials retain DW6.1's initial bank, kernel, residual and innovation. -/
@[clause "16.26" 5]
theorem dw6_conditional_presence
    (X : Episodes (Ω := Ω) (N := N) (n := n) (T := T) (Λ := Λ) (J := J) p)
    (hp : 0 < p) (hp1 : p < 1)
    (hd : 0 < p * X.eventPresence + (1 - p) * X.noneventPresence) :
    IncidenceLaw X.experiment.μ (nativePresence X.experiment X.time X.code) X.event ∧
    X.coefficient = exposureWeight p X.eventPresence X.noneventPresence ∧
    ∀ R : CalibratedEpisodes X, R.read = X.coefficient := by
  exact ⟨X.law hp hp1 hd, X.coefficient_eq hp hp1 hd, fun R ↦ R.read_eq hp hp1 hd⟩

variable {C : Type*} [Fintype C] {σ χ g P K d : ℝ} {S : Set ℝ} {i : C}

/-- 16.26.7, DW6.5. P: F is the complete affine description field on S,
with its actual DW2.4 intercept (d-gK)/(chi*(P+K)), slope P/(P+K), and
DW2.5 crossing (d/K-g)/chi; X supplies native conditional presences at p.
E: hchi,hP,hPK are positive unit/benchmark/current pools, hpS,hp,hp1 give
the tested interior point, and hd the positive incidence denominator.
R supplies identity response, all integrable stationary joint moments,
controlled other-content/covariance residual, learning scale and actual
native response calibration; hdescription uses that same baseline/unit.
U: none. Both native reads are identified, so ComparisonLaw's exact
rectified difference and active DW6.5 identity apply to these coefficients.
For K>0 and 0<J0<1-J1 it proves the matched-positive-presence crossing,
uniqueness and both strict directions. At every fixed actual p/description
weight in (0,1), explicit positive low/high presence ratios give opposite
gap signs, with exact ratio thresholds. These are presence-number witnesses,
not invented responses or constructed stationary experiments. Clipping,
zero conditional presence and K=0/negative-K positive-pool cases keep the
rectified identity; no universal ordering follows. Finite trials retain
DW6.1, including their own kernels, prior bank, residual and innovation;
this theorem asserts neither a finite-trial stationary ratio nor monotone
calibration with further play. -/
@[clause "16.26" 7]
theorem dw6_description_experience
    (F : AffineFamily (σ := σ) χ g P K d S i)
    (X : Episodes (Ω := Ω) (N := N) (n := n) (T := T) (Λ := Λ) (J := J) p)
    (hχ : 0 < χ) (hP : 0 < P) (hPK : 0 < P + K)
    (hpS : p ∈ S) (hp : 0 < p) (hp1 : p < 1)
    (hd : 0 < p * X.eventPresence + (1 - p) * X.noneventPresence)
    (R : CalibratedEpisodes X) (descriptionTime : ℝ) (descriptionOutput : Fin N)
    (hdescription : nativeOutput X.experiment R.sample descriptionTime descriptionOutput =
      R.baseline + R.unit * (F.field p).weight χ g i) :
    ComparisonLaw F p X.eventPresence X.noneventPresence ∧
    (nativeOutput X.experiment R.sample descriptionTime descriptionOutput - R.baseline) /
      R.unit = (F.field p).weight χ g i ∧
    R.read = exposureWeight p X.eventPresence X.noneventPresence ∧
    (nativeOutput X.experiment R.sample descriptionTime descriptionOutput - R.baseline) /
      R.unit - R.read = max (intercept χ g P K d + slope P K * p) 0 -
        p * X.eventPresence / (p * X.eventPresence + (1 - p) * X.noneventPresence) := by
  have hr := (R.read_eq hp hp1 hd).trans (X.coefficient_eq hp hp1 hd)
  have hdsc :
      (nativeOutput X.experiment R.sample descriptionTime descriptionOutput - R.baseline) /
        R.unit = (F.field p).weight χ g i := by
    rw [hdescription]
    field_simp [R.unit_pos.ne']
    ring
  refine ⟨affine_comparison F hχ hP hPK hpS hp hp1, hdsc, hr, ?_⟩
  rw [hdsc, hr, family_read F hχ hPK.ne' p hpS]
  rfl

/-- 16.26.8, the symmetric-presence paragraph. P: two given native episode
experiments X,Y at complementary probabilities; neither is constructed.
E: hp,hp1,hd and their event measurability/integrability/duration accounting
are as in DW6.4; hevent,hnonevent are exactly the stated exchange of the
conditional event/nonevent presences. U: none. SymmetryLaw proves the other
positive denominator, complementary incidence identity, sum one and the
impossibility of both coefficients being below their probabilities. Its
common_read implication retains each identity-response stationary-moment
and native response calibration and requires equal positive read units and
controlled baselines. Its description_deficit implication compares the
actual complete-field DW2.4 coefficients at p and 1-p under one calibration,
active terms and 2*J0+J1<1: the description complement sum is below one and
cannot equal this symmetric experience pair by relabeling. No arbitrary
input stream is assigned a stationary regime; finite trials retain DW6.1. -/
@[clause "16.26" 8]
theorem dw6_complement_exchange
    (X : Episodes (Ω := Ω) (N := N) (n := n) (T := T) (Λ := Λ) (J := J) p)
    (Y : Episodes (Ω := Ω) (N := N) (n := n) (T := T) (Λ := Λ) (J := J) (1 - p))
    (hp : 0 < p) (hp1 : p < 1)
    (hd : 0 < p * X.eventPresence + (1 - p) * X.noneventPresence)
    (hevent : Y.eventPresence = X.noneventPresence)
    (hnonevent : Y.noneventPresence = X.eventPresence) : SymmetryLaw X Y :=
  episode_symmetry X Y hp hp1 hd hevent hnonevent

end
end MindFormal.EncounterIncidence
