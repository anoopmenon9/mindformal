import MindFormal.Run.FrozenScoreBounds
import MindFormal.Run.Transfer
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 02.20 RP10: evaluate one native score on the actual constructed run. -/
def frozenScoreActual (S : PhysicalNoiseData Ω N n T Λ J 𝒩)
    (f : C(NativeReadState n T, ℝ)) (z : Ω) (i : Fin N) (t : ℝ) : ℝ :=
  f (physicalReadState i ((S.globalData z).realPath t))

/-- 02.20 RP10: evaluate the same score on the verified frozen reference. -/
def frozenScoreReference {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : FrozenReference d H) (f : C(NativeReadState n T, ℝ))
    (i : Fin N) (t : ℝ) : ℝ := f (physicalReadState i (R.realPath t))

variable {S : PhysicalNoiseData Ω N n T Λ J 𝒩} [IsProbabilityMeasure S.μ]
    {H : ℝ≥0} {R : FrozenReference S.data H}

/-- 02.20 paragraph 4/RP10: select the common measurable event already
proved from primitive data, source innovations and the supplied world event. -/
def FrozenCorridorControl.good (P : FrozenCorridorControl S R) : Set Ω :=
  (physical_frozen_event S R P).choose

/-- 02.20 RP9--RP10: all three properties of the selected event are
outputs of the constructed run and first-exit proof.
The primitive hypotheses are PhysicalNoiseData, a probability measure,
the verified frozen reference and quantitative FrozenCorridorControl. -/
theorem frozen_good_spec (P : FrozenCorridorControl S R) :
    MeasurableSet P.good ∧ 1-P.failure ≤ S.μ.real P.good ∧
      ∀ z ∈ P.good, ∀ t ∈ Icc 0 (H : ℝ),
        ‖(S.globalData z).state t-R.path.IccExtend H.coe_nonneg t‖ ≤ P.error ∧
        ‖(S.globalData z).state t‖ ≤ P.B+P.C := by
  exact (physical_frozen_event S R P).choose_spec

/-- 02.20 paragraph 4: construct the full-state Tube, including activity,
from the actual run. All five fields are proved. -/
def FrozenCorridorControl.stateTube (P : FrozenCorridorControl S R) :
    Tube S.μ (fun z j t ↦ (S.globalData z).state t j)
      (fun j t ↦ R.path.IccExtend H.coe_nonneg t j) H P.error P.failure where
  good := P.good
  measurable_good := (frozen_good_spec P).1
  mass := (frozen_good_spec P).2.1
  error_nonneg := frozenCorridorError_nonneg S.data S.regular H.coe_nonneg
    P.hU P.hB P.hC P.hd0 P.hdw P.hΔu P.hΔq
  distance := by
    intro z hz j t ht
    exact (norm_le_pi_norm ((S.globalData z).state t-
      R.path.IccExtend H.coe_nonneg t) j).trans ((frozen_good_spec P).2.2 z hz t ht).1

/-- 02.20 RP10: explicit score error from the full-state corridor,
including value-writing and residue feedback through the complete drift. -/
def FrozenCorridorControl.scoreError (P : FrozenCorridorControl S R)
    (f : C(NativeReadState n T, ℝ)) (hf : LocallyLipschitz f) : ℝ :=
  2 * physicalScoreConstant f hf (P.B+P.C) * P.error

/-- 02.20 RP10: construct a native score Tube on exactly the state
Tube's event, from physical C1 regularity and the derived full-state bound. -/
def FrozenCorridorControl.scoreTube (P : FrozenCorridorControl S R)
    (f : C(NativeReadState n T, ℝ)) (hf : LocallyLipschitz f) :
    Tube S.μ (frozenScoreActual S f) (frozenScoreReference R f)
      H (P.scoreError f hf) P.failure where
  good := P.good
  measurable_good := (frozen_good_spec P).1
  mass := (frozen_good_spec P).2.1
  error_nonneg := mul_nonneg (mul_nonneg (by norm_num) (NNReal.coe_nonneg _))
    P.stateTube.error_nonneg
  distance := by
    intro z hz i t ht
    have he := (frozen_good_spec P).2.2 z hz t ht
    have hr : ‖(R.realPath t).val‖ ≤ P.B+P.C := by
      change ‖R.path.IccExtend H.coe_nonneg t‖ ≤ P.B+P.C
      rw [show R.path.IccExtend H.coe_nonneg t = R.path ⟨t, ht⟩ from
        Set.IccExtend_val H.coe_nonneg R.path ⟨t, ht⟩]
      exact (P.reference_bound ⟨t, ht⟩).trans (le_add_of_nonneg_right P.hC)
    exact (physicalScore_fullState_bound f hf ((S.globalData z).realPath t)
      (R.realPath t) he.2 hr i).trans
      (mul_le_mul_of_nonneg_left he.1 (mul_nonneg (by norm_num) (NNReal.coe_nonneg _)))

/-- 02.20 paragraph 4/RP10: three certificates and their SAME event.
This is an output package, never a premise of its construction theorem. -/
structure FrozenTubeFamily (S : PhysicalNoiseData Ω N n T Λ J 𝒩) {H : ℝ≥0}
    (R : FrozenReference S.data H) (P : FrozenCorridorControl S R)
    (hreads : PhysicalScoreRegularity S.reads) where
  state : Tube S.μ (fun z j t ↦ (S.globalData z).state t j)
    (fun j t ↦ R.path.IccExtend H.coe_nonneg t j) H P.error P.failure
  attention : Tube S.μ (frozenScoreActual S S.reads.attention)
    (frozenScoreReference R S.reads.attention)
    H (P.scoreError S.reads.attention hreads.attention) P.failure
  output : Tube S.μ (frozenScoreActual S S.reads.output)
    (frozenScoreReference R S.reads.output)
    H (P.scoreError S.reads.output hreads.output) P.failure
  same_attention : attention.good = state.good
  same_output : output.good = state.good

/-- 02.20 paragraph 4/RP10: under primitive physical Brownian run data,
a probability measure, a verified deterministic frozen reference, the explicit
input/focus/start/noise budgets and strict arithmetic clearance in P, and C1
regularity of both physical native scores, construct state, attention and output
Tubes on ONE measurable event of mass >=1-P.failure. Neither a corridor nor
event mass for innovations nor actual equations are assumed. The full-state
error is 2(d0+dw+K(Delta_u+Delta_q)+MH)exp(2KH); score errors are 2KY,2KO
times that error. This is the paragraph-4 full-state corridor, not RP9's
sharper activity-only convolution formula. -/
theorem physical_frozen_tubes (S : PhysicalNoiseData Ω N n T Λ J 𝒩)
    [IsProbabilityMeasure S.μ] {H : ℝ≥0} (R : FrozenReference S.data H)
    (P : FrozenCorridorControl S R) (hreads : PhysicalScoreRegularity S.reads) :
    Nonempty (FrozenTubeFamily S R P hreads) := by
  exact ⟨⟨P.stateTube, P.scoreTube _ hreads.attention,
    P.scoreTube _ hreads.output, rfl, rfl⟩⟩

/-- 02.20 paragraph 4/RP10, canonical presence:
the complete primitive hypotheses of AmplitudeData plus a probability
measure, verified frozen reference, quantitative control P and physical C1
scores produce the three common-event Tubes. The presence derivative identity
is calculated as in completeRun_constantAmplitude, not a new assumption.
Sharp activity-only RP7/RP9 constants and state-dependent noise remain open. -/
theorem constantAmplitude_frozenTubes (D : AmplitudeData Ω N n T Λ J 𝒩)
    [IsProbabilityMeasure D.μ] {H : ℝ≥0}
    (R : FrozenReference D.toPhysicalNoiseData.data H)
    (P : FrozenCorridorControl D.toPhysicalNoiseData R)
    (hreads : PhysicalScoreRegularity D.reads) :
    Nonempty (FrozenTubeFamily D.toPhysicalNoiseData R P hreads) := by
  let : IsProbabilityMeasure D.toPhysicalNoiseData.μ :=
    (inferInstance : IsProbabilityMeasure D.μ)
  exact physical_frozen_tubes D.toPhysicalNoiseData R P hreads

end
end MindFormal
