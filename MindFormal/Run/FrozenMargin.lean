import MindFormal.Run.FrozenTubes
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 02.20 RP12: the constructed physical state at
each real time is measurable, derived from primitive-data adaptation. No
measurability of the solved path or of its threshold event is assumed. -/
theorem frozen_actual_measurable (S : PhysicalNoiseData Ω N n T Λ J 𝒩) (t : ℝ) :
    Measurable (fun z ↦ (S.globalData z).realPath t) := by
  exact (physicalBrownian_adapted_stopping S).1.measurable (i := t.toNNReal)

/-- 02.20 RP12: each actual finite state coordinate is measurable from
the primitive Brownian run hypotheses, including its F0 completion input. -/
theorem frozen_coordinate_measurable (S : PhysicalNoiseData Ω N n T Λ J 𝒩)
    (j : CoordinateIndex (Fin N) n T Λ) (t : ℝ) :
    Measurable (fun z ↦ (S.globalData z).state t j) := by
  exact (measurable_pi_apply j).comp
    (measurable_subtype_coe.comp (frozen_actual_measurable S t))

/-- 02.20 RP12: any continuous physical native read of the constructed
path is measurable at every time; C1 is not needed here. -/
theorem frozen_score_measurable (S : PhysicalNoiseData Ω N n T Λ J 𝒩)
    (f : C(NativeReadState n T, ℝ)) (i : Fin N) (t : ℝ) :
    Measurable (fun z ↦ frozenScoreActual S f z i t) := by
  exact f.continuous.measurable.comp
    ((physicalReadState i).continuous.measurable.comp (frozen_actual_measurable S t))

variable {S : PhysicalNoiseData Ω N n T Λ J 𝒩} [IsProbabilityMeasure S.μ]
    {H : ℝ≥0} {R : FrozenReference S.data H}

/-- 02.20 RP12's common-event conjunction: with
primitive data, probability measure, verified reference, quantitative control
and physical C1 regularity of both scores, protect one state coordinate and
one read of EACH score (at possibly different times/labels). Each reference
margin must exceed its derived distance. The measurable JOINT actual event
has mass >=1-P.failure; no additional union penalty or independence is used.
These are actual constructed paths and Tubes, not arbitrary assumed corridors. -/
theorem frozen_joint_margin (P : FrozenCorridorControl S R)
    (hreads : PhysicalScoreRegularity S.reads)
    (j : CoordinateIndex (Fin N) n T Λ) (iY iO : Fin N)
    {tX tY tO lX lY lO : ℝ}
    (htX : tX ∈ Icc 0 (H : ℝ)) (htY : tY ∈ Icc 0 (H : ℝ))
    (htO : tO ∈ Icc 0 (H : ℝ))
    (hmX : lX + P.error < R.path.IccExtend H.coe_nonneg tX j)
    (hmY : lY + P.scoreError S.reads.attention hreads.attention <
      frozenScoreReference R S.reads.attention iY tY)
    (hmO : lO + P.scoreError S.reads.output hreads.output <
      frozenScoreReference R S.reads.output iO tO) :
    MeasurableSet {z | lX < (S.globalData z).state tX j ∧
      lY < frozenScoreActual S S.reads.attention z iY tY ∧
      lO < frozenScoreActual S S.reads.output z iO tO} ∧
    1-P.failure ≤ S.μ.real {z | lX < (S.globalData z).state tX j ∧
      lY < frozenScoreActual S S.reads.attention z iY tY ∧
      lO < frozenScoreActual S S.reads.output z iO tO} := by
  constructor
  · exact (measurableSet_lt measurable_const (frozen_coordinate_measurable S j tX)).inter
      ((measurableSet_lt measurable_const
        (frozen_score_measurable S S.reads.attention iY tY)).inter
        (measurableSet_lt measurable_const (frozen_score_measurable S S.reads.output iO tO)))
  · apply P.stateTube.mass.trans (measureReal_mono ?_)
    intro z hz
    have hx := (abs_le.mp (P.stateTube.distance z hz j tX htX)).1
    have hy := (abs_le.mp
      ((P.scoreTube _ hreads.attention).distance z hz iY tY htY)).1
    have ho := (abs_le.mp ((P.scoreTube _ hreads.output).distance z hz iO tO htO)).1
    exact ⟨by linarith, by linarith, by linarith⟩

/-- 02.20 RP12/RP14: the already constructed
full-state Tube transfers a reference lead increase exceeding four errors
between two horizon times to the actual lead, on the SAME common event.
Primitive data, probability measure, verified reference and quantitative
control P suffice; this proves net growth, not monotonicity between the times. -/
theorem frozen_lead_growth (P : FrozenCorridorControl S R)
    (i j : CoordinateIndex (Fin N) n T Λ) {s t : ℝ}
    (hs : s ∈ Icc 0 (H : ℝ)) (ht : t ∈ Icc 0 (H : ℝ))
    (hm : 4 * P.error <
      (R.path.IccExtend H.coe_nonneg t i - R.path.IccExtend H.coe_nonneg t j) -
      (R.path.IccExtend H.coe_nonneg s i - R.path.IccExtend H.coe_nonneg s j)) :
    ∀ z ∈ P.good, (S.globalData z).state s i-(S.globalData z).state s j <
      (S.globalData z).state t i-(S.globalData z).state t j := by
  exact tube_lead_growth S.μ P.stateTube i j hs ht hm

end
end MindFormal
