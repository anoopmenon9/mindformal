import MindFormal.Example.A891RecordCoexistence.NativeContrast
import MindFormal.Run.CompanionFoundations.Writers

set_option linter.style.header false

namespace MindFormal.A891RecordCoexistence.Native
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory ItoFiltration
open PageReductions
open scoped NNReal
open MathFin.ItoIntegralL2 (timeMeasure)
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Coord → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := fun _ ↦ 1) (n := fun _ ↦ 2)
    (V := fun _ ↦ Unit) (Λ := fun _ ↦ Unit) hB)
  (hmember : ∀ a, E.observed.member a = mind)

include hmember

/-- Equality is proved for the actual stopped original rows, not inferred
from a positive coordinate variance or a desired report law. -/
theorem equal_value_rows (k : ℕ) (a : A) :
    (E.equations.window k).rows a (.inr (.inr (.inl (0,0,())))) =
      (E.equations.window k).rows a (.inr (.inr (.inl (0,1,())))) := by
  apply Subtype.ext
  funext j
  apply Lp.ext
  apply ae_predMeasure_of_pathwise_ae
  · exact (Lp.stronglyMeasurable _).measurableSet_eq_fun (Lp.stronglyMeasurable _)
  · filter_upwards [original_loading E k] with ω hω
    rw [ae_restrict_iff' measurableSet_Ioc] at hω
    filter_upwards [hω] with t ht htk
    rw [ht htk a (.inr (.inr (.inl (0,0,())))) j,
      ht htk a (.inr (.inr (.inl (0,1,())))) j, hmember a]
    split_ifs <;> rfl

theorem equal_value_innovations (k : ℕ) (a : A) (ω : Ω) (t : ℝ) :
    innovation E k a (.inr (.inr (.inl (0,0,())))) ω t =
      innovation E k a (.inr (.inr (.inl (0,1,())))) ω t := by
  unfold innovation
  rw [equal_value_rows E hmember k a]

/-- The original D4 trace remains on the smooth presence plateau without
holding activity, gain, either writer or the focus clock. -/
theorem complete_trace_plateau
    (hstart : ∀ᵐ ω ∂μ, ∀ a, E.observed.path a 0 ω = start.val) :
    ∀ᵐ ω ∂μ, ∀ a (t : ℝ≥0), t ≤ 1 →
      1 < mindTrace (E.observed.path a t ω) 0 () := by
  filter_upwards [GivenHistoryDynamics.trace_convolution E, hstart,
    E.observed.physical] with ω he hs hp a t ht
  have hh := he a 0 () t
  rw [hmember a, hs a] at hh
  change mindTrace (E.observed.path a t ω) 0 () =
    Real.exp (-(1:ℝ)*t)*3 + 1 * ∫ s in (0:ℝ)..(t:ℝ),
      Real.exp (-1*((t:ℝ)-s))*mindActivity (state E.observed a ω s) 0 at hh
  have hi : 0 ≤ ∫ s in (0:ℝ)..(t:ℝ),
      Real.exp (-1*((t:ℝ)-s))*mindActivity (state E.observed a ω s) 0 := by
    apply intervalIntegral.integral_nonneg t.coe_nonneg
    intro s _
    exact mul_nonneg (Real.exp_pos _).le ((hp a s.toNNReal).1 0)
  have hx : Real.exp (t:ℝ) < 3 :=
    (Real.exp_le_exp.mpr ht).trans_lt Real.exp_one_lt_three
  have hinv : Real.exp (-(t:ℝ))*Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have hlow : 1 < Real.exp (-(t:ℝ))*3 := by
    rw [← hinv]
    exact mul_lt_mul_of_pos_left hx (Real.exp_pos _)
  rw [hh]
  simpa only [neg_mul, one_mul] using lt_of_lt_of_le hlow (le_add_of_nonneg_right hi)

omit hmember in
theorem plateau_rate (z : MindState (Fin 1) 2 Unit Unit)
    (hr : 1 ≤ mindTrace z 0 ()) (hphys : PhysicalMindState z) :
    SmoothPresence.presence (mindTrace z 0) = 1 ∧
      assembledPresenceRate (canonicalPresenceData mind.drift) z 0 = 0 := by
  refine ⟨SmoothPresence.scalar_saturated hr, ?_⟩
  change (∑ l : Unit, canonicalPresenceGradient SmoothPresence.presence
    (mindTrace z 0) l * 1 * (mindActivity z 0-mindTrace z 0 l)) = 0
  simp only [Fintype.sum_unique, canonicalPresenceGradient]
  rw [SmoothPresence.presence_fderiv (mindTrace z 0) (hphys.2 0)]
  have hz : SmoothPresence.slope (mindTrace z 0 ()) = 0 := by
    simp only [SmoothPresence.slope, SmoothPresence.clip,
      min_eq_right (hr.trans (le_max_left _ _)), sub_self, mul_zero]
  rw [hz]
  simp

/-- Exact acquired contrast on the complete OM1 process. The hypotheses
specify only primitive preparation and received inputs; the value path and
all native reports are conclusions of the original equations. -/
theorem complete_contrast (floor : A674GeneralNoise.FloorOnly E)
    (hstart : ∀ᵐ ω ∂μ, ∀ a, E.observed.path a 0 ω = start.val)
    (m : Ω → A → ℝ)
    (hu : ∀ t ω a, E.observed.input t ω a 0 = m ω a) :
    ∀ᵐ ω ∂μ, ∀ a (t : ℝ≥0), t ≤ 1 →
      contrast (E.observed.path a t ω) = m ω a*(1-Real.exp (-(t:ℝ))) := by
  filter_upwards [coordinate_dynamics E, E.equations.coverage,
    CompanionFoundations.unreflected_push E floor, hstart,
    complete_trace_plateau E hmember hstart, E.observed.physical]
    with ω he hcover hp hs hr hphys a t ht
  obtain ⟨k, hk⟩ := hcover 1
  let R := state E.observed a ω
  let w := fun s ↦ contrast (R s)-m ω a
  have hw : Continuous w := by
    unfold w contrast mindValue R
    exact ((continuous_apply _).comp ((E.observed.continuous a ω).comp
      continuous_real_toNNReal)).sub
      ((continuous_apply _).comp ((E.observed.continuous a ω).comp
        continuous_real_toNNReal)) |>.sub continuous_const
  have hw0 : w 0 = -m ω a := by simp [w, R, state, hs a, contrast, start, mindValue]
  have hEq : ∀ s ∈ Icc (0:ℝ) t,
      w s = w 0 + ∫ u in (0:ℝ)..s, (-1:ℝ)*w u := by
    intro s hs'
    have hs1 : s.toNNReal ≤ (1:ℝ≥0) :=
      Real.toNNReal_le_iff_le_coe.mpr (hs'.2.trans ht)
    let c0 : Coord := .inr (.inr (.inl (0,0,())))
    let c1 : Coord := .inr (.inr (.inl (0,1,())))
    have h0 := (he k a 1 hk c0).2 s.toNNReal hs1
    have h1 := (he k a 1 hk c1).2 s.toNNReal hs1
    have p0 := hp a s.toNNReal c0 (by dsimp [c0]; intro i hi; cases hi)
    have p1 := hp a s.toNNReal c1 (by dsimp [c1]; intro i hi; cases hi)
    rw [p0, add_zero, equal_value_innovations E hmember] at h0
    rw [p1, add_zero] at h1
    rw [Real.coe_toNNReal _ hs'.1] at h0 h1
    have hi := intervalIntegral.integral_sub
      ((he k a 1 hk c0).1.mono_set (by
        rw [uIcc_of_le hs'.1, uIcc_of_le (show (0:ℝ) ≤ ((1:ℝ≥0):ℝ) from by norm_num)]
        exact Icc_subset_Icc le_rfl (hs'.2.trans ht)))
      ((he k a 1 hk c1).1.mono_set (by
        rw [uIcc_of_le hs'.1, uIcc_of_le (show (0:ℝ) ≤ ((1:ℝ≥0):ℝ) from by norm_num)]
        exact Icc_subset_Icc le_rfl (hs'.2.trans ht)))
    have heq : (∫ u in (0:ℝ)..s, (-1:ℝ)*w u) =
        ∫ u in (0:ℝ)..s, writer E a ω u.toNNReal c0 -
          writer E a ω u.toNNReal c1 := by
      apply intervalIntegral.integral_congr_Ioo_of_le hs'.1
      intro u hu'
      have hu1 : u.toNNReal ≤ (1:ℝ≥0) :=
        Real.toNNReal_le_iff_le_coe.mpr (hu'.2.le.trans (hs'.2.trans ht))
      have hpr := plateau_rate (R u) (hr a u.toNNReal hu1).le (hphys a u.toNNReal)
      change (-1:ℝ)*w u = contrast (writer E a ω u.toNNReal)
      rw [writer, hmember a]
      change (-1:ℝ)*w u = contrast (assembledDrift
        (canonicalPresenceData mind.drift) _ _ (R u))
      rw [drift_contrast _ _ _ hpr.1 hpr.2, hu]
      dsimp [w]
      ring
    rw [heq, hi]
    dsimp only [w, R, state, contrast, mindValue]
    simp only [Real.toNNReal_zero]
    change _ = _ at h0 h1
    dsimp only [c0, c1] at h0 h1
    linarith only [h0, h1]
  have hv := contrast_integral_solution t.coe_nonneg hw continuous_const hEq
  rw [hw0] at hv
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_neg, mul_one] at hv
  dsimp only [w, R, state] at hv
  simpa only [Real.toNNReal_coe] using (show contrast
    (E.observed.path a t ω) = m ω a*(1-Real.exp (-(t:ℝ))) by
      simp only [Real.toNNReal_coe] at hv
      linarith only [hv])

end
end MindFormal.A891RecordCoexistence.Native
