import MindFormal.Example.A891RecordCoexistence.NativeProgram
import MindFormal.Example.A891RecordCoexistence.CompleteContrast
import MindFormal.Run.A640SharedReports.OriginalCoordinates
import MindFormal.Tools.A641Awareness.LinearTrials
import MindFormal.Tools.ReceiptTiming.IntegralGronwall

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A891RecordCoexistence.Native
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableScopeRepair PageReductions
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev valueSource : Coord := .inr (.inr (.inl (0,0,())))
abbrev secondValue : Coord := .inr (.inr (.inl (0,1,())))

theorem plateau_residual (u : Fin 1 → ℝ) (z : MindState (Fin 1) 2 Unit Unit)
    (hc : SmoothPresence.presence (mindTrace z 0) = 1)
    (hd : assembledPresenceRate (canonicalPresenceData mind.drift) z 0 = 0) :
    assembledResidual (canonicalPresenceData mind.drift) u z () 0 =
      u 0 - mindValue z 0 0 () ∧
    assembledResidual (canonicalPresenceData mind.drift) u z () 1 =
      -mindValue z 0 1 () := by
  change (delivery u 0 + ∑ j : Fin 1,
    (assembledPresenceRate (canonicalPresenceData mind.drift) z j -
      SmoothPresence.presence (mindTrace z j) / 1) * mindValue z j 0 ()) = _ ∧
    (delivery u 1 + ∑ j : Fin 1,
    (assembledPresenceRate (canonicalPresenceData mind.drift) z j -
      SmoothPresence.presence (mindTrace z j) / 1) * mindValue z j 1 ()) = _
  simp [hc, hd, CompanionNativeSupport.SingularBoundary.delivery, sub_eq_add_neg]

theorem plateau_second_drift (u q : Fin 1 → ℝ)
    (z : MindState (Fin 1) 2 Unit Unit)
    (hc : SmoothPresence.presence (mindTrace z 0) = 1)
    (hd : assembledPresenceRate (canonicalPresenceData mind.drift) z 0 = 0) :
    assembledDrift (canonicalPresenceData mind.drift) u q z secondValue =
      -mindValue z 0 1 () := by
  change SmoothPresence.presence (mindTrace z 0) * 1 *
    assembledResidual (canonicalPresenceData mind.drift) u z () 1 = _
  rw [hc, one_mul, one_mul, (plateau_residual u z hc hd).2]

/-- A controlled box from the native signed equation, without capping III. -/
theorem scalar_box (w ξ : ℝ → ℝ) (hw : Continuous w)
    (eqn : ∀ t ∈ Icc (0 : ℝ) 1, w t = (∫ s in (0 : ℝ)..t, -w s) + ξ t)
    (noise : ∀ t ∈ Icc (0 : ℝ) 1, |ξ t| ≤ 1 / 1000) : |w 1| < 3 / 1000 := by
  have hg := ReceiptTiming.integral_gronwall (by norm_num : (0 : ℝ) ≤ 1)
    (fun _ ↦ 1) (fun t ↦ |w t|) continuous_const hw.abs (fun _ _ ↦ zero_le_one)
    (A := 1 / 1000) (by
      intro t ht
      rw [eqn t ht]
      calc
        _ ≤ |∫ s in (0 : ℝ)..t, -w s| + |ξ t| := abs_add_le _ _
        _ ≤ (∫ s in (0 : ℝ)..t, |w s|) + 1 / 1000 := by
          exact add_le_add (by simpa only [abs_neg] using
            (intervalIntegral.abs_integral_le_integral_abs
              (f := fun s ↦ -w s) ht.1)) (noise t ht)
        _ = _ := by simp only [one_mul]; ring)
  have hh := hg 1 (by norm_num)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hh
  exact hh.trans_lt (by nlinarith [Real.exp_one_lt_three])

variable {Ω A : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Coord → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := fun _ ↦ 1) (n := fun _ ↦ 2)
    (V := fun _ ↦ Unit) (Λ := fun _ ↦ Unit) hB)
  (hmember : ∀ a, E.observed.member a = mind)

include hmember

/-- The signed acquisition coordinate uses its original Brownian row. -/
theorem second_innovation (a : A) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ 1 →
      CompleteProjection.coordinateInnovation E a secondValue t ω =
        (1 / 1000) * (B valueSource t ω - B valueSource 0 ω) := by
  have hh := A640SharedReports.coordinate_constant_innovation E a 1 secondValue
    (fun j ↦ if j = valueSource then 1 / 1000 else 0) (by
      intro t ω j
      rw [hmember a]
      rfl)
  filter_upwards [hh] with ω hh t ht
  rw [hh t ht, Finset.sum_eq_single valueSource]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

def originalTube : Set Ω :=
  (BrownianFiltration.future B 0) ⁻¹' A641Awareness.linearGrid 1 (fun _ ↦ 0) 1

omit E hmember in
include hB in
theorem originalTube_positive : 0 < μ.real (originalTube (B := B)) := by
  rw [originalTube, A641Awareness.linearGrid_future_mass hB]
  exact A641Awareness.linearGrid_pos hB 1 (fun _ ↦ 0) (by norm_num) (by norm_num)

/-- On a positive original-source tube, the full III second value stays
small. The report law itself does not condition on or discard this tube. -/
theorem native_second_box (floor : A674GeneralNoise.FloorOnly E)
    (hstart : ∀ᵐ ω ∂μ, ∀ a, E.observed.path a 0 ω = start.val) :
    ∀ᵐ ω ∂μ, ω ∈ originalTube (B := B) →
      ∀ a, |mindValue (E.observed.path a 1 ω) 0 1 ()| < 3 / 1000 := by
  filter_upwards [ae_all_iff.mpr (second_innovation E hmember),
    CompanionFoundations.unreflected_push E floor, hstart,
    complete_trace_plateau E hmember hstart, E.observed.physical,
    A641Awareness.linearGrid_future_allTime hB 1 0 (fun _ ↦ 0) 1]
    with ω hn hp hs hr hphys htube tubeMember a
  let w : ℝ → ℝ := fun t ↦ mindValue (E.observed.path a t.toNNReal ω) 0 1 ()
  let ξ : ℝ → ℝ := fun t ↦ (1 / 1000) *
    (B valueSource t.toNNReal ω - B valueSource 0 ω)
  have hw : Continuous w := (continuous_apply secondValue).comp
    ((E.observed.continuous a ω).comp continuous_real_toNNReal)
  have he : ∀ t ∈ Icc (0 : ℝ) 1,
      w t = (∫ s in (0 : ℝ)..t, -w s) + ξ t := by
    intro t ht
    have ht1 : t.toNNReal ≤ (1 : ℝ≥0) := Real.toNNReal_le_iff_le_coe.mpr ht.2
    have hh := hn a t.toNNReal ht1
    rw [CompleteProjection.coordinateInnovation,
      hp a t.toNNReal secondValue (by intro i hi; cases hi), hs a] at hh
    rw [setIntegral_Ioc_timeMeasure, Real.coe_toNNReal _ ht.1] at hh
    have hi : (∫ s in (0 : ℝ)..t, CompleteProjection.writer E a s.toNNReal ω
        secondValue) = ∫ s in (0 : ℝ)..t, -w s := by
      apply intervalIntegral.integral_congr_Ioo_of_le ht.1
      intro s hs'
      have hs1 : s.toNNReal ≤ (1 : ℝ≥0) :=
        Real.toNNReal_le_iff_le_coe.mpr (hs'.2.le.trans ht.2)
      have hpr := plateau_rate _ (hr a s.toNNReal hs1).le (hphys a s.toNNReal)
      change assembledDrift (E.observed.member a).drift _ _ _ secondValue = -w s
      rw [hmember a]
      exact plateau_second_drift _ _ _ hpr.1 hpr.2
    rw [hi] at hh
    change w t - 0 - _ - 0 = ξ t at hh
    linarith only [hh]
  have hnoise : ∀ t ∈ Icc (0 : ℝ) 1, |ξ t| ≤ 1 / 1000 := by
    intro t ht
    have hb := htube tubeMember valueSource t.toNNReal
      (Real.toNNReal_le_iff_le_coe.mpr ht.2)
    simp only [zero_add, zero_mul, sub_zero] at hb
    dsimp only [ξ]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1000)]
    nlinarith
  simpa only [w, Real.toNNReal_one] using scalar_box w ξ hw he hnoise

end
end MindFormal.A891RecordCoexistence.Native
