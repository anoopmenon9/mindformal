import MindFormal.Example.A891RecordCoexistence.NativeMovement

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A891RecordCoexistence.Native
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld PageReductions
open scoped NNReal

theorem plateau_gain (u : Fin 1 → ℝ) (z : MindState (Fin 1) 2 Unit Unit)
    (hc : SmoothPresence.presence (mindTrace z 0) = 1)
    (hd : assembledPresenceRate (canonicalPresenceData mind.drift) z 0 = 0) :
    rowGain (canonicalPresenceData mind.drift) u z =
      (1 + Saturation.ratio (|u 0 - mindValue z 0 0 ()| + |mindValue z 0 1 ()|)) / 100 := by
  change (1 + 1 * Saturation.ratio
    (|assembledResidual (canonicalPresenceData mind.drift) u z () 0| +
      |assembledResidual (canonicalPresenceData mind.drift) u z () 1|)) / 100 = _
  rw [(plateau_residual u z hc hd).1, (plateau_residual u z hc hd).2, abs_neg, one_mul]

/-- Actual acquisition reduces the surprise gain on the original-source
box; the gain is neither frozen nor replaced in II or III. -/
theorem strict_gain_drop {m v₀ v₁ : ℝ} (hm : 2 ≤ m)
    (hc : v₀ - v₁ = m * (1 - Real.exp (-1))) (hb : |v₁| < 3 / 1000) :
    (1 + Saturation.ratio (|m - v₀| + |v₁|)) / 100 <
      (1 + Saturation.ratio m) / 100 := by
  have he : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_lt_iff₀ (Real.exp_pos 1)]
    nlinarith [Real.exp_one_gt_d9]
  have hv : m - v₀ = m * Real.exp (-1) - v₁ := by linarith
  have hbound : |m - v₀| ≤ m * Real.exp (-1) + |v₁| := by
    rw [hv]
    exact (abs_sub _ _).trans_eq (by
      rw [abs_of_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)])
  have hlt : |m - v₀| + |v₁| < m := by
    have hp := mul_lt_mul_of_pos_left he (by linarith : 0 < m)
    nlinarith
  have hs := Saturation.ratio_strictMono
    (add_nonneg (abs_nonneg (m - v₀)) (abs_nonneg v₁))
    (show (0 : ℝ) ≤ m by linarith) hlt
  linarith

variable {Ω A : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Coord → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := fun _ ↦ 1) (n := fun _ ↦ 2)
    (V := fun _ ↦ Unit) (Λ := fun _ ↦ Unit) hB)

def gainAt (a : A) (t : ℝ≥0) (ω : Ω) : ℝ :=
  rowGain (E.observed.member a).drift (E.observed.input t ω a) (E.observed.path a t ω)

theorem native_gain_moves (hmember : ∀ a, E.observed.member a = mind)
    (floor : A674GeneralNoise.FloorOnly E)
    (hstart : ∀ᵐ ω ∂μ, ∀ a, E.observed.path a 0 ω = start.val)
    (m : Ω → A → ℝ) (hm : ∀ ω a, 2 ≤ m ω a)
    (hu : ∀ t ω a, E.observed.input t ω a 0 = m ω a) :
    0 < μ.real (originalTube (B := B)) ∧
    ∀ᵐ ω ∂μ, ω ∈ originalTube (B := B) → ∀ a, gainAt E a 1 ω < gainAt E a 0 ω := by
  refine ⟨originalTube_positive (hB := hB), ?_⟩
  filter_upwards [native_second_box E hmember floor hstart,
    complete_contrast E hmember floor hstart m hu,
    complete_trace_plateau E hmember hstart, E.observed.physical, hstart]
    with ω hb hc hr hp hs hω a
  have hg (t : ℝ≥0) (ht : t ≤ 1) : gainAt E a t ω =
      (1 + Saturation.ratio
        (|m ω a - mindValue (E.observed.path a t ω) 0 0 ()| +
          |mindValue (E.observed.path a t ω) 0 1 ()|)) / 100 := by
    have hpr := plateau_rate _ (hr a t ht).le (hp a t)
    rw [gainAt, hmember a]
    change rowGain (canonicalPresenceData mind.drift) _ _ = _
    rw [plateau_gain _ _ hpr.1 hpr.2, hu]
  rw [hg 1 le_rfl, hg 0 zero_le, hs a]
  have hd := strict_gain_drop (hm ω a) (hc a 1 le_rfl) (hb hω a)
  simpa only [start, mindValue, sub_zero, abs_zero, add_zero,
    abs_of_nonneg (show 0 ≤ m ω a by linarith [hm ω a])] using hd

end
end MindFormal.A891RecordCoexistence.Native
