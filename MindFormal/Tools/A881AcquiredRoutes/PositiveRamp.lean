import MindFormal.Tools.A881AcquiredRoutes.RampRegularity
set_option linter.style.header false

/-! Positive coactivation writes both directions from the zero bank.
The same exact full-II ramp banks can be arbitrarily weak: positivity of
an acquired edge alone supplies no read margin or finite access. -/
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set MeasureTheory

theorem ramp_positive {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : 0 < t) : 0 < ramp t₀ t :=
  lt_min (div_pos ht ht₀) zero_lt_one

theorem traceRamp_positive {ρ t₀ t : ℝ} (hρ : 0 < ρ) (ht₀ : 0 < t₀) (ht : 0 < t) :
    0 < traceRamp ρ t₀ t := by
  rw [traceRamp_convolution ρ t₀ ht.le]
  apply mul_pos hρ
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    (((by fun_prop : Continuous (fun s : ℝ => Real.exp (-ρ * (t - s)))).mul
      (ramp_continuous t₀)).intervalIntegrable 0 t)
    (fun s hs => mul_pos (Real.exp_pos _) (ramp_positive ht₀ hs.1)) ht

variable {I : Type*} [Fintype I]

theorem rampRow_positive {m β ρ t₀ t : ℝ} (hm : 0 < m) (hβ : 0 < β)
    (hβ1 : β < 1) (hρ : 0 < ρ) (ht₀ : 0 < t₀) (ht : 0 < t)
    (a U : I → ℝ) (i : I) (hai : 0 < a i) (hU : 0 ≤ U i) :
    0 < rampRow m β ρ t₀ a U i t := by
  rw [rampRow_integral m β ρ t₀ a U i ht.le]
  have hcoef : Continuous (rampRowCoefficient m β ρ t₀ a U i) := by
    unfold rampRowCoefficient
    have := ramp_continuous t₀
    have := traceRamp_continuous ρ t₀
    fun_prop
  have hforc : Continuous (rampRowForcing m β ρ t₀ a U i) := by
    unfold rampRowForcing
    have := ramp_continuous t₀
    have := traceRamp_continuous ρ t₀
    fun_prop
  have hprim : Continuous (fun s => ∫ v in (0 : ℝ)..s,
      rampRowCoefficient m β ρ t₀ a U i v) :=
    intervalIntegral.continuous_primitive hcoef.intervalIntegrable 0
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    (((Real.continuous_exp.comp (continuous_const.sub hprim)).mul hforc).intervalIntegrable 0 t)
    _ ht
  intro s hs
  apply mul_pos (Real.exp_pos _)
  unfold rampRowForcing
  apply mul_pos (mul_pos hm (traceRamp_positive hρ ht₀ hs.1))
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.mpr hβ1).le hU)
    (mul_pos (mul_pos hβ hai) (ramp_positive ht₀ hs.1))

theorem ramp_bidirectional {m β ρ t₀ t : ℝ} (hm : 0 < m) (hβ : 0 < β)
    (hβ1 : β < 1) (hρ : 0 < ρ) (ht₀ : 0 < t₀) (ht : 0 < t)
    (a U : I → ℝ) (hU : ∀ i, 0 ≤ U i) (i j : I) (hi : 0 < a i) (hj : 0 < a j) :
    0 < rampRelation m β ρ t₀ a U t i j ∧
      0 < rampRelation m β ρ t₀ a U t j i := by
  exact ⟨mul_pos hj (rampRow_positive hm hβ hβ1 hρ ht₀ ht a U i hi (hU i)),
    mul_pos hi (rampRow_positive hm hβ hβ1 hρ ht₀ ht a U j hj (hU j))⟩

theorem arbitrarily_weak_positive_ramp {m β ρ t₀ δ : ℝ} (hm : 0 < m) (hβ : 0 < β)
    (hβ1 : β < 1) (hρ : 0 < ρ) (ht₀ : 0 < t₀) (hδ : 0 < δ)
    (a U : I → ℝ) (ha : ∀ i, 0 < a i) (hU : ∀ i, 0 ≤ U i) :
    ∃ t > 0, ∀ i j, 0 < rampRelation m β ρ t₀ a U t i j ∧
      |rampRelation m β ρ t₀ a U t i j| < δ := by
  have hnear (i j) : ∀ᶠ t in nhds (0 : ℝ),
      |rampRelation m β ρ t₀ a U t i j| < δ := by
    have hc : Continuous (fun t => |rampRelation m β ρ t₀ a U t i j|) :=
      (continuous_const.mul (rampRow_continuous m β ρ t₀ a U i)).abs
    apply hc.continuousAt.eventually_lt_const
    simpa only [rampRelation_zero, abs_zero] using hδ
  have hall : ∀ᶠ t in nhds (0 : ℝ), ∀ i j,
      |rampRelation m β ρ t₀ a U t i j| < δ :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j => hnear i j))
  obtain ⟨t, ht, hb⟩ := Filter.Eventually.exists
    ((hall.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), t ∈ Ioi 0))
  refine ⟨t, hb, fun i j => ⟨?_, ht i j⟩⟩
  exact (ramp_bidirectional hm hβ hβ1 hρ ht₀ hb a U hU i j (ha i) (ha j)).1

end
end MindFormal.A881AcquiredRoutes
