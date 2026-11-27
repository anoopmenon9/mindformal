import MindFormal.Tools.A699Shared.TruncatedTime
import MindFormal.Tools.A699Shared.ResidualMean
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- The earliest probability level in the certified finite range. An
unattained level has value infinity. This also handles discontinuous
certificates without pretending their inverses are ordinary inverses. -/
def probabilityDeadline (H : ℝ≥0) (P : ℝ≥0 → ℝ) (p : ℝ) : ℝ≥0∞ :=
  sInf {t | ∃ s : ℝ≥0, s ≤ H ∧ p ≤ P s ∧ t = s}

theorem probabilityDeadline_antitone {H : ℝ≥0} {P Q : ℝ≥0 → ℝ}
    (hPQ : ∀ t, t ≤ H → P t ≤ Q t) (p : ℝ) :
    probabilityDeadline H Q p ≤ probabilityDeadline H P p := by
  apply le_sInf
  rintro t ⟨s, hs, hp, rfl⟩
  exact sInf_le ⟨s, hs, hp.trans (hPQ s hs), rfl⟩

/-- SF14's inverse-level bracket on the same certified range as the
finite-horizon probability bounds. No extrapolation beyond that range
and no regularity or strict monotonicity of a certificate is required. -/
theorem probabilityDeadline_bracket {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (τ : Ω → ℝ≥0∞) (H : ℝ≥0) (lo hi : ℝ≥0 → ℝ)
    (hb : ∀ t, t ≤ H → lo t ≤ μ.real {ω | τ ω ≤ t} ∧
      μ.real {ω | τ ω ≤ t} ≤ hi t) (p : ℝ) :
    probabilityDeadline H hi p ≤
      probabilityDeadline H (fun t ↦ μ.real {ω | τ ω ≤ t}) p ∧
    probabilityDeadline H (fun t ↦ μ.real {ω | τ ω ≤ t}) p ≤
      probabilityDeadline H lo p :=
  ⟨probabilityDeadline_antitone (fun t ht ↦ (hb t ht).2) p,
    probabilityDeadline_antitone (fun t ht ↦ (hb t ht).1) p⟩

/-- A certified success lower bound bounds the actual residual event. -/
theorem residual_probability_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (τ : Ω → ℝ≥0∞) (hm : Measurable τ)
    (H : ℝ≥0) {p : ℝ} (hp : p ≤ μ.real {ω | τ ω ≤ H}) :
    μ {ω | (H : ℝ≥0∞) < τ ω} ≤ ENNReal.ofReal (1 - p) := by
  have hs := measurableSet_le hm (measurable_const (a := (H : ℝ≥0∞)))
  have hc : {ω | (H : ℝ≥0∞) < τ ω} = {ω | τ ω ≤ H}ᶜ := by ext ω; simp
  rw [hc, measure_compl hs (measure_ne_top _ _), measure_univ]
  have he : 1 - μ {ω | τ ω ≤ H} = ENNReal.ofReal (1 - μ.real {ω | τ ω ≤ H}) := by
    rw [measureReal_def, ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg,
      ENNReal.ofReal_one, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [he]
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_left hp 1)

/-- Integrate a finite-range lower certificate and attach the original
conditional geometric tail. The finite mean is derived, not assumed. -/
theorem geometric_mean_certificate {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (τ : Ω → ℝ≥0∞) (hm : Measurable τ)
    (H Δ : ℝ≥0) (hΔ : 0 < Δ) {π : ℝ} (hπ : 0 < π) (hπ1 : π ≤ 1)
    (lo : ℝ → ℝ)
    (hlo : ∀ t ∈ Icc (0 : ℝ) H, lo t ≤ μ.real {ω | τ ω ≤ ENNReal.ofReal t})
    (htail : ∀ n : ℕ, μ {ω | ((H + n * Δ : ℝ≥0) : ℝ≥0∞) < τ ω} ≤
      μ {ω | (H : ℝ≥0∞) < τ ω} * ENNReal.ofReal (1 - π) ^ n) :
    (∫⁻ ω, τ ω ∂μ) ≤
      (∫⁻ t in Ioo (0 : ℝ) H, ENNReal.ofReal (1 - lo t)) +
        ENNReal.ofReal (1 - lo H) * Δ / ENNReal.ofReal π ∧
      (∫⁻ ω, τ ω ∂μ) < ∞ := by
  have hq : 0 ≤ 1 - π := sub_nonneg.mpr hπ1
  have hmean := mean_le_cap_add_geometric τ hm H Δ hΔ (measure_ne_top _ _)
    (ENNReal.ofReal_lt_one.mpr (by linarith)) htail
  have he : 1 - ENNReal.ofReal (1 - π) = ENNReal.ofReal π := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hq]
    congr 1
    ring
  rw [he] at hmean
  have hcap := (truncated_mean_bounds τ hm H lo (fun _ ↦ 1)
    (fun t ht ↦ ⟨hlo t ⟨ht.1.le, ht.2.le⟩, measureReal_le_one⟩)).2
  have hres := residual_probability_le τ hm H
    (by simpa only [ENNReal.ofReal_coe_nnreal] using hlo H ⟨H.coe_nonneg, le_rfl⟩)
  refine ⟨hmean.1.trans (add_le_add hcap ?_), hmean.2⟩
  exact ENNReal.div_le_div_right (mul_le_mul hres le_rfl bot_le bot_le) _

end
end MindFormal.A699Shared
