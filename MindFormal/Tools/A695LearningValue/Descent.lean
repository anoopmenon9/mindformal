import MindFormal.Tools.CountableScopeRepair.Tail

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration CountableScopeRepair
open scoped NNReal ENNReal

variable {Ω J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : J → ℝ≥0 → Ω → ℝ}

/-- The one-sided original-row terminal bound retains all shared loadings. -/
theorem row_upper_tail (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (f : OriginalRow ℱ μ H J) {z Q : ℝ} (hz : 0 < z) (hQ : 0 < Q)
    (budget : ∀ᵐ ω ∂μ, sourceEnergy H f ω ≤ ENNReal.ofReal Q) :
    μ.real {ω | z ≤ rowCont hB H f H ω} ≤ Real.exp (-z ^ 2 / (2 * Q)) := by
  have hp := row_exp_bound hB H f z hQ.le (div_pos hz hQ) (σ := 1) (by simp)
  have he : -(z / Q) * z + (z / Q) ^ 2 * Q / 2 = -z ^ 2 / (2 * Q) := by
    field_simp
    ring
  rw [he] at hp
  have hs : {ω | z ≤ rowCont hB H f H ω} ≤ᵐ[μ]
      {ω | (∃ t ≤ H, z ≤ 1 * rowCont hB H f t ω) ∧
        sourceEnergy H f ω ≤ ENNReal.ofReal Q} := by
    filter_upwards [budget] with ω hb hzω
    exact ⟨⟨H, le_rfl, by simpa only [one_mul] using hzω⟩, hb⟩
  have hl := (measure_mono_ae hs).trans hp
  simpa only [measureReal_def, ENNReal.toReal_ofReal (Real.exp_pos _).le] using
    ENNReal.toReal_mono (by finiteness) hl

/-- At zero full original-row bracket, the stopped noise is zero. -/
theorem row_zero_budget (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (f : OriginalRow ℱ μ H J)
    (budget : ∀ᵐ ω ∂μ, sourceEnergy H f ω ≤ ENNReal.ofReal 0) :
    ∀ᵐ ω ∂μ, rowCont hB H f H ω = 0 := by
  have hz := row_zero_energy hB H f
  have ha : ∀ᵐ ω ∂μ, ω ∉ {ω | (∃ t ≤ H, 0 < |rowCont hB H f t ω|) ∧
      sourceEnergy H f ω = 0} := ae_iff.mpr (by simpa only [not_not, mem_ofPred_eq] using hz)
  filter_upwards [budget, ha] with ω hb hn
  by_contra hh
  apply hn
  exact ⟨⟨H, le_rfl, abs_pos.mpr hh⟩, by simpa using hb⟩

/-- A stopped drift/covariance budget plus the exact original innovation
implies a strict descent probability. The signed correction allowance is
paid once, and the tail has no factor of two. -/
theorem descent_probability (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (f : OriginalRow ℱ μ H J) (initial final : Ω → ℝ)
    (hf : Measurable final) (hi : Measurable initial) (good : Set Ω)
    {Jd Δ Q εbox ε : ℝ} (hQ : 0 ≤ Q) (he : ε ∈ Ioo (0 : ℝ) 1)
    (box : μ.real goodᶜ ≤ εbox)
    (budget : ∀ᵐ ω ∂μ, sourceEnergy H f ω ≤ ENNReal.ofReal Q)
    (drift : ∀ᵐ ω ∂μ, ω ∈ good →
      final ω - initial ω ≤ -Jd + Δ + rowCont hB H f H ω)
    (margin : Δ + Real.sqrt (2 * Q * Real.log (1 / ε)) < Jd) :
    1 - εbox - ε ≤ μ.real {ω | final ω < initial ω} := by
  have hsqrt : 0 ≤ Real.sqrt (2 * Q * Real.log (1 / ε)) := Real.sqrt_nonneg _
  have hz : 0 < Jd - Δ := by linarith
  have hbad : μ.real {ω | initial ω ≤ final ω} ≤ εbox + ε := by
    by_cases hq0 : Q = 0
    · have hn := row_zero_budget hB H f (by simpa only [hq0] using budget)
      have hs : {ω | initial ω ≤ final ω} ≤ᵐ[μ] goodᶜ := by
        filter_upwards [drift, hn] with ω hd hnω hfail hg
        have hh := hd hg
        rw [hnω] at hh
        linarith
      have hl : μ.real {ω | initial ω ≤ final ω} ≤ μ.real goodᶜ :=
        ENNReal.toReal_mono (by finiteness) (measure_mono_ae hs)
      exact (hl.trans box).trans (by linarith [he.1])
    · have hqp : 0 < Q := lt_of_le_of_ne hQ (Ne.symm hq0)
      have hlog : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div he.1).mpr he.2)
      have htail := row_upper_tail hB H f hz hqp budget
      have hs : {ω | initial ω ≤ final ω} ≤ᵐ[μ]
          goodᶜ ∪ {ω | Jd - Δ ≤ rowCont hB H f H ω} := by
        filter_upwards [drift] with ω hd hfail
        by_cases hg : ω ∈ good
        · apply Or.inr
          change Jd - Δ ≤ rowCont hB H f H ω
          have hh := hd hg
          linarith
        · exact Or.inl hg
      have hu : μ.real {ω | initial ω ≤ final ω} ≤
          μ.real goodᶜ + μ.real {ω | Jd - Δ ≤ rowCont hB H f H ω} :=
        (ENNReal.toReal_mono (by finiteness) (measure_mono_ae hs)).trans
          (measureReal_union_le _ _)
      have hsq := Real.sq_sqrt (show 0 ≤ 2 * Q * Real.log (1 / ε) by positivity)
      have hzsq : 2 * Q * Real.log (1 / ε) ≤ (Jd - Δ) ^ 2 := by
        nlinarith
      have hexp : Real.exp (-(Jd - Δ) ^ 2 / (2 * Q)) ≤ ε := by
        have hfrac : -(Jd - Δ) ^ 2 / (2 * Q) ≤ -Real.log (1 / ε) := by
          apply (div_le_iff₀ (by positivity : 0 < 2 * Q)).mpr
          nlinarith
        calc
          _ ≤ Real.exp (-Real.log (1 / ε)) := Real.exp_le_exp.mpr hfrac
          _ = ε := by rw [Real.log_div one_ne_zero he.1.ne', Real.log_one, zero_sub,
            neg_neg, Real.exp_log he.1]
      linarith
  have hm : MeasurableSet {ω | final ω < initial ω} := measurableSet_lt hf hi
  have hc : μ.real {ω | final ω < initial ω} + μ.real {ω | initial ω ≤ final ω} = 1 := by
    have ht := measureReal_add_measureReal_compl hm (μ := μ)
    simpa only [compl_ofPred, not_lt, probReal_univ] using ht
  linarith

end
end MindFormal.A695LearningValue
