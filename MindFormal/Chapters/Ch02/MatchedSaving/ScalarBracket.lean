import MindFormal.Tools.LocalNoise
import MindFormal.Tools.SequentialEvents
set_option linter.style.header false

namespace MindFormal.MatchedSaving
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration
open scoped NNReal ENNReal BigOperators
variable {Ω J K : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- M8 prices the integrated scalar bracket itself. Zero bracket costs
zero, irrespective of whether a coefficient envelope is positive. -/
def scalarBracketPrice (b V : ℝ) : ℝ :=
  if V = 0 then 0 else 2 * Real.exp (-b ^ 2 / (2 * V))

/-- The arbitrary-bracket scalar stage of M8, including its zero case.
Identifying the stopped integrands with the original own innovations is
a separate native obligation; it is not assumed by this theorem. -/
theorem scalar_bracket_tail (hB : BrownianFiltration μ ℱ B)
    {T H : ℝ≥0} (hH : H ≤ T) (f : J → Lp ℝ 2 (predMeasure ℱ μ T))
    {b V : ℝ} (hb : 0 < b) (hV : 0 ≤ V) :
    μ.real {ω | (∃ t ≤ H, b ≤ |itoVecCont B T f t ω|) ∧
      sqIntegral H (fun z j ↦ f j z) ω ≤ ENNReal.ofReal V} ≤ scalarBracketPrice b V := by
  by_cases hz : V = 0
  · subst V
    have hn : μ {ω | (∃ t ≤ H, b ≤ |itoVecCont B T f t ω|) ∧
        sqIntegral H (fun z j ↦ f j z) ω ≤ ENNReal.ofReal 0} = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [itoVecCont_eq_zero_of_sqIntegral hB f] with ω hω hmem
      obtain ⟨⟨t, ht, he⟩, hsq⟩ := hmem
      have hz : sqIntegral H (fun z j ↦ f j z) ω = 0 := by
        simpa only [ENNReal.ofReal_zero, nonpos_iff_eq_zero] using hsq
      rw [hω H hH hz t ht, abs_zero] at he
      exact (not_le.mpr hb) he
    rw [measureReal_def, hn, ENNReal.toReal_zero, scalarBracketPrice, ite_eq_left rfl]
  · have hv := lt_of_le_of_ne hV (Ne.symm hz)
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (itoVecCont_exp_bound_abs hB f hH hb hv)
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    simpa only [measureReal_def, scalarBracketPrice, ite_eq_right hz] using h

/-- A single measurable event carries all finite scalar bounds. No
independence is used. The bracket tests concern declared integrands;
this does not assert a native compact enclosure or a stopped-driver adapter. -/
theorem scalar_joint_event [Fintype K] (hB : BrownianFiltration μ ℱ B)
    {T H : ℝ≥0} (hH : H ≤ T) (f : K → J → Lp ℝ 2 (predMeasure ℱ μ T))
    (b V : K → ℝ) (hb : ∀ k, 0 < b k) (hV : ∀ k, 0 ≤ V k)
    (brackets : ∀ᵐ ω ∂μ, ∀ k,
      sqIntegral H (fun z j ↦ f k j z) ω ≤ ENNReal.ofReal (V k)) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (∑ k, scalarBracketPrice (b k) (V k)) ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ k, ∀ t ≤ H, |itoVecCont B T (f k) t ω| < b k := by
  let bad (k : K) : Set Ω := {ω | (∃ t ≤ H, b k ≤ |itoVecCont B T (f k) t ω|) ∧
    sqIntegral H (fun z j ↦ f k j z) ω ≤ ENNReal.ofReal (V k)}
  obtain ⟨good, hm, _, hgood, hmass⟩ := finite_certificate_event μ univ MeasurableSet.univ
    (ε := 0) (by simp) bad (fun k ↦ scalarBracketPrice (b k) (V k))
    (fun k ↦ scalar_bracket_tail hB hH (f k) (hb k) (hV k)) brackets
  refine ⟨good, hm, by simpa only [zero_add] using hmass, ?_⟩
  intro ω hω k t ht
  by_contra hn
  exact (hgood ω hω).2 k ⟨⟨t, ht, le_of_not_gt hn⟩, (hgood ω hω).1 k⟩

end
end MindFormal.MatchedSaving
