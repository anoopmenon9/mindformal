import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Sequences

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal

/-- Closed tests give an eventual strict upper bound under convergence
in probability. No absence of atoms at the threshold is needed for this
one-sided statement. -/
theorem closed_probability_eventually_lt
    {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → E) (Y : Ω → E)
    (hm : ∀ k, Measurable (X k)) (hY : Measurable Y)
    (hc : TendstoInMeasure μ X atTop Y) (A : Set E) (hA : IsClosed A)
    {r : ℝ} (hr : μ.real (Y ⁻¹' A) < r) :
    ∀ᶠ k in atTop, μ.real ((X k) ⁻¹' A)<r := by
  have hd := hc.tendstoInDistribution (fun k ↦ (hm k).aemeasurable)
  have hl := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hd.tendsto hA
  have hr0 : 0 < r := (measureReal_nonneg).trans_lt hr
  have hr' : (μ.map Y) A<ENNReal.ofReal r := by
    apply (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hr0.le,← measureReal_def,
      map_measureReal_apply hY hA.measurableSet] using hr
  have he := eventually_lt_of_limsup_lt (hl.trans_lt hr')
  filter_upwards [he] with k hk
  have hk' := (ENNReal.toReal_lt_toReal
    (measure_ne_top (μ.map (X k)) A) ENNReal.ofReal_ne_top).mpr hk
  simpa only [ProbabilityMeasure.coe_mk,ENNReal.toReal_ofReal hr0.le,
    ← measureReal_def,map_measureReal_apply (hm k) hA.measurableSet] using hk'

/-- A continuous scalar read of a family whose native distributions
vary locally in total variation has an upper semicontinuous closed-test
probability. Moving read windows are allowed; threshold atoms are retained. -/
theorem closed_read_upperSemicontinuous
    {Ω E G : Type*} [MeasurableSpace Ω] [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [MetricSpace G]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : G → Ω → E) (hX : ∀ g, Measurable (X g))
    (f : G → E → ℝ) (hf : ∀ x, Continuous (fun g ↦ f g x))
    (hfm : ∀ g, Measurable (f g))
    (htv : ∀ g ε, 0 < ε → ∀ᶠ g' in 𝓝 g, ∀ A : Set E, MeasurableSet A →
      μ.real ((X g') ⁻¹' A) ≤ μ.real ((X g) ⁻¹' A)+ε) (α : ℝ) :
    UpperSemicontinuous (fun g ↦ μ.real {ω | α ≤ f g (X g ω)}) := by
  apply upperSemicontinuous_iff_isClosed_preimage.mpr
  intro a
  apply isSeqClosed_iff_isClosed.mp
  intro gs g hgs hlim
  change a ≤ μ.real {ω | α ≤ f g (X g ω)}
  by_contra hn
  have hn' : μ.real {ω | α ≤ f g (X g ω)}<a := lt_of_not_ge hn
  let p := μ.real {ω | α ≤ f g (X g ω)}
  let ε := (a-p)/3
  have hε : 0 < ε := by dsimp only [ε,p]; linarith
  let Y := fun k ω ↦ f (gs k) (X g ω)
  let Y₀ := fun ω ↦ f g (X g ω)
  have hm k : Measurable (Y k) := (hfm (gs k)).comp (hX g)
  have hm₀ : Measurable Y₀ := (hfm g).comp (hX g)
  have hc : TendstoInMeasure μ Y atTop Y₀ :=
    tendstoInMeasure_of_tendsto_ae (fun k ↦ (hm k).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ((hf (X g ω)).tendsto g).comp hlim)
  have hu := closed_probability_eventually_lt μ Y Y₀ hm hm₀ hc (Ici α) isClosed_Ici
    (show μ.real (Y₀ ⁻¹' Ici α)<p+ε from lt_add_of_pos_right p hε)
  have ht := hlim.eventually (htv g ε hε)
  obtain ⟨k,hkt,hku⟩ := (ht.and hu).exists
  let A : Set E := {x | α ≤ f (gs k) x}
  have hA : MeasurableSet A := measurableSet_le measurable_const (hfm (gs k))
  have hb := hkt A hA
  have hlow : a ≤ μ.real {ω | α ≤ f (gs k) (X (gs k) ω)} := hgs k
  change μ.real {ω | α ≤ f (gs k) (X (gs k) ω)} ≤
    μ.real {ω | α ≤ f (gs k) (X g ω)}+ε at hb
  change μ.real {ω | α ≤ f (gs k) (X g ω)}<p+ε at hku
  dsimp only [ε] at hb hku
  linarith

end
end MindFormal.A695LearningValue
