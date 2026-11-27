import MindFormal.Tools.A695LogicPaper.ClockSimple

set_option linter.style.header false

namespace MindFormal.A695LogicPaper.PhysicalClock
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- Pulling back an exceptional predictable null set introduces no new
exceptional samples or time intervals. -/
theorem calendar_quasi (γ : ℝ≥0) (hγ : 0 < γ) (T : ℝ≥0) :
    @Measure.QuasiMeasurePreserving _ _ ℱ.predictable (filtration ℱ γ).predictable
      (calendar γ) (predMeasure (filtration ℱ γ) μ T) (predMeasure ℱ μ (γ * T)) :=
  ⟨calendar_predictable ℱ γ hγ,
    Measure.absolutelyContinuous_of_le_smul (le_of_eq (predictable_map ℱ μ γ hγ T))⟩

/-- The L2 transport agrees with its elementary-process construction. -/
theorem pullLp_emb (γ : ℝ≥0) (hγ : 0 < γ) (T : ℝ≥0) (V : bdd ℱ (γ * T)) :
    pullLp ℱ μ γ hγ T (emb μ (γ*T) V)=
      emb μ T (Real.sqrt (γ:ℝ) • boundedSimple γ hγ T V) := by
  apply Lp.ext
  have ho := (calendar_quasi (μ := μ) (ℱ := ℱ) γ hγ T).ae (coeFn_emb (γ*T) V)
  filter_upwards [pullLp_ae ℱ μ γ hγ T (emb μ (γ*T) V),
    coeFn_emb T (Real.sqrt (γ:ℝ) • boundedSimple γ hγ T V),ho] with z hp hn ho
  rw [hp,hn,ho]
  change Real.sqrt (γ:ℝ)*V.val (γ*z.1) z.2=
    (Real.sqrt (γ:ℝ) • (simple γ hγ V.val)) z.1 z.2
  simp only [SimpleProcess.coe_smul,Pi.smul_apply,smul_eq_mul,simple_apply]

/-- A deterministic physical clock transports the original Itô integral
for every predictable L2 loading, including loadings depending on all
sources and on the complete entering past. -/
theorem itoAt_clock (hB : BrownianFiltration μ ℱ B) (γ : ℝ≥0) (hγ : 0 < γ)
    (j : J) (T t : ℝ≥0) (f : Lp ℝ 2 (predMeasure ℱ μ (γ * T))) :
    itoAt (brownian hB γ hγ) j T t (pullLp ℱ μ γ hγ T f)=
      itoAt hB j (γ*T) (γ*t) f := by
  refine (emb_denseRange (ℱ := ℱ) (μ := μ) (γ*T)).induction_on f
    (isClosed_eq ((itoAt (brownian hB γ hγ) j T t).continuous.comp
      (pullLp ℱ μ γ hγ T).continuous) (itoAt hB j (γ*T) (γ*t)).continuous) ?_
  intro V
  rw [pullLp_emb,itoAt_emb,itoAt_emb]
  apply Lp.ext
  filter_upwards [coeFn_stoppedLM (brownian hB γ hγ) j T t
    (Real.sqrt (γ:ℝ) • boundedSimple γ hγ T V),
    coeFn_stoppedLM hB j (γ*T) (γ*t) V] with ω hn ho
  rw [hn,ho]
  change simpleIto (sources B γ) j (Real.sqrt (γ:ℝ) • simple γ hγ V.val) t ω=_
  rw [simpleIto_smul]
  change Real.sqrt (γ:ℝ)*simpleIto (sources B γ) j (simple γ hγ V.val) t ω=_
  rw [simple_ito]
  have hs : Real.sqrt (γ:ℝ) ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
  simp [hs]

end
end MindFormal.A695LogicPaper.PhysicalClock
