import MindFormal.Tools.A695LogicPaper.ClockIntegral
import MindFormal.Tools.GroupsWorld.RowLinearity
import MindFormal.Tools.ReflectedProcess

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PhysicalClock
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open ItoFiltration GroupsWorld

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- Every original source column is retained. Finite-source square
summability follows from the transported predictable L2 loadings. -/
def pullRow (γ : ℝ≥0) (hγ : 0 < γ) (T : ℝ≥0) (f : OriginalRow ℱ μ (γ * T) J) :
    OriginalRow (filtration ℱ γ) μ T J :=
  ⟨fun j ↦ pullLp ℱ μ γ hγ T (f j),
    @Memℓp.all J (fun _ ↦ Lp ℝ 2 (predMeasure (filtration ℱ γ) μ T)) 2
      (fun _ ↦ inferInstance) inferInstance _⟩

/-- Stopping at the transported physical time commutes with the entire
original-source vector integral. -/
theorem rowSlice_clock (hB : BrownianFiltration μ ℱ B) (γ : ℝ≥0) (hγ : 0 < γ)
    (T t : ℝ≥0) (f : OriginalRow ℱ μ (γ * T) J) :
    rowSlice (brownian hB γ hγ) T t (pullRow γ hγ T f)=
      rowSlice hB (γ*T) (γ*t) f := by
  rw [rowSlice_finite,rowSlice_finite]
  apply Finset.sum_congr rfl
  intro j _
  change itoAt (brownian hB γ hγ) j T (min t T) (pullLp ℱ μ γ hγ T (f j))=_
  rw [itoAt_clock hB γ hγ j T (min t T) (f j)]
  congr 1
  by_cases ht : t ≤ T
  · rw [min_eq_left ht,min_eq_left (mul_le_mul_of_nonneg_left ht γ.2)]
  · rw [min_eq_right (le_of_not_ge ht),
      min_eq_right (mul_le_mul_of_nonneg_left (le_of_not_ge ht) γ.2)]

/-- The integral identity is simultaneous over all physical times,
rather than a family of unrelated almost-everywhere time slices. -/
theorem rowCont_clock (hB : BrownianFiltration μ ℱ B) (γ : ℝ≥0) (hγ : 0 < γ)
    (T : ℝ≥0) (f : OriginalRow ℱ μ (γ * T) J) :
    ∀ᵐ ω ∂μ, ∀ t, rowCont (brownian hB γ hγ) T (pullRow γ hγ T f) t ω=
      rowCont hB (γ*T) f (γ*t) ω := by
  have hc : ∀ᵐ ω ∂μ, Continuous fun t ↦ rowCont hB (γ*T) f (γ*t) ω :=
    (rowCont_continuous hB (γ*T) f).mono fun ω h ↦
      h.comp (continuous_const.mul continuous_id)
  refine continuous_versions_indistinguishable
    (rowCont_continuous (brownian hB γ hγ) T (pullRow γ hγ T f)) hc fun t ↦ ?_
  have hn := rowCont_version (brownian hB γ hγ) T t (pullRow γ hγ T f)
  rw [rowSlice_clock hB γ hγ T t f] at hn
  exact hn.trans (rowCont_version hB (γ*T) (γ*t) f).symm

/-- The original representative identity holds on time/sample sections,
as needed by complete stopped native equations. -/
theorem pullRow_sections (γ : ℝ≥0) (hγ : 0 < γ) (T : ℝ≥0)
    (f : OriginalRow ℱ μ (γ * T) J) :
    ∀ᵐ ω ∂μ, ∀ᵐ t ∂(MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 T)), ∀ j,
      pullRow γ hγ T f j (t,ω)=Real.sqrt (γ:ℝ)*f j (γ*t,ω) := by
  have h (j : J) : ∀ᵐ ω ∂μ,
      ∀ᵐ t ∂(MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 T)),
        pullRow γ hγ T f j (t,ω)=Real.sqrt (γ:ℝ)*f j (γ*t,ω) := by
    apply ae_ae_of_ae_predMeasure (ℱ := filtration ℱ γ) _ (pullLp_ae ℱ μ γ hγ T (f j))
    let : MeasurableSpace (ℝ≥0 × Ω) := (filtration ℱ γ).predictable
    exact (Lp.stronglyMeasurable (pullRow γ hγ T f j)).measurableSet_eq_fun
      (((Lp.stronglyMeasurable (f j)).comp_measurable (calendar_predictable ℱ γ hγ)).const_mul _)
  filter_upwards [ae_all_iff.mpr h] with ω hω
  exact ae_all_iff.mpr hω

end
end MindFormal.A695LogicPaper.PhysicalClock
