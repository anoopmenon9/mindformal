import MindFormal.Tools.BrownianFiltration
import MindFormal.Tools.BrownianOccupation.Blocks

set_option linter.style.header false

/-! Deterministic physical clocks carry the entire original Brownian bank
and its information. No additional independent process is drawn. -/
namespace MindFormal.A695LogicPaper.PhysicalClock
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

def filtration (ℱ : Filtration ℝ≥0 mΩ) (γ : ℝ≥0) : Filtration ℝ≥0 mΩ where
  seq t := ℱ (γ*t)
  mono' _ _ h := ℱ.mono (mul_le_mul_of_nonneg_left h γ.2)
  le' t := ℱ.le (γ*t)

def sources (B : J → ℝ≥0 → Ω → ℝ) (γ : ℝ≥0) (j : J) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (Real.sqrt γ)⁻¹*B j (γ*t) ω

/-- The rescaled source vector is Brownian on precisely the rescaled
filtration. Whole-path independence and independence of the whole future
from entering information both survive the deterministic change. -/
theorem brownian (hB : BrownianFiltration μ ℱ B) (γ : ℝ≥0) (hγ : 0 < γ) :
    BrownianFiltration μ (filtration ℱ γ) (sources B γ) where
  brownian j := (hB.brownian j).smul hγ.ne'
  adapted j t := by
    change StronglyMeasurable[ℱ (γ*t)]
      (fun ω ↦ (Real.sqrt (γ : ℝ))⁻¹*B j (γ*t) ω)
    exact (hB.adapted j (γ*t)).const_mul _
  joint_independent := by
    apply hB.joint_independent.comp (fun _ x t ↦ (Real.sqrt γ)⁻¹*x (γ*t))
    intro j
    exact measurable_pi_iff.mpr fun t ↦ measurable_const.mul (measurable_pi_apply (γ*t))
  future_independent s := by
    let F : (J × ℝ≥0 → ℝ) → (J × ℝ≥0 → ℝ) :=
      fun x p ↦ (Real.sqrt γ)⁻¹*x (p.1, γ*p.2)
    have hm : Measurable F := measurable_pi_iff.mpr fun p ↦
      measurable_const.mul (measurable_pi_apply (p.1, γ*p.2))
    have he : (fun ω p ↦ sources B γ p.1 (s+p.2) ω-sources B γ p.1 s ω) =
        F ∘ (fun ω p ↦ B p.1 (γ*s+p.2) ω-B p.1 (γ*s) ω) := by
      funext ω p
      simp [F, sources, mul_add, mul_sub]
    change Indep (ℱ (γ*s)) (MeasurableSpace.comap _ inferInstance) μ
    rw [he, ← MeasurableSpace.comap_comp]
    exact indep_of_indep_of_le_right (hB.future_independent (γ*s))
      (MeasurableSpace.comap_mono hm.comap_le)

omit mΩ in
theorem inverse_sources (γ : ℝ≥0) (hγ : 0 < γ) (j : J) (t : ℝ≥0) (ω : Ω) :
    Real.sqrt γ*sources B γ j (t/γ) ω = B j t ω := by
  have hs : Real.sqrt (γ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
  simp [sources, mul_div_cancel₀ _ hγ.ne', hs]

theorem finite_stopping (γ : ℝ≥0) (hγ : 0 < γ) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    IsStoppingTime (filtration ℱ γ) (fun ω ↦ ((τ ω/γ : ℝ≥0) : WithTop ℝ≥0)) := by
  intro t
  have he : {ω | τ ω/γ ≤ t} = {ω | τ ω ≤ γ*t} := by
    ext ω
    change (τ ω/γ ≤ t) ↔ τ ω ≤ γ*t
    rw [div_le_iff₀ hγ, mul_comm t γ]
  change MeasurableSet[ℱ (γ*t)] {ω | ((τ ω/γ : ℝ≥0) : WithTop ℝ≥0) ≤ t}
  simp only [WithTop.coe_le_coe]
  rw [he]
  simpa only [WithTop.coe_le_coe] using hτ (γ*t)

end
end MindFormal.A695LogicPaper.PhysicalClock
