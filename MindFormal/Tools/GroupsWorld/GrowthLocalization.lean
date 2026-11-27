import MindFormal.Tools.GroupsWorld.HilbertCutoffSystem
import MindFormal.Tools.GroupsWorld.HilbertMoment
import MindFormal.Tools.GroupsWorld.ExitControl
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Full Hilbert–Schmidt linear growth removes the state cutoffs. This
component is used only after the native base and input localization. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

namespace HSLocalCoeff
variable (c : HSLocalCoeff ℱ I J) (hB : BrownianFiltration μ ℱ B)
  (reflect : PathReflection I) {T : ℝ≥0} {x₀ : Ω → I → ℝ}

def growthMoment (μ : Measure Ω) (T K₀ : ℝ≥0) (x₀ : Ω → I → ℝ)
    (reflect : PathReflection I) : ℝ≥0∞ :=
  (((3 * reflect.lip ^ 2 : ℝ≥0) : ℝ≥0∞) * ∫⁻ ω, ‖x₀ ω‖ₑ ^ 2 ∂μ +
    ((6 * reflect.lip ^ 2 * K₀ ^ 2 * (T + 4) * T : ℝ≥0) : ℝ≥0∞)) *
      ENNReal.ofReal (Real.exp ((6 * reflect.lip ^ 2 * K₀ ^ 2 * (T + 4) : ℝ≥0) * T))

omit [Countable J] [IsProbabilityMeasure μ] in
theorem growthMoment_lt_top {K₀ : ℝ≥0} (hx₀ : MemLp x₀ 2 μ) :
    growthMoment μ T K₀ x₀ reflect < ∞ :=
  ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top (lintegral_sq_lt_top hx₀), ENNReal.coe_lt_top⟩)
      ENNReal.ofReal_lt_top

theorem cutoff_moment_growth {K₀ : ℝ≥0}
    (hb : ∀ z x, ‖c.drift z x‖ ≤ K₀ * (1 + ‖x‖))
    (ha : ∀ z x, ‖c.amp z x‖ ≤ K₀ * (1 + ‖x‖))
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ)
    {R : ℝ≥0} {Z : ℝ≥0 → Ω → I → ℝ}
    (hZ : (c.truncate R).IsSolution (T := T) hB reflect x₀ Z) :
    ∫⁻ ω, (⨆ t ≤ T, ‖Z t ω‖ₑ) ^ 2 ∂μ ≤ growthMoment μ T K₀ x₀ reflect := by
  apply (c.truncate R).moment_bound_growth hB reflect hx₀ hx₀2 _ _ hZ
  · intro z x
    exact (hb z (clampBox R x)).trans (by gcongr; exact norm_clampBox_le R x)
  · intro z x
    exact (ha z (clampBox R x)).trans (by gcongr; exact norm_clampBox_le R x)

theorem cutoff_coverage_growth {K₀ : ℝ≥0}
    (hb : ∀ z x, ‖c.drift z x‖ ≤ K₀ * (1 + ‖x‖))
    (ha : ∀ z x, ‖c.amp z x‖ ≤ K₀ * (1 + ‖x‖))
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ)
    {Z : ℕ → ℝ≥0 → Ω → I → ℝ}
    (hZ : ∀ n : ℕ, (c.truncate n).IsSolution (T := T) hB reflect x₀ (Z n)) :
    ∀ᵐ ω ∂μ, ∃ n : ℕ, (T : WithTop ℝ≥0) < exitTime (Z n) n ω := by
  have hz : μ (⋂ n : ℕ, {ω | exitTime (Z n) n ω ≤ T}) = 0 := by
    apply measure_iInter_zero_of_sq_bound _
      (growthMoment_lt_top (T := T) (K₀ := K₀) reflect hx₀2)
    intro n
    exact (exitTime_sq_measure_le (hZ n).2.1 (hZ n).1 T n).trans
      (c.cutoff_moment_growth hB reflect hb ha hx₀ hx₀2 (hZ n))
  rw [ae_iff]
  apply measure_mono_null _ hz
  intro ω hω
  simp only [mem_ofPred_eq, not_exists, not_lt] at hω
  exact mem_iInter.mpr hω

end HSLocalCoeff
end
end MindFormal.GroupsWorld
