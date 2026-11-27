import MindFormal.Tools.GroupsWorld.HilbertGlobal
import MindFormal.Tools.ReflectedLocal
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Local full-loading regularity and state cutoffs. Global linear
growth is deliberately not a hypothesis on the nonlinear native drift. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω]
  {ℱ : Filtration ℝ≥0 mΩ}

structure HSLocalCoeff (ℱ : Filtration ℝ≥0 mΩ) (I J : Type*) [Fintype I] where
  drift : ℝ≥0 × Ω → (I → ℝ) → I → ℝ
  amp : ℝ≥0 × Ω → (I → ℝ) → HilbertLoading I J
  drift_meas : ∀ x, StronglyMeasurable[ℱ.predictable] fun z ↦ drift z x
  amp_meas : ∀ x, StronglyMeasurable[ℱ.predictable] fun z ↦ amp z x
  lip : ℝ≥0 → ℝ≥0
  drift_lip : ∀ R z, LipschitzOnWith (lip R) (drift z) (Metric.closedBall 0 R)
  amp_lip : ∀ R z, LipschitzOnWith (lip R) (amp z) (Metric.closedBall 0 R)
  K : ℝ≥0
  drift_zero : ∀ z, ‖drift z 0‖ ≤ K
  amp_zero : ∀ z, ‖amp z 0‖ ≤ K

namespace HSLocalCoeff
variable [Fintype I] (c : HSLocalCoeff ℱ I J)

def truncate (R : ℝ≥0) : HSLipschitzCoeff ℱ I J where
  drift z x := c.drift z (clampBox R x)
  amp z x := c.amp z (clampBox R x)
  drift_meas x := c.drift_meas (clampBox R x)
  amp_meas x := c.amp_meas (clampBox R x)
  L := c.lip R
  drift_lip z := LocalCoeff.lipschitzWith_comp_clampBox (c.drift_lip R z)
  amp_lip z := LocalCoeff.lipschitzWith_comp_clampBox (c.amp_lip R z)
  K := c.K
  drift_zero z := by simpa only [clampBox_zero] using c.drift_zero z
  amp_zero z := by simpa only [clampBox_zero] using c.amp_zero z

theorem truncate_eq {R : ℝ≥0} {x : I → ℝ} (hx : ‖x‖ ≤ R) (z : ℝ≥0 × Ω) :
    (c.truncate R).drift z x = c.drift z x ∧ (c.truncate R).amp z x = c.amp z x := by
  have h := clampBox_of_mem (mem_closedBall_zero_iff.mpr hx)
  exact ⟨by simp only [truncate, h], by simp only [truncate, h]⟩

theorem truncate_agree {R S : ℝ≥0} (hRS : R ≤ S) {x : I → ℝ}
    (hx : ‖x‖ ≤ R) (z : ℝ≥0 × Ω) :
    (c.truncate R).drift z x = (c.truncate S).drift z x ∧
      (c.truncate R).amp z x = (c.truncate S).amp z x :=
  ⟨(c.truncate_eq hx z).1.trans (c.truncate_eq (hx.trans hRS) z).1.symm,
    (c.truncate_eq hx z).2.trans (c.truncate_eq (hx.trans hRS) z).2.symm⟩

theorem exists_unique_truncated [Countable J] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
    (reflect : PathReflection I) (T R : ℝ≥0) {x₀ : Ω → I → ℝ}
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ) :
    ∃ Z : ℝ≥0 → Ω → I → ℝ, (c.truncate R).IsSolution (T := T) hB reflect x₀ Z ∧
      ∀ Z', (c.truncate R).IsSolution (T := T) hB reflect x₀ Z' →
        ∀ᵐ ω ∂μ, ∀ t, Z' t ω = Z t ω :=
  (c.truncate R).exists_unique_solution hB reflect hnull hx₀ hx₀2

end HSLocalCoeff
end
end MindFormal.GroupsWorld
