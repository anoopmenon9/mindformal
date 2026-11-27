import MindFormal.Tools.ScalarExit.Scale
import MindFormal.Tools.ContinuousLevelHit
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.ScalarExit
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

open scoped ContDiff in
theorem probability_smooth (K d a b : ℝ) : ContDiff ℝ ∞ (probability K d a b) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun z ↦ (probability_derivative K d a b z).differentiableAt, ?_⟩
  have he : deriv (probability K d a b) = fun z ↦ density K d z / scale K d a b :=
    funext fun z ↦ (probability_derivative K d a b z).deriv
  rw [he]
  unfold density
  fun_prop

open scoped ContDiff in
/-- A compactly supported smooth extension agreeing on a neighborhood of every
point in the requested closed interval. It supplies the derivative bounds
required by the finite-horizon Itô theorem. -/
theorem smooth_extension (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (R : ℝ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ z, |z| ≤ R → g =ᶠ[𝓝 z] f) ∧
      ∃ C₀ C₁ C₂, (∀ z, |g z| ≤ C₀) ∧ (∀ z, |deriv g z| ≤ C₁) ∧
        ∀ z, |deriv (deriv g) z| ≤ C₂ := by
  let χ : ContDiffBump (0:ℝ) := ⟨|R|+1, |R|+2, by positivity, by linarith⟩
  let g : ℝ → ℝ := fun z ↦ χ z*f z
  have hg : ContDiff ℝ ∞ g := χ.contDiff.mul hf
  have hs : HasCompactSupport g := χ.hasCompactSupport.mul_right
  have hd : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  have hdd : ContDiff ℝ ∞ (deriv (deriv g)) := (contDiff_infty_iff_deriv.mp hd).2
  obtain ⟨C₀,h₀⟩ := hs.exists_bound_of_continuous hg.continuous
  obtain ⟨C₁,h₁⟩ := hs.deriv.exists_bound_of_continuous hd.continuous
  obtain ⟨C₂,h₂⟩ := hs.deriv.deriv.exists_bound_of_continuous hdd.continuous
  refine ⟨g,hg,hs,?_,C₀,C₁,C₂,h₀,h₁,h₂⟩
  intro z hz
  have hz' : z ∈ Metric.ball (0:ℝ) χ.rIn := by
    change dist z 0 < |R|+1
    rw [Real.dist_eq, sub_zero]
    linarith [le_abs_self R]
  filter_upwards [χ.eventuallyEq_one_of_mem_ball hz'] with y hy
  change χ y*f y = f y
  rw [hy,Pi.one_apply,one_mul]

/-- Stopping at the first absolute-level hit bounds the stopped path. This
is proved from continuity and the first-hit definition, not supplied as an
actual-path certificate. -/
theorem stopped_abs_bound {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun t ↦ X t ω) {L : ℝ}
    (h0 : ∀ ω, |X 0 ω| ≤ L) (t : ℝ≥0) (ω : Ω) :
    |X (cappedLevelHit (fun t ω ↦ |X t ω|) L t ω) ω| ≤ L := by
  by_cases hh : ∃ s ≤ t, L ≤ |X s ω|
  · exact (cappedLevelHit_contact (X := fun t ω ↦ |X t ω|) (ω := ω) (hc ω).abs (h0 ω) hh).le
  · rw [cappedLevelHit_eq_of_no_hit (X := fun t ω ↦ |X t ω|) (ω := ω) (hc ω).abs hh]
    exact le_of_lt (lt_of_not_ge fun h ↦ hh ⟨t,le_rfl,h⟩)

/-- The stopped reading equals the original path until its first boundary. -/
theorem capped_eq_before {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (L : ℝ) (t : ℝ≥0) (ω : Ω)
    (ht : (t:WithTop ℝ≥0) ≤ levelHit X L ω) : cappedLevelHit X L t ω = t := by
  apply WithTop.coe_injective
  rw [coe_cappedLevelHit, min_eq_right ht]

end
end MindFormal.ScalarExit
