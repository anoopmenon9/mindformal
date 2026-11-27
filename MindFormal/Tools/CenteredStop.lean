import MindFormal.Tools.ReflectedLocal
import Mathlib.Probability.Process.Stopping
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Stopping a continuous path preserves continuity, including an infinite cut. -/
theorem continuous_stopped_path {Ω V : Type*} [TopologicalSpace V]
    (X : ℝ≥0 → Ω → V) (τ : Ω → WithTop ℝ≥0) (ω : Ω)
    (hc : Continuous fun t ↦ X t ω) :
    Continuous fun t ↦ stoppedProcess X τ t ω := by
  rcases eq_or_ne (τ ω) ⊤ with ht | ht
  · have he : (fun t ↦ stoppedProcess X τ t ω) = fun t ↦ X t ω := by
      funext t
      exact stoppedProcess_eq_of_le (by rw [ht]; exact le_top)
    exact he ▸ hc
  · obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp ht
    have he : (fun t ↦ stoppedProcess X τ t ω) = fun t ↦ X (min t a) ω := by
      funext t
      simp only [stoppedProcess, ← ha, ← WithTop.coe_min, WithTop.untopD_coe]
    rw [he]
    exact hc.comp (continuous_id.min continuous_const)

/-- Measuring a range from the state actually attained at the cut gives
a native stopping time. An excursion before the cut cannot consume this range. -/
theorem centered_exit_stopping {Ω I : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype I] {F : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → I → ℝ} (ha : StronglyAdapted F X)
    (hc : ∀ ω, Continuous fun t ↦ X t ω)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ) (R : ℝ≥0) :
    IsStoppingTime F (exitTime (fun t ω ↦ X t ω-stoppedProcess X τ t ω) R) :=
  isStoppingTime_exitTime (fun t ↦ (ha t).sub ((ha.stoppedProcess hc hτ) t))
    (fun ω ↦ (hc ω).sub (continuous_stopped_path X τ ω (hc ω))) R

/-- A tube containing the attained state excludes the centered range exit
through its tested endpoint. This is deterministic and uses no Markov property. -/
theorem centered_exit_after {Ω I : Type*} [Fintype I]
    {X : ℝ≥0 → Ω → I → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω}
    {p q R : ℝ≥0} (hp : τ ω=p) (hR : 0 < R)
    (hc : Continuous fun t ↦ X t ω)
    (hin : ∀ t ∈ Icc p q, ‖X t ω-X p ω‖ < R) :
    (q : WithTop ℝ≥0) < exitTime (fun t ω ↦ X t ω-stoppedProcess X τ t ω) R ω := by
  rw [← not_le]
  rw [exitTime_le_iff (hc.sub (continuous_stopped_path X τ ω hc))]
  push Not
  intro s hs
  rcases le_total s p with hsp | hps
  · rw [stoppedProcess_eq_of_le (by rw [hp]; exact_mod_cast hsp),sub_self,norm_zero]
    exact hR
  · rw [stoppedProcess_eq_of_ge (by rw [hp]; exact_mod_cast hps),hp]
    exact hin s ⟨hps,hs⟩

end
end MindFormal
