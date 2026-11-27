import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The pathwise transverse-root algebra used after a uniform state expansion. -/
namespace MindFormal.ResponsivePerturbation
noncomputable section
open Filter Topology

/-- A transverse root expansion follows from the actual score equations and
the first-order score perturbation evaluated at the perturbed root. Equality
of perturbed and reference roots is allowed; no punctured-root assumption. -/
theorem transverse_expansion {ι : Type*} (l : Filter ι)
    (f : ℝ → ℝ) (fn : ι → ℝ → ℝ) (τ χ : ι → ℝ) (tstar slope Z : ℝ)
    (hf : HasDerivAt f slope tstar) (hs : slope ≠ 0)
    (ht : Tendsto τ l (𝓝 tstar)) (hχ : ∀ᶠ n in l, χ n ≠ 0)
    (hroot : ∀ᶠ n in l, fn n (τ n) = f tstar)
    (hp : Tendsto (fun n ↦ (fn n (τ n)-f (τ n))/χ n) l (𝓝 Z)) :
    Tendsto (fun n ↦ (τ n-tstar)/χ n) l (𝓝 (-Z/slope)) := by
  classical
  let Q := Function.update (fun x ↦ (f x-f tstar)/(x-tstar)) tstar slope
  have hQ : Tendsto (fun n ↦ Q (τ n)) l (𝓝 slope) := by
    simpa [Q,Function.comp_def] using hf.continuousAt_div.tendsto.comp ht
  have hQne : ∀ᶠ n in l, Q (τ n) ≠ 0 := hQ.eventually (eventually_ne_nhds hs)
  have hsec (t : ℝ) : Q t*(t-tstar) = f t-f tstar := by
    by_cases he : t = tstar
    · subst t
      simp [Q]
    · simp only [Q,Function.update_of_ne he]
      exact div_mul_cancel₀ _ (sub_ne_zero.mpr he)
  apply Tendsto.congr' _ (hp.neg.div hQ hs)
  filter_upwards [hχ,hroot,hQne] with n hn hr hqn
  change -((fn n (τ n)-f (τ n))/χ n)/Q (τ n) = (τ n-tstar)/χ n
  rw [hr]
  have he := hsec (τ n)
  field_simp [hn,hqn]
  nlinarith

end
end MindFormal.ResponsivePerturbation
