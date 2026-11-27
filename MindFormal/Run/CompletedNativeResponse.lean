import MindFormal.Run.CompletedPresentation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace MindFormal.CompletedPresentation
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology MinorizedInvariant KernelPoisson
open VaryingProbability
open scoped ENNReal

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J] {G : EquationGround Ω J}
  {X R C : Type*} [MeasurableSpace X] [Fintype R] [MeasurableSpace R]
  [MeasurableSingletonClass R] [DecidableEq C]

local notation "Model" =>
  CompletedPresentation (A := A) (N := N) (n := n) (T := T) (Λ := Λ) (G := G) X

/-- OM1.3 for two actual completed native models, expressed in common
full-state coordinates. Equations, worlds, returns and sampling may all
differ. Neither a row-identification nor a restart premise is supplied. -/
theorem price_difference (M M' : Model)
    (mark : M.Record → R) (hm : Measurable mark)
    (mark' : M'.Record → R) (hm' : Measurable mark')
    (ok : R → Bool) (read : R → C) (c : C)
    (ν : Measure X) [IsProbabilityMeasure ν] (ε : ℝ≥0∞)
    (hε : ε ≤ 1) (positiveε : ε ≠ 0) (m : ℕ) (hmixing : 0 < m)
    (minor : ∀ x, ε • ν ≤ power M.kernel m x)
    (π π' : Measure X) [IsProbabilityMeasure π] [IsProbabilityMeasure π']
    (invariant : M.kernel ∘ₘ π = π) (invariant' : M'.kernel ∘ₘ π' = π')
    (positive : 0 < ∫ x, M.row mark ok x ∂π)
    (positive' : 0 < ∫ x, M'.row mark' ok x ∂π') :
    let μ := (M.markedLaw π mark hm).price ok read c
    let g := M.row mark (fun r ↦ ok r && decide (read r = c))
    let g' := M'.row mark' (fun r ↦ ok r && decide (read r = c))
    let H := solution M.kernel (fun x ↦ g x - μ * M.row mark ok x)
    (M'.markedLaw π' mark' hm').price ok read c - μ =
      (∫ x, (g' x - g x) - μ * (M'.row mark' ok x - M.row mark ok x) +
        ((∫ y, H y ∂M'.kernel x) - ∫ y, H y ∂M.kernel x) ∂π') /
          (∫ x, M'.row mark' ok x ∂π') := by
  simpa only [price_eq_ratio] using
    freeRatio_difference M.kernel M'.kernel ν ε hε positiveε m hmixing minor
      π π' invariant invariant' (M.row_measurable mark hm _) (M'.row_measurable mark' hm' _)
      (M.row_measurable mark hm _) (M'.row_measurable mark' hm' _)
      (M.row_bound mark _) (M'.row_bound mark' _) (M.row_bound mark _) (M'.row_bound mark' _)
      positive positive'

variable (M : ℝ → CompletedPresentation (A := A) (N := N) (n := n)
  (T := T) (Λ := Λ) (G := G) X) (mark : ∀ t, Record (M t) → R)
  (hm : ∀ t, Measurable (mark t)) (ok : R → Bool) (read : R → C) (c : C)

/-- OM1.4 for a family of native completed models. All changing rows and
state kernels are constructed from each model's original own-noise law.
The entry supplies local invariant selection, positive free mass, baseline
minorization, bounded-read convergence and uniform norm derivatives.
The derivative of the normalized native free-mark law is the conclusion. -/
theorem price_derivative (π : ℝ → Measure X) [∀ t, IsProbabilityMeasure (π t)]
    (a : ℝ) (invariantAt : (M a).kernel ∘ₘ π a = π a)
    (invariantNear : ∀ᶠ t in 𝓝[≠] a, (M t).kernel ∘ₘ π t = π t)
    (ν : Measure X) [IsProbabilityMeasure ν] (ε : ℝ≥0∞)
    (hε : ε ≤ 1) (positiveε : ε ≠ 0) (m : ℕ) (hmixing : 0 < m)
    (minor : ∀ x, ε • ν ≤ power (M a).kernel m x)
    (positiveAt : (0 : ℝ) < ∫ x, row (M a) (mark a) ok x ∂π a)
    (positiveNear : ∀ᶠ t in 𝓝[≠] a, (0 : ℝ) < ∫ x, row (M t) (mark t) ok x ∂π t)
    (converges : ReadsTendsto π (π a) (𝓝[≠] a))
    (dg dw dKH : X → ℝ) (hdg : Measurable dg) (hdw : Measurable dw)
    (hdKH : Measurable dKH) (DG Dw DK : ℝ)
    (bdg : ∀ x, ‖dg x‖ ≤ DG) (bdw : ∀ x, ‖dw x‖ ≤ Dw) (bdKH : ∀ x, ‖dKH x‖ ≤ DK)
    (derg : TendstoUniformly (fun t x ↦
      ((M t).row (mark t) (fun r ↦ ok r && decide (read r = c)) x -
        (M a).row (mark a) (fun r ↦ ok r && decide (read r = c)) x) / (t - a)) dg (𝓝[≠] a))
    (derw : TendstoUniformly (fun t x ↦
      ((M t).row (mark t) ok x - (M a).row (mark a) ok x) / (t - a)) dw (𝓝[≠] a))
    (derK : let μ := ((M a).markedLaw (π a) (mark a) (hm a)).price ok read c
      let H := solution (M a).kernel (fun x ↦
        (M a).row (mark a) (fun r ↦ ok r && decide (read r = c)) x - μ * (M a).row (mark a) ok x)
      TendstoUniformly
        (fun t x ↦ ((∫ y, H y ∂(M t).kernel x) - ∫ y, H y ∂(M a).kernel x) / (t - a))
        dKH (𝓝[≠] a)) :
    HasDerivAt (fun t ↦ ((M t).markedLaw (π t) (mark t) (hm t)).price ok read c)
      ((∫ x, dg x - ((M a).markedLaw (π a) (mark a) (hm a)).price ok read c * dw x +
        dKH x ∂π a) / (∫ x, (M a).row (mark a) ok x ∂π a)) a := by
  simp only [price_eq_ratio] at derK ⊢
  exact freeRatio_derivative (fun t ↦ (M t).kernel) π a invariantAt invariantNear
    ν ε hε positiveε m hmixing minor
    (fun t ↦ (M t).row (mark t) (fun r ↦ ok r && decide (read r = c)))
    (fun t ↦ (M t).row (mark t) ok)
    (fun t ↦ (M t).row_measurable (mark t) (hm t) _)
    (fun t ↦ (M t).row_measurable (mark t) (hm t) _)
    (fun _ ↦ 1) (fun _ ↦ 1)
    (fun t ↦ (M t).row_bound (mark t) _) (fun t ↦ (M t).row_bound (mark t) _)
    positiveAt positiveNear converges dg dw dKH hdg hdw hdKH DG Dw DK bdg bdw bdKH derg derw derK

end
end MindFormal.CompletedPresentation
