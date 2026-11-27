import MindFormal.Chapters.Ch06.A753ReadRepairs.NormPassage
import MindFormal.Chapters.Ch06.A739PassageEvaluation.Passage
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A753ReadRepairs
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld GivenCompleteHistory
open MindFormal.A699Shared MindFormal.A739PassageEvaluation MindFormal.A735HeldSurvival
open scoped NNReal ENNReal Topology

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- 11.11.3, (SE4)–(SE6), the exact Gaussian passage evaluation, on EQUATIONS' mind: any complete
experiment on finitely many original Brownian sources, with every writer, value, trace, pool and
native attention event of its own run, links and values unbounded. `actualComparison` is the
reflected comparison with a deterministic target `c`, start `x0 ≥ 0` (the content's entering
activity), the member's rate `ν` and the content's own actual activity innovation as driver;
`𝔉_t[c]` (`actualPassage`) is its probability of reaching `α` by `t`. `𝒜(w) = ν∫₀^w e^{νs}𝒯(s)ds`
(`targetSupport`). (SE4, SE5) For every deterministic activity-noise norm `χ`, measurable and
bounded away from zero on each finite interval, such that the sought content `i`'s actual loading
row has squared norm `χ(t)²` at every time almost surely (its direction may read the whole state
and mode), with noise clock `𝒱(z) = ∫₀^z e^{2νw}χ(w)²dw` (`normClock`): (SE4) on every horizon `H`
there is a standard Brownian motion `Z` on the original ground, with continuous paths, such that
for every interval-integrable target, almost surely at every time `z ≤ H`,
`x^𝒯(z) = e^{-νz}(𝒢(z) - min{0, inf_{0≤w≤z} 𝒢(w)})` with `𝒢(w) = x0 + 𝒜(w) + Z(𝒱(w))`: a reflected
moving-target formula, not a constant-target approximation (`Z` reads the content's own
integrating-factor innovation on the clock `𝒱` up to `𝒱(H)`, and after it an original source's
increments); (SE5) for every deadline `t > 0`, nonnegative interval-integrable target and
`α > x0`, the dyadic Gaussian integrals
`∫_{ℝ^{2^m}} ∏_ℓ φ_{𝒱(z_ℓ)-𝒱(z_{ℓ-1})}(h_ℓ) 1{𝒢_ℓ - ℒ_ℓ < α e^{νz_ℓ}} dh` over `ℓ = 1..2^m`,
`z_ℓ = ℓt/2^m`, `𝒢_ℓ = x0 + 𝒜(z_ℓ) + h₁ + ⋯ + h_ℓ`, `ℒ_ℓ = min(0, 𝒢₀, …, 𝒢_ℓ)`
(`clockGridSurvival`) converge to `1 - 𝔉_t[𝒯]`. (SE6) For every constant positive norm `χ` of the
content's loading row, every constant target `T` and Laplace parameter `ϑ > 0`, the coefficients
`h₀ = 1`, `h₁ = 0`, `h_{ℓ+2} = ((ϑ+νℓ)h_ℓ - νT(ℓ+1)h_{ℓ+1})/((χ²/2)(ℓ+2)(ℓ+1))` define the entire
function `𝒰_ϑ(z) = ∑ h_ℓ z^ℓ` (convergent at every `z`), which solves
`(χ²/2)𝒰'' + ν(T-z)𝒰' = ϑ𝒰` with `𝒰'(0) = 0` at the reflecting floor and is positive and strictly
increasing on `[0, ∞)`; and for every `α > x0`,
`∫₀^∞ e^{-ϑt}[1 - 𝔉_t[T]] dt = (1 - 𝒰_ϑ(x0)/𝒰_ϑ(α))/ϑ`. Supplied steps: none. -/
@[clause "11.11" 3]
theorem result_11_11_3_L753 (a : A) (i : Fin (N a)) {x0 : ℝ} (hx0 : 0 ≤ x0) :
    let ν := (E.observed.member a).activity.ν
    (∀ χ : ℝ → ℝ, Measurable χ → (∀ T : ℝ, ∃ c > 0, ∀ s ∈ Icc 0 T, c ≤ χ s) →
        DeterministicNorm E a i χ →
      (∀ H : ℝ≥0, ∃ Z : ℝ≥0 → Ω → ℝ, IsBrownianReal Z μ ∧ (∀ ω, Continuous fun s ↦ Z s ω) ∧
        ∀ (c : ℝ → ℝ) (hc : IntervalIntegrable c volume 0 H), ∀ᵐ ω ∂μ,
          ∀ z : HorizonTime (H : ℝ),
            actualComparison E a i H c hc x0 ω z = Real.exp (-ν * z) *
              ((x0 + targetSupport ν c z + Z (normClock ν χ z).toNNReal ω) -
                min 0 (sInf ((fun w ↦ x0 + targetSupport ν c w +
                  Z (normClock ν χ w).toNNReal ω) '' Icc 0 (z : ℝ))))) ∧
      (∀ t : ℝ≥0, 0 < t → ∀ (c : ℝ → ℝ) (hc : IntervalIntegrable c volume 0 t),
        (∀ s ∈ Icc (0 : ℝ) t, 0 ≤ c s) → ∀ α, x0 < α →
          Tendsto (fun m ↦ clockGridSurvival ν x0 α (normClock ν χ) c t m) atTop
            (𝓝 (1 - actualPassage E a i t c hc x0 α)))) ∧
    (∀ χ : ℝ, 0 < χ → ConstantNorm E a i χ →
      ∀ T ϑ : ℝ, 0 < ϑ →
        (passageCoeff ν T (χ ^ 2 / 2) ϑ 0 = 1 ∧ passageCoeff ν T (χ ^ 2 / 2) ϑ 1 = 0 ∧
          ∀ ℓ : ℕ, passageCoeff ν T (χ ^ 2 / 2) ϑ (ℓ + 2) =
            ((ϑ + ν * ℓ) * passageCoeff ν T (χ ^ 2 / 2) ϑ ℓ -
              ν * T * (ℓ + 1) * passageCoeff ν T (χ ^ 2 / 2) ϑ (ℓ + 1)) /
                (χ ^ 2 / 2 * ((ℓ + 2) * (ℓ + 1)))) ∧
        (∀ z, HasSum (fun ℓ ↦ passageCoeff ν T (χ ^ 2 / 2) ϑ ℓ * z ^ ℓ) (passageU ν T χ ϑ z)) ∧
        (∀ z, χ ^ 2 / 2 * deriv (deriv (passageU ν T χ ϑ)) z +
          ν * (T - z) * deriv (passageU ν T χ ϑ) z = ϑ * passageU ν T χ ϑ z) ∧
        deriv (passageU ν T χ ϑ) 0 = 0 ∧
        (∀ z, 0 ≤ z → 0 < passageU ν T χ ϑ z) ∧ StrictMonoOn (passageU ν T χ ϑ) (Ici 0) ∧
        ∀ α, x0 < α →
          ∫ t in Ioi (0 : ℝ), Real.exp (-ϑ * t) *
            (1 - actualPassage E a i t.toNNReal (fun _ ↦ T) intervalIntegrable_const x0 α) =
              (1 - passageU ν T χ ϑ x0 / passageU ν T χ ϑ α) / ϑ) := by
  intro ν
  refine ⟨fun χ hχ hlow hn ↦ ⟨fun H ↦ ?_, fun t ht c hc hcn α hxα ↦
      actual_SE5 E a i hχ hn hlow ht c hc hcn hx0 hxα⟩,
    fun χ hχ hcn T ϑ hϑ ↦ (result_11_11_3_L739 E a i hχ hcn hx0).2.2 T ϑ hϑ⟩
  obtain ⟨j0⟩ := source_nonempty E a i hn hlow
  have hν := (nativeRate E a).coe_nonneg
  exact ⟨clockBM0 E a i hν hχ hn hlow H j0, clockBM0_isBrownian E a i hν hχ hn hlow H j0,
    clockBM0_continuous E a i hν hχ hn hlow H j0,
    fun c hc ↦ actual_SE4 E a i hχ hn hlow H j0 c hc hx0⟩

end
end MindFormal.A753ReadRepairs
