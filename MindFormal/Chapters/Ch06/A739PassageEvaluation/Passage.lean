import MindFormal.Run.A739PassageEvaluation.Native
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A739PassageEvaluation
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld GivenCompleteHistory
open MindFormal.A699Shared MindFormal.A735HeldSurvival
open MindFormal.A695LearningValue (upperNormal)
open scoped NNReal ENNReal Topology

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- 11.10.9, (SW13)–(SW14), the constant-target passage bracket, on EQUATIONS' mind: any
complete experiment on finitely many original Brownian sources, every writer, value, trace,
pool and native attention event of its own run, links and values unbounded. Hypotheses: the
sought content `i` of member `a` has its activity reflected at zero only (`hlo`, `hup`); its
actual activity loading row has the constant positive norm `χ` at every time (constant positive
activity-noise loading; the row's direction may read the whole state); its entering activity
is `x0` almost surely, `0 ≤ x0 < need`; the horizon `H` is positive. With `ν` the activity rate,
`υ_H = (e^{2νH}-1)/(2ν)`, `ℓ₀ = (need-x0)/χ`, `𝓗(ℓ₀,ℓ,υ) = N̄((ℓ₀+ℓυ)/√υ) + e^{-2ℓ₀ℓ}N̄((ℓ₀-ℓυ)/√υ)`
(`lineCross`, `N̄` the upper standard normal tail), and for a held target `T`:
`L_H = 𝓗(ℓ₀, ν(need-T)/χ, υ_H)` (tangent), `𝓗_sec = 𝓗(ℓ₀, (need-T)(e^{νH}-1)/(χυ_H), υ_H)` (chord),
`ε_floor = min{1, 2N̄(x0/(χ√υ_H))}`, `U_H = min{1, 𝓗_sec + ε_floor}`. Conclusions: (SW13) every
Brownian motion on the ground crosses the line `ℓ₀' + ℓz` by time `υ > 0` with probability
`𝓗(ℓ₀',ℓ,υ)`, for every `ℓ₀' ≥ 0` and real `ℓ`; (SW14) for every held target `0 ≤ T < need`, the
probability `P_H = 𝔉_H[T]` that the reflected comparison with target `T`, start `x0` and the
content's own activity innovation reaches `need` by `H` satisfies `L_H ≤ P_H ≤ U_H`, the midpoint
error `|P_H - (L_H+U_H)/2| ≤ (U_H-L_H)/2`, and the single chord expression's error lies between
`-(𝓗_sec - L_H)` and `ε_floor`; and the actual mind: for every event `G` of failure at most `ε`
on which, at every time `s ≤ H` before the first actual arrival, the actual complete target
lies between constants `T⁻` and `T⁺` in `[0, need)`, the actual probability of reaching `need`
by `H` lies between `L_H(T⁻) - ε` and `U_H(T⁺) + ε`, with no conditioning on `G`. When the
actual target is the constant `T` on such an event the formula is the actual coordinate's.
Supplied steps: none. -/
@[clause "11.10" 9]
theorem result_11_10_9_L739 (a : A) (i : Fin (N a))
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none)
    {χ : ℝ} (hχ : 0 < χ) (hn : ConstantNorm E a i χ)
    {x0 need : ℝ} (hx0 : 0 ≤ x0) (hxn : x0 < need)
    (hstart : ∀ᵐ ω ∂μ, activity E.observed a 0 ω i = x0)
    {H : ℝ≥0} (hH : 0 < H) :
    let ν := (E.observed.member a).activity.ν
    let υH := (Real.exp (2 * ν * H) - 1) / (2 * ν)
    let ℓ0 := (need - x0) / χ
    let εfloor := min 1 (2 * upperNormal (x0 / (χ * Real.sqrt υH)))
    let L : ℝ → ℝ := fun T ↦ lineCross ℓ0 (ν * (need - T) / χ) υH
    let Hsec : ℝ → ℝ := fun T ↦ lineCross ℓ0 ((need - T) * (Real.exp (ν * H) - 1) / (χ * υH)) υH
    let U : ℝ → ℝ := fun T ↦ min 1 (Hsec T + εfloor)
    let P : ℝ → ℝ := fun T ↦ actualPassage E a i H (fun _ ↦ T) intervalIntegrable_const x0 need
    (∀ X : ℝ≥0 → Ω → ℝ, IsBrownianReal X μ → ∀ ℓ0' ℓ : ℝ, 0 ≤ ℓ0' → ∀ υ : ℝ≥0, υ ≠ 0 →
      μ.real {ω | ∃ z ≤ υ, ℓ0' + ℓ * z ≤ X z ω} = lineCross ℓ0' ℓ υ) ∧
    (∀ T, 0 ≤ T → T < need →
      L T ≤ P T ∧ P T ≤ U T ∧ |P T - (L T + U T) / 2| ≤ (U T - L T) / 2 ∧
        -(Hsec T - L T) ≤ P T - Hsec T ∧ P T - Hsec T ≤ εfloor) ∧
    (∀ (G : Set Ω) (ε Tlo Thi : ℝ), μ.real Gᶜ ≤ ε → 0 ≤ Tlo → Tlo < need → 0 ≤ Thi →
      Thi < need →
      (∀ ω ∈ G, ∀ s : ℝ≥0, s ≤ H → (∀ r : ℝ≥0, r < s → activity E.observed a r ω i < need) →
        Tlo ≤ target E.observed a s ω i ∧ target E.observed a s ω i ≤ Thi) →
      L Tlo - ε ≤ μ.real {ω | ∃ t : ℝ≥0, t ≤ H ∧ need ≤ activity E.observed a t ω i} ∧
        μ.real {ω | ∃ t : ℝ≥0, t ≤ H ∧ need ≤ activity E.observed a t ω i} ≤ U Thi + ε) := by
  intro ν υH ℓ0 εfloor L Hsec U P
  have hν : 0 < nativeRate E a := (E.observed.member a).activity.ν_pos
  have hW := norm_ground E a i hχ hn
  have hbr (T : ℝ) (hT : 0 ≤ T) (hTn : T < need) : L T ≤ P T ∧ P T ≤ U T := by
    have h := held_bracket hW hν hχ hH hT hTn hx0 hxn
    have he : P T = sourcePassage hW H (nativeRate E a) (fun _ ↦ T) intervalIntegrable_const
        x0 χ need := actualPassage_eq E a i hχ hn H _ _ x0 need
    rw [he]
    exact h
  refine ⟨fun X hX ℓ0' ℓ h0 υ hυ ↦ line_cross hX h0 ℓ hυ, fun T hT hTn ↦ ?_,
    fun G ε Tlo Thi hG h1 h2 h3 h4 hencl ↦ ?_⟩
  · obtain ⟨hl, hu⟩ := hbr T hT hTn
    have hU : U T ≤ Hsec T + εfloor := min_le_right _ _
    exact ⟨hl, hu, abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · obtain ⟨hlow, hupp⟩ := actual_bracket E a i hlo hup hstart H need (fun _ ↦ Tlo)
      (fun _ ↦ Thi) intervalIntegrable_const intervalIntegrable_const G hG hencl
    exact ⟨by linarith [(hbr Tlo h1 h2).1], by linarith [(hbr Thi h3 h4).2]⟩

/-- 11.11.3, (SE4)–(SE6), the exact constant-norm evaluation, on EQUATIONS' mind: any complete
experiment on finitely many original Brownian sources, with every writer, value, trace, pool and
native attention event of its own run. Hypotheses: the sought content `i` of member `a` has its
actual activity loading row of constant positive norm `χ` at every time (its direction may read
the whole state and mode); the comparison starts at `x0 ≥ 0` (the content's entering activity).
`actualComparison` is the reflected comparison with a deterministic target `c`, start `x0`, the
member's rate `ν` and the content's own activity innovation as driver; `𝔉_t[c]`
(`actualPassage`) is its probability of reaching `α` by `t`. Conclusions: (SE4) there is a
standard Brownian motion `Z` on the original ground such that for every horizon and every
interval-integrable target, almost surely at every time `z`,
`x^𝒯(z) = e^{-νz}(𝒢(z) - min{0, inf_{0≤w≤z} 𝒢(w)})` with `𝒢(w) = x0 + 𝒜(w) + Z(𝒱(w))`,
`𝒜(w) = ν∫₀^w e^{νs}𝒯(s)ds` (`targetSupport`) and `𝒱(w) = χ²(e^{2νw}-1)/(2ν)` (`noiseClock`):
a reflected moving-target formula, not a constant-target approximation; (SE5) for every deadline
`t > 0`, nonnegative interval-integrable target and `α > x0`, the dyadic Gaussian integrals
`∫_{ℝ^{2^m}} ∏_ℓ φ_{𝒱(z_ℓ)-𝒱(z_{ℓ-1})}(h_ℓ) 1{𝒢_ℓ - ℒ_ℓ < α e^{νz_ℓ}} dh` over `ℓ = 1..2^m`,
`z_ℓ = ℓt/2^m`, `𝒢_ℓ = x0 + 𝒜(z_ℓ) + h₁ + ⋯ + h_ℓ`, `ℒ_ℓ = min(0, 𝒢₀, …, 𝒢_ℓ)` (`gridSurvival`)
converge to `1 - 𝔉_t[𝒯]`; (SE6) for every constant target `T` and Laplace parameter `ϑ > 0`, the
coefficients `h₀ = 1`, `h₁ = 0`,
`h_{ℓ+2} = ((ϑ+νℓ)h_ℓ - νT(ℓ+1)h_{ℓ+1})/((χ²/2)(ℓ+2)(ℓ+1))` define the entire function
`𝒰_ϑ(z) = ∑ h_ℓ z^ℓ` (convergent at every `z`), which solves
`(χ²/2)𝒰'' + ν(T-z)𝒰' = ϑ𝒰` with `𝒰'(0) = 0` at the reflecting floor and is positive and
strictly increasing on `[0, ∞)`; and for every `α > x0`,
`∫₀^∞ e^{-ϑt}[1 - 𝔉_t[T]] dt = (1 - 𝒰_ϑ(x0)/𝒰_ϑ(α))/ϑ`. Supplied steps: none. -/
@[clause "11.11" 3]
theorem result_11_11_3_L739 (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ)
    (hn : ConstantNorm E a i χ) {x0 : ℝ} (hx0 : 0 ≤ x0) :
    let ν := (E.observed.member a).activity.ν
    (∃ Z : ℝ≥0 → Ω → ℝ, IsBrownianReal Z μ ∧ (∀ ω, Continuous fun s ↦ Z s ω) ∧
      ∀ (H : ℝ≥0) (c : ℝ → ℝ) (hc : IntervalIntegrable c volume 0 H), ∀ᵐ ω ∂μ,
        ∀ z : HorizonTime (H : ℝ),
          actualComparison E a i H c hc x0 ω z = Real.exp (-ν * z) *
            ((x0 + targetSupport ν c z + Z (noiseClock ν χ z).toNNReal ω) -
              min 0 (sInf ((fun w ↦ x0 + targetSupport ν c w +
                Z (noiseClock ν χ w).toNNReal ω) '' Icc 0 (z : ℝ))))) ∧
    (∀ t : ℝ≥0, 0 < t → ∀ (c : ℝ → ℝ) (hc : IntervalIntegrable c volume 0 t),
      (∀ s ∈ Icc (0 : ℝ) t, 0 ≤ c s) → ∀ α, x0 < α →
        Tendsto (fun m ↦ gridSurvival ν χ x0 α c t m) atTop
          (𝓝 (1 - actualPassage E a i t c hc x0 α))) ∧
    (∀ T ϑ : ℝ, 0 < ϑ →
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
  have hν : 0 < nativeRate E a := (E.observed.member a).activity.ν_pos
  have hν' : (0 : ℝ) < ν := (E.observed.member a).activity.ν_pos
  have hW := norm_ground E a i hχ hn
  refine ⟨⟨sourceClock hW hν' hχ, sourceClock_isBrownian hW hν' hχ,
    sourceClock_continuous hW hν' hχ, fun H c hc ↦ ?_⟩, fun t ht c hc hcn α hxα ↦ ?_,
    fun T ϑ hϑ ↦ ?_⟩
  · filter_upwards [actualComparison_eq E a i hχ hn H c hc x0] with ω hω z
    rw [hω]
    exact sourceComparison_SE4 hW hν hχ H c hc hx0 ω z
  · rw [actualPassage_eq E a i hχ hn]
    exact source_grid_limit hW hν hχ ht c hc hcn hx0 hxα
  · have hent := passageCoeff_entire (T := T) (χ := ϑ) hν'.le
      (show (0 : ℝ) < χ ^ 2 / 2 by positivity)
    obtain ⟨hpos, hmono⟩ := passageU_pos_strictMonoOn (nativeRate E a) T hχ.ne' hϑ
    refine ⟨⟨passageCoeff_zero, passageCoeff_one, fun ℓ ↦ passageCoeff_succ_succ ℓ⟩,
      fun z ↦ (hent.summable z).hasSum, fun z ↦ passageU_equation hν'.le hχ.ne' z,
      passageU_deriv_zero hν'.le hχ.ne', hpos, hmono, fun α hxα ↦ ?_⟩
    simp only [actualPassage_eq E a i hχ hn]
    exact source_transform hW (nativeRate E a) T hx0 hxα hχ hϑ

end
end MindFormal.A739PassageEvaluation
