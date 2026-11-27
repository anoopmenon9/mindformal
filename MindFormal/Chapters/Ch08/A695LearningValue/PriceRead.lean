import MindFormal.Example.A695LearningValue.PriceDelivery
import MindFormal.Tools.A695LearningValue.PricePool
import MindTag

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Price
noncomputable section
open Set MeasureTheory PriceStatistics
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The complete acquired finite constant-loading witnesses and the
conditional independent-probe statistics, including no arrival. -/
structure PriceCertificate (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    (ε : ℝ) : Prop where
  acquired : ∀ information : Bool,
    ∃ P : ReadBudget information, ∃ noise : ℝ, ∃ hn : 0 < noise,
      ∀ priced : Bool, ∃ dose seed,
        0 ≤ dose ∧ MeasurableSet seed ∧ MeasurableSet[G.filtration 8] seed ∧
        0 < G.μ seed ∧ ‖rows priced dose-limitingRow priced‖ < P.d/2 ∧
        (∀ ω ∈ seed, Prepared information priced P hn G hG ω) ∧
        (∀ᵐ ω ∂G.μ, ω ∈ seed → ∀ view : Fin 2,
          1-ε ≤ (observedLaw information priced view P hn G hG ω).mass
            (labelCode (winner information priced view))) ∧
        (∀ᵐ ω ∂G.μ, ω ∈ seed →
          bounds (information=priced) ε (D information priced P hn G hG ω)
            (X information priced P hn G hG ω)) ∧
        bounds (information=priced) ε
          (average G.μ seed (D information priced P hn G hG))
          (average G.μ seed (X information priced P hn G hG))
  protected_control :
    ∃ Q : Protection, ∃ noise : ℝ, ∃ hn : 0 < noise,
      ∃ dose seed, 0 ≤ dose ∧ MeasurableSet seed ∧ MeasurableSet[G.filtration 8] seed ∧
        0 < G.μ seed ∧ ‖rows false dose-limitingRow false‖ < Q.P.d/2 ∧
        (∀ ω ∈ seed, Prepared false false Q.P hn G hG ω) ∧
        (∀ ω ∈ seed, ∀ view t, t ∈ Icc 0 (8+pulseLength) →
          (protectedGlobal view Q.ρ_positive.le Q.ρ_small Q.P hn G hG ω).state t=
            (nativeGlobal false false view Q.P.s_positive hn G hG ω).state t) ∧
        (∀ᵐ ω ∂G.μ, ω ∈ seed → ∀ view : Fin 2,
          1-ε ≤ (observedLaw false false view Q.P hn G hG ω).mass
              (labelCode (winner false false view)) ∧
            1-ε ≤ (protectedLaw view Q hn G hG ω).mass
              (labelCode (winner false false view))) ∧
        bounds True ε (average G.μ seed (D false false Q.P hn G hG))
          (average G.μ seed (X false false Q.P hn G hG)) ∧
        bounds True ε (average G.μ seed (protectedD Q hn G hG))
          (average G.μ seed (protectedX Q hn G hG))
  common_deliveries : ∀ information priced view (P : ReadBudget information)
    (noise : ℝ) (hn : 0 < noise) ω,
    (nativeExperiment information priced view P.s_positive hn G hG).data.toPhysicalNoiseData.Good
      ω → ∀ t, 0 ≤ t → ∀ b,
    (nativeGlobal information priced view P.s_positive hn G hG ω).data.reward
      ((nativeGlobal information priced view P.s_positive hn G hG ω).input t) b=
      if t ≤ 8 then 1/100 else 0
  positive_admission : ∀ information (P : ReadBudget information)
    (noise : ℝ) (_ : 0 < noise), InstanceAdmission (slowMind information P.s P.s_positive noise)

/-- 13.18.17, P10. Complete support/pool changes use the clipped branch
identity; independent probes use conditional marginal laws at the same
random training state, including no arrival, and only then average.
Both diagnostic families start at zero, acquire a strictly positive price
bank on a paid past-measurable seed, retain both II writers, every III
coordinate and D4, positive original innovations, bounded value gain,
full pools and distinct quiet IV/V clocks. Grouping replaces existing fine
labels by the acquired common hub; informative positive price amplitudes
reverse both strict score orderings. The protected positive-price native
world has the identical actual training and pulse, preserves both fine
labels within its complete finite error budget, and asserts no equality
of noisy probabilities. Exact equality and zero excess have separate
law-level tests. This is an existential constant-loading construction;
no infinite-time native limit or probability-one preparation is claimed. -/
@[clause "13.18" 17]
theorem result_13_18_17_L698 {L : Type*} [Fintype L]
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1 / 2) :
    PriceCertificate G hG ε ∧
    (∀ P J dP dJ g : ℝ, 0 < P → 0 < P+dP →
      max ((J+dJ)/(P+dP)-g) 0-max (J/P-g) 0=
        if 0 < J/P-g then
          if 0 < (J+dJ)/(P+dP)-g then (P*dJ-J*dP)/(P*(P+dP)) else -(J/P-g)
        else max ((J+dJ)/(P+dP)-g) 0) ∧
    (∀ p₀ q₀ p₁ q₁ : Law L,
      distinction p₁ q₁-distinction p₀ q₀=dot p₀ q₀-dot p₁ q₁ ∧
      (distinction p₁ q₁=distinction p₀ q₀ ↔ dot p₁ q₁=dot p₀ q₀)) ∧
    (∀ p q : Law L,
      excess p q=distinction p q-(distinction p p+distinction q q)/2 ∧
      (excess p q=0 ↔ p.mass=q.mass) ∧
      (∑ z : L × L, if z.1≠z.2 then (independentRead p q).mass z else 0)=
        distinction p q) ∧
    ((1-2*(1/100:ℝ)=98/100) ∧ (2*(1/100:ℝ)=2/100) ∧
      ((1-2*(1/100:ℝ))^2=9604/10000) ∧ (8*(1/100:ℝ)^2=8/10000) ∧
      (2*(1/100:ℝ)<1-2*(1/100:ℝ)) ∧
      (8*(1/100:ℝ)^2<(1-2*(1/100:ℝ))^2)) := by
  refine ⟨⟨fun information ↦ native_outcomes information G hG he he1,
    protected_outcomes G hG he he1,?_,?_⟩,?_,?_,?_,evaluated_error_bounds⟩
  · intro information priced view P noise hn ω hg t ht b
    exact actual_delivery information priced view P hn G hG ω hg ht b
  · intro information P noise hn
    exact slow_admitted information P.s_positive hn
  · intro P J dP dJ g hP hP'
    exact clipped_share_difference hP hP'
  · intro p₀ q₀ p₁ q₁
    exact ⟨distinction_difference _ _ _ _,distinction_equal_iff _ _ _ _⟩
  · intro p q
    exact ⟨excess_repeated p q,excess_zero_iff p q,independent_distinction p q⟩

end
end MindFormal.A695LearningValue.Price
