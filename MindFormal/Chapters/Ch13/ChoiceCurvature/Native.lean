import MindFormal.Chapters.Ch13.ChoiceCurvature.Conclusions
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.ChoiceCurvature
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

theorem consequence_sum {C : Type*} (selected : Finset C)
    (W x coefficient value : C → ℝ) {χ γ : ℝ} (hχ : χ ≠ 0)
    (hx : ∀ j ∈ selected, x j=χ*coefficient j)
    (hW : ∀ j ∈ selected, W j=γ*value j/χ) :
    (∑ j ∈ selected, W j*x j)=γ*(∑ j ∈ selected, coefficient j*value j) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hx j hj,hW j hj]
  field_simp

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : GroupsWorld.ObservedContinuation μ ℱ A N n V Λ J) (a : A)

/-- The full forecast residual and native response hypotheses are kept
separate. These conclusions never construct or copy a learned circuit. -/
structure InterpretationClaims : Prop where
  forecast : FullResidual (r.member a)
  native : ResponseClaims r
  equalTarget : ∀ θ offset γ sw sj ε T : ℝ, 0 < T → 2*ε < γ*(sw-sj) →
    (θ-(offset+γ*sw)+ε)*T < (θ-(offset+γ*sj)-ε)*T
  unequalTargets : ∀ dw dj Tw Tj : ℝ, 0 < Tw → 0 < Tj →
    (dw/Tw < dj/Tj ↔ dw*Tj < dj*Tw)
  inputRoute : ∀ (z : Fin (N a) → ℝ) i j (γ sw sj : ℝ),
    0 < pool (r.member a).activity.σ z →
    0 ≤ z i/pool (r.member a).activity.σ z-(r.member a).activity.g →
    0 ≤ z j/pool (r.member a).activity.σ z-(r.member a).activity.g →
    z i-z j=γ*(sw-sj) →
    normalizedTarget (r.member a).activity.σ (r.member a).activity.g z i-
      normalizedTarget (r.member a).activity.σ (r.member a).activity.g z j=
        γ*(sw-sj)/pool (r.member a).activity.σ z
  routingProducts : ∀ (selected : Finset (Fin (N a)))
    (W x coefficient value : Fin (N a) → ℝ) (χ γ : ℝ), χ ≠ 0 →
    (∀ j ∈ selected, x j=χ*coefficient j) →
    (∀ j ∈ selected, W j=γ*value j/χ) →
    (∑ j ∈ selected, W j*x j)=γ*(∑ j ∈ selected, coefficient j*value j)
  signedResidual : ∀ actual reference ε : ℝ, |actual-reference| ≤ ε →
    (ε < reference → 0 < actual) ∧ (ε < -reference → actual < 0)

theorem interpretation_claims : InterpretationClaims r a where
  forecast := full_residual (r.member a)
  native := response_claims r
  equalTarget := fun _ _ _ _ _ _ _ ↦ requirement_products
  unequalTargets := fun _ _ _ _ ↦ unequal_requirement_products
  inputRoute := fun z i j _ _ _ ↦ common_pool_target z i j
  routingProducts := fun selected W x coefficient value _ _ ↦
    consequence_sum selected W x coefficient value
  signedResidual := fun actual reference ε ↦ signed_margin
    (actual := actual) (reference := reference) (ε := ε)

end
end MindFormal.ChoiceCurvature
