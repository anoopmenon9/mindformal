import MindFormal.Chapters.Ch11.RoleDoses
set_option linter.style.header false

/-! PG1.9 on the original zero-start experiment, with PG1.7 discharged. -/
namespace MindFormal.Page
noncomputable section
open Set MeasureTheory PageFamily
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Parameters N) (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) B) (T : ℝ≥0)
    {K : Type*} [Fintype K] (cut : K → ℝ) (inputJump targetJump : K → Fin N → ℝ)
    (hc : ∀ k, 0 ≤ cut k) (hsat : P.saturated = false) {U X Kw bx bw : ℝ}
    (hU : 0 ≤ U) (hbx : 0 ≤ bx) (hKw : 0 ≤ Kw)
    (hX : 1 - P.activity.g + 2 * bx < X)
    (hu : ∀ s ∈ Icc (0 : ℝ) T, ∀ i,
      0 ≤ stepSignal cut inputJump s i ∧ stepSignal cut inputJump s i ≤ U)
    (hmodel : ∀ s ∈ Icc (0 : ℝ) T, ∀ i,
      normalizedTarget P.activity.σ P.activity.g (stepSignal cut inputJump s) i =
        stepSignal cut targetJump s i)
    (hworld : ∀ᵐ ω ∂B.μ, ∀ᵐ s ∂volume, s ∈ Icc (0 : ℝ) T →
      ∀ h, ChronologicalHistory h → ∀ i,
      0 ≤ strictPastInput W.world s h ω i - stepSignal cut inputJump s i ∧
      strictPastInput W.world s h ω i - stepSignal cut inputJump s i ≤ P.a)
    (hclose : roleDoseBound P U X T +
      roleLinkError P U X Kw (jumpVariation cut targetJump T) bx bw T < Kw)

local notation "E" => experimentWorld P B hB H W
local notation "Δ" => roleLinkError P U X Kw (jumpVariation cut targetJump T) bx bw T

include hc hsat hU hbx hKw hX hu hmodel hworld hclose in
/-- PG1.9 for every allowed finite display and causal world. All right-row
entries are at least -Δ; every absent role's whole row is within Δ; each
listed right demonstration contributes the printed dose. Neither a learned
row nor a cap is a premise. The coefficient Te is the display's computed target. -/
theorem role_learned_rows {D : Type*} [Fintype D] {Te d : ℝ}
    (hTe : 0 ≤ Te) (hd : 0 ≤ d) (a : D → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hat : ∀ k, a k + d ≤ T)
    (hdis : Pairwise fun k l ↦ Disjoint (Ioc (a k) (a k + d)) (Ioc (a l) (a l + d)))
    (role cue : Fin N)
    (hplateau : ∀ k, ∀ s ∈ Ioc (a k) (a k + d),
      stepSignal cut inputJump s role = U ∧ stepSignal cut targetJump s role = Te ∧
      stepSignal cut targetJump s cue = Te) :
    ∀ᵐ ω ∂B.μ,
      (∀ s ∈ Icc (0 : ℝ) T, ∀ i,
        |((E).supportHistory ω).driver s.toNNReal (.inr (.inl i))| ≤ bx) →
      (∀ s ∈ Icc (0 : ℝ) T, ∀ i j,
        |((E).supportHistory ω).driver s.toNNReal (.inl (i,j))| ≤ bw) →
      (Fintype.card D*P.m*((1-P.β)*U+P.β*Te)*Te*
          (d-(1-Real.exp (-P.rate*d))/P.rate)-Δ ≤
        mindRelation (((E).supportHistory ω).state T) role cue) ∧
      (∀ i j, -Δ ≤ mindRelation (((E).supportHistory ω).state T) i j) ∧
      (∀ left, (∀ s ∈ Icc (0 : ℝ) T, stepSignal cut inputJump s left = 0) →
        ∀ j, |mindRelation (((E).supportHistory ω).state T) left j| ≤ Δ) := by
  filter_upwards [role_prefix_certificate P B hB H W T cut inputJump targetJump hc hsat
    hU hbx hKw hX hu hmodel hworld hclose] with ω hp hx hw
  have henc := (hp hx hw T ⟨T.coe_nonneg,le_rfl⟩).2.2
  have hdose := role_dose_plateaux_lower P B hB H W ω cut inputJump targetJump
    T.coe_nonneg hU hTe hd a ha hat hdis (fun s hs i ↦ (hu s hs i).1) hmodel role cue hplateau
  refine ⟨by linarith [(abs_le.mp (henc role cue)).1], ?_, ?_⟩
  · intro i j
    have hz := (role_dose_bounds P B hB H W ω cut inputJump targetJump T.coe_nonneg
      (X := X) (by linarith) hu hmodel i j).1
    linarith [(abs_le.mp (henc i j)).1]
  · intro left habsent j
    have he := henc left j
    rw [role_dose_absent P B hB H W ω cut inputJump targetJump T.coe_nonneg hmodel
      left j habsent, sub_zero] at he
    exact he

include hc hsat hU hbx hKw hX hu hmodel hworld hclose in
/-- If a competing role is also demonstrated, its cue link is at most
the printed wrong-role baseline plus Δ. This derives the baseline and the
actual noisy row from the same finite display and terminal PG1.7 condition. -/
theorem role_learned_wrong_upper {D : Type*} [Fintype D] {Te d : ℝ}
    (hTe : 0 ≤ Te) (hd : 0 ≤ d) (a : D → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hat : ∀ k, a k + d ≤ T)
    (hdis : Pairwise fun k l ↦ Disjoint (Ioc (a k) (a k + d)) (Ioc (a l) (a l + d)))
    (role cue : Fin N)
    (hcue : ∀ s ∈ Icc (0 : ℝ) T, stepSignal cut targetJump s cue ≤ Te)
    (hplateau : ∀ k, ∀ s ∈ Ioc (a k) (a k + d),
      stepSignal cut inputJump s role = U ∧ stepSignal cut targetJump s role = Te)
    (habsent : ∀ s ∈ Icc (0 : ℝ) T, (∀ k, s ∉ Ioc (a k) (a k + d)) →
      stepSignal cut inputJump s role = 0) :
    ∀ᵐ ω ∂B.μ,
      (∀ s ∈ Icc (0 : ℝ) T, ∀ i,
        |((E).supportHistory ω).driver s.toNNReal (.inr (.inl i))| ≤ bx) →
      (∀ s ∈ Icc (0 : ℝ) T, ∀ i j,
        |((E).supportHistory ω).driver s.toNNReal (.inl (i,j))| ≤ bw) →
      mindRelation (((E).supportHistory ω).state T) role cue ≤
        2*Fintype.card D*P.m*((1-P.β)*U+P.β*Te)*Te*d+Δ := by
  filter_upwards [role_prefix_certificate P B hB H W T cut inputJump targetJump hc hsat
    hU hbx hKw hX hu hmodel hworld hclose] with ω hp hx hw
  have henc := (hp hx hw T ⟨T.coe_nonneg,le_rfl⟩).2.2 role cue
  have hdose := role_dose_plateaux_upper P B hB H W ω cut inputJump targetJump
    T.coe_nonneg hU hTe hd a ha hat hdis (fun s hs i ↦ (hu s hs i).1) hmodel role cue
    hcue hplateau habsent
  linarith [(abs_le.mp henc).2]

end
end MindFormal.Page
