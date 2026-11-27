import MindFormal.Chapters.Ch15.StoppedComparison
import MindFormal.Chapters.Ch16.ApprovalBounds
set_option linter.style.header false

namespace MindFormal.MarketWelfare
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal ENNReal
open ItoFiltration Transactions
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

def pairedValueBracket (E F : StateExperiment Ω N n T Λ J)
    (a b : CoordinateIndex (Fin N) n T Λ → ℝ) (H : ℝ≥0) (z : Ω) : ℝ≥0∞ :=
  sqIntegral H (fun p j ↦ (∑ c, a c * E.ownLoading p.2 p.1 c j) -
    ∑ c, b c * F.ownLoading p.2 p.1 c j) z

/-- The original two continuations' common - source difference tail. Localization
uses the existing stopped comparison; covariance is retained before squaring. -/
theorem paired_value_tail (E F : StateExperiment Ω N n T Λ J)
    (ground : E.ground = F.ground) (horizon : E.horizon = F.horizon)
    (a b : CoordinateIndex (Fin N) n T Λ → ℝ) {H : ℝ≥0} (hH : H ≤ E.horizon)
    {allowance Q : ℝ} (hQ : 0 ≤ Q) (hb : 0 ≤ allowance) (hpos : Q ≠ 0 → 0 < allowance) :
    E.ground.μ.real {z | (∃ t ≤ H, allowance < |E.linearNoise a t z - F.linearNoise b t z|) ∧
      pairedValueBracket E F a b H z ≤ ENNReal.ofReal Q} ≤ bracketPrice allowance Q := by
  have := E.ground.probability
  let A := {z | (∃ t ≤ H, allowance < |E.linearNoise a t z - F.linearNoise b t z|) ∧
    pairedValueBracket E F a b H z ≤ ENNReal.ofReal Q}
  have hμ : E.ground.μ = F.ground.μ := congrArg EquationGround.μ ground
  rw [hμ]
  apply F.probability_le_of_levels
  intro k
  have transport (G : EquationGround Ω J) (total : ℝ≥0)
      (hG : G = F.ground) (hT : total = F.horizon) :
      haveI := G.probability
      ∃ f : J → Lp ℝ 2 (predMeasure G.filtration G.μ total),
        ∀ᵐ z ∂G.μ, (F.horizon : WithTop ℝ≥0) ≤ (F.bridge.level k).ownExit z →
          (∀ t, F.linearNoise b t z = itoVecCont G.brownian total f t z) ∧
          ∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T F.horizon, ∀ j,
            f j (s,z) = ∑ c, b c * F.ownLoading z s c j := by
    subst G total
    exact ⟨F.levelLinearRow b k, F.levelLinear_ident b k⟩
  obtain ⟨f, hident⟩ := transport E.ground E.horizon ground horizon
  let tau : Ω → WithTop ℝ≥0 := fun _ ↦ (H : WithTop ℝ≥0)
  have htau : IsStoppingTime E.ground.filtration tau := isStoppingTime_const _ _
  have hc := comparison_innovation_tail E a f tau htau hH hQ hb hpos
  have hsub : A ≤ᵐ[E.ground.μ]
      {z | (∃ t ≤ H, allowance < |comparisonInnovation E a f tau t z|) ∧
        comparisonBracket E a f tau H z ≤ ENNReal.ofReal Q} ∪
      {z | (F.bridge.level k).ownExit z < F.horizon} := by
    filter_upwards [hident] with z hz ha
    by_cases hk : (F.horizon : WithTop ℝ≥0) ≤ (F.bridge.level k).ownExit z
    · left
      have he (t : ℝ≥0) (ht : t ≤ H) : comparisonInnovation E a f tau t z =
          E.linearNoise a t z - F.linearNoise b t z := by
        unfold comparisonInnovation
        rw [stopTime_of_le (show (t : WithTop ℝ≥0) ≤ tau z from WithTop.coe_le_coe.mpr ht),
          ← (hz hk).1 t]
      have henergy : comparisonBracket E a f tau H z = pairedValueBracket E F a b H z := by
        unfold comparisonBracket pairedValueBracket sqIntegral
        apply lintegral_congr_ae
        have hf := ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Ioc_right (hH.trans_eq horizon)) (hz hk).2
        filter_upwards [hf, ae_restrict_mem measurableSet_Ioc] with s hs hsH
        have hsτ : (s,z) ∈ stopSet tau := WithTop.coe_le_coe.mpr hsH.2
        simp only [Set.indicator_of_mem hsτ, hs]
      refine ⟨?_, henergy ▸ ha.2⟩
      obtain ⟨t, ht, hbig⟩ := ha.1
      exact ⟨t, ht, by rw [he t ht]; exact hbig⟩
    · exact Or.inr (not_le.mp hk)
  rw [← hμ]
  exact ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
    (measureReal_union_le _ _)).trans (add_le_add hc le_rfl)

/-- The covariance identity in Q2.4; a single shared source is squared only
after the two complete signed loadings have been subtracted. -/
theorem paired_bracket_covariance (left right : J → ℝ) :
    (∑ j, (left j - right j)^2) =
      (∑ j, (left j)^2) + (∑ j, (right j)^2) - 2 * ∑ j, left j * right j := by
  calc
    _ = ∑ j, (left j ^ 2 + right j ^ 2 - 2 * (left j * right j)) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

/-- Q2.4's simultaneous quantitative intervals, for arbitrary finite
populations and fixed comparison families. Differing entering judgments stay
in the interval center; both original continuations retain all moving parts. -/
theorem paired_profile_intervals {P K : Type*} [Fintype P] [Fintype K]
    (G : EquationGround Ω J) (E F : P → StateExperiment Ω N n T Λ J)
    (groundE : ∀ p, (E p).ground = G) (groundF : ∀ p, (F p).ground = G)
    (horizon : ∀ p, (E p).horizon = (F p).horizon)
    (a b : P → K → CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : ∀ p k c, mindFloor c = true → a p k c = 0)
    (hb : ∀ p k c, mindFloor c = true → b p k c = 0)
    {H : ℝ≥0} (hH : ∀ p, H ≤ (E p).horizon) (allowance Q lower upper : P × K → ℝ)
    (hQ : ∀ k, 0 ≤ Q k) (hallow : ∀ k, 0 ≤ allowance k)
    (hpos : ∀ k, Q k ≠ 0 → 0 < allowance k)
    (cap : Set Ω) (hm : MeasurableSet cap) {epsilon : ℝ}
    (hcap : 1 - epsilon ≤ G.μ.real cap)
    (budget : ∀ z ∈ cap, ∀ k : P × K,
      pairedValueBracket (E k.1) (F k.1) (a k.1 k.2) (b k.1 k.2) H z ≤
        ENNReal.ofReal (Q k))
    (drift : ∀ z ∈ cap, ∀ k : P × K,
      lower k ≤ (∫ s in (0 : ℝ)..H,
        linearDrift ((E k.1).supportHistory z) (a k.1 k.2) s -
          linearDrift ((F k.1).supportHistory z) (b k.1 k.2) s) ∧
      (∫ s in (0 : ℝ)..H, linearDrift ((E k.1).supportHistory z) (a k.1 k.2) s -
        linearDrift ((F k.1).supportHistory z) (b k.1 k.2) s) ≤ upper k) :
    let difference := fun z (k : P × K) t ↦
      linearValue ((E k.1).supportHistory z) (a k.1 k.2) t -
        linearValue ((F k.1).supportHistory z) (b k.1 k.2) t
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ cap ∧
      max 0 (1 - epsilon - ∑ k, bracketPrice (allowance k) (Q k)) ≤ G.μ.real good ∧
      ∀ z ∈ good, ∀ k : P × K,
        difference z k 0 + lower k - allowance k ≤ difference z k H ∧
        difference z k H ≤ difference z k 0 + upper k + allowance k := by
  intro difference
  have := G.probability
  let bad := fun k : P × K ↦ {z | (∃ t ≤ H, allowance k <
    |(E k.1).linearNoise (a k.1 k.2) t z - (F k.1).linearNoise (b k.1 k.2) t z|) ∧
      pairedValueBracket (E k.1) (F k.1) (a k.1 k.2) (b k.1 k.2) H z ≤ ENNReal.ofReal (Q k)}
  have tails (k : P × K) : G.μ.real (bad k) ≤ bracketPrice (allowance k) (Q k) := by
    rw [← groundE k.1]
    exact paired_value_tail (E k.1) (F k.1) ((groundE k.1).trans (groundF k.1).symm)
      (horizon k.1) (a k.1 k.2) (b k.1 k.2) (hH k.1) (hQ k) (hallow k) (hpos k)
  have physical : ∀ᵐ z ∂G.μ, ∀ p,
      (E p).own.data.toPhysicalNoiseData.Good z ∧ (F p).own.data.toPhysicalNoiseData.Good z := by
    apply ae_all_iff.mpr
    intro p
    have he : ∀ᵐ z ∂G.μ, (E p).own.data.toPhysicalNoiseData.Good z := by
      rw [← groundE p]
      exact physicalBrownian_good_ae (E p).own.data.toPhysicalNoiseData
    have hf : ∀ᵐ z ∂G.μ, (F p).own.data.toPhysicalNoiseData.Good z := by
      rw [← groundF p]
      exact physicalBrownian_good_ae (F p).own.data.toPhysicalNoiseData
    exact he.and hf
  obtain ⟨good, hgm, hgc, hg, hmass⟩ := finite_certificate_event G.μ cap hm hcap bad
    (fun k ↦ bracketPrice (allowance k) (Q k)) tails physical
  refine ⟨good, hgm, hgc, ?_, ?_⟩
  · apply max_le measureReal_nonneg
    have hh := min_le_right (1 : ℝ) (epsilon + ∑ k, bracketPrice (allowance k) (Q k))
    linarith
  · intro z hz k
    have hn : |(E k.1).linearNoise (a k.1 k.2) H z-
        (F k.1).linearNoise (b k.1 k.2) H z| ≤ allowance k := by
      by_contra h
      exact (hg z hz).2 k ⟨⟨H,le_rfl,lt_of_not_ge h⟩,budget z (hgc hz) k⟩
    have he := own_value_accounting (E k.1) (a k.1 k.2) (ha k.1 k.2) H
      ((hg z hz).1 k.1).1
    have hf := own_value_accounting (F k.1) (b k.1 k.2) (hb k.1 k.2) H
      ((hg z hz).1 k.1).2
    have hi := intervalIntegral.integral_sub
      (linear_drift_integrable ((E k.1).supportHistory z) (a k.1 k.2) (le_refl 0) H.coe_nonneg)
      (linear_drift_integrable ((F k.1).supportHistory z) (b k.1 k.2) (le_refl 0) H.coe_nonneg)
    have hd := drift z (hgc hz) k
    dsimp [difference]
    exact ⟨by linarith [(abs_le.mp hn).1], by linarith [(abs_le.mp hn).2]⟩

end
end MindFormal.MarketWelfare
