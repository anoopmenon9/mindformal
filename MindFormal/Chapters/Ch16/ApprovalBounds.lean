import MindFormal.Chapters.Ch15.ContrastMargin
set_option linter.style.header false

namespace MindFormal.MarketWelfare
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
open Transactions
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Q2.1 on the experiment's original innovation, with no reference - noise
or fixed - loading replacement. -/
theorem own_value_accounting (E : StateExperiment Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : ∀ c, mindFloor c = true → a c = 0) (H : ℝ≥0) {z : Ω}
    (hz : E.own.data.toPhysicalNoiseData.Good z) :
    linearValue (E.supportHistory z) a H = linearValue (E.supportHistory z) a 0 +
      (∫ s in (0 : ℝ)..H, linearDrift (E.supportHistory z) a s) + E.linearNoise a H z := by
  have h := linear_accounting (E.supportHistory z) a ha (le_refl 0) H.coe_nonneg
  have hn : (∑ c, a c * ((E.supportHistory z).driver H c -
      (E.supportHistory z).driver 0 c)) = E.linearNoise a H z := by
    simp only [(E.supportHistory z).driver_zero, Pi.zero_apply, sub_zero,
      StateExperiment.linearNoise, ← E.own_driver_eq hz]
  rw [Real.toNNReal_coe, Real.toNNReal_zero, hn] at h
  linarith

/-- Q2.1--2 on every original own - noise history and any finite battery of
fixed deterministic comparisons. Full signed drift and bracket caps are E;
the common event and its exact exponential bill are derived. -/
theorem approval_intervals (E : StateExperiment Ω N n T Λ J)
    {K : Type*} [Fintype K] (a : K → CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : ∀ k c, mindFloor c = true → a k c = 0)
    {H : ℝ≥0} (hH : H ≤ E.horizon) (allowance Q lower upper : K → ℝ)
    (hQ : ∀ k, 0 ≤ Q k) (hallow : ∀ k, 0 ≤ allowance k)
    (hpos : ∀ k, Q k ≠ 0 → 0 < allowance k)
    (cap : Set Ω) (hm : MeasurableSet cap) {epsilon : ℝ}
    (hcap : 1 - epsilon ≤ E.ground.μ.real cap)
    (budget : ∀ z ∈ cap, ∀ k, linearBracket E (a k) H z ≤ ENNReal.ofReal (Q k))
    (drift : ∀ z ∈ cap, ∀ k,
      lower k ≤ (∫ s in (0 : ℝ)..H, linearDrift (E.supportHistory z) (a k) s) ∧
      (∫ s in (0 : ℝ)..H, linearDrift (E.supportHistory z) (a k) s) ≤ upper k) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ cap ∧
      max 0 (1 - epsilon - ∑ k, bracketPrice (allowance k) (Q k)) ≤ E.ground.μ.real good ∧
      ∀ z ∈ good, ∀ k,
        linearValue (E.supportHistory z) (a k) 0 + lower k - allowance k ≤
          linearValue (E.supportHistory z) (a k) H ∧
        linearValue (E.supportHistory z) (a k) H ≤
          linearValue (E.supportHistory z) (a k) 0 + upper k + allowance k := by
  have := E.ground.probability
  let bad := fun k ↦ {z | (∃ t ≤ H, allowance k < |E.linearNoise (a k) t z|) ∧
    linearBracket E (a k) H z ≤ ENNReal.ofReal (Q k)}
  obtain ⟨good, hgm, hgc, hg, hmass⟩ := finite_certificate_event E.ground.μ cap hm hcap bad
    (fun k ↦ bracketPrice (allowance k) (Q k))
    (fun k ↦ linear_bracket_tail E (a k) hH (hQ k) (hallow k) (hpos k))
    (physicalBrownian_good_ae E.own.data.toPhysicalNoiseData)
  refine ⟨good, hgm, hgc, ?_, ?_⟩
  · apply max_le measureReal_nonneg
    have hh := min_le_right (1 : ℝ) (epsilon + ∑ k, bracketPrice (allowance k) (Q k))
    linarith
  · intro z hz k
    have hn : |E.linearNoise (a k) H z| ≤ allowance k := by
      by_contra h
      exact (hg z hz).2 k ⟨⟨H,le_rfl,lt_of_not_ge h⟩,budget z (hgc hz) k⟩
    have he := own_value_accounting E (a k) (ha k) H (hg z hz).1
    have hd := drift z (hgc hz) k
    exact ⟨by linarith [(abs_le.mp hn).1], by linarith [(abs_le.mp hn).2]⟩

/-- Positive net teaching over the entering disadvantage certifies approval;
the opposite upper endpoint certifies dissent, on the same simultaneous event. -/
theorem approval_from_intervals {F0 FH lower upper allowance : ℝ}
    (bounds : F0 + lower - allowance ≤ FH ∧ FH ≤ F0 + upper + allowance) :
    (-F0 + allowance < lower → 0 < FH) ∧
    (upper < -F0 - allowance → FH < 0) ∧
    (F0 < 0 → -F0 + allowance < lower → F0 < 0 ∧ 0 < FH) := by
  exact ⟨by intro h; linarith [bounds.1], by intro h; linarith [bounds.2],
    by intro h0 h; exact ⟨h0, by linarith [bounds.1]⟩⟩

/-- Q2.2 simultaneously for every member of any finite population and every
fixed alternative. Each member keeps their own admitted noise coefficients. -/
theorem approval_population_intervals {P K : Type*} [Fintype P] [Fintype K]
    (G : EquationGround Ω J) (E : P → StateExperiment Ω N n T Λ J)
    (ground : ∀ p, (E p).ground = G)
    (a : P → K → CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : ∀ p k c, mindFloor c = true → a p k c = 0)
    {H : ℝ≥0} (hH : ∀ p, H ≤ (E p).horizon) (allowance Q lower upper : P × K → ℝ)
    (hQ : ∀ k, 0 ≤ Q k) (hallow : ∀ k, 0 ≤ allowance k)
    (hpos : ∀ k, Q k ≠ 0 → 0 < allowance k)
    (cap : Set Ω) (hm : MeasurableSet cap) {epsilon : ℝ}
    (hcap : 1 - epsilon ≤ G.μ.real cap)
    (budget : ∀ z ∈ cap, ∀ k : P × K,
      linearBracket (E k.1) (a k.1 k.2) H z ≤ ENNReal.ofReal (Q k))
    (drift : ∀ z ∈ cap, ∀ k : P × K,
      lower k ≤ (∫ s in (0 : ℝ)..H, linearDrift ((E k.1).supportHistory z) (a k.1 k.2) s) ∧
      (∫ s in (0 : ℝ)..H, linearDrift ((E k.1).supportHistory z) (a k.1 k.2) s) ≤ upper k) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ cap ∧
      max 0 (1 - epsilon - ∑ k, bracketPrice (allowance k) (Q k)) ≤ G.μ.real good ∧
      ∀ z ∈ good, ∀ k : P × K,
        linearValue ((E k.1).supportHistory z) (a k.1 k.2) 0 + lower k - allowance k ≤
          linearValue ((E k.1).supportHistory z) (a k.1 k.2) H ∧
        linearValue ((E k.1).supportHistory z) (a k.1 k.2) H ≤
          linearValue ((E k.1).supportHistory z) (a k.1 k.2) 0 + upper k + allowance k := by
  have := G.probability
  let bad := fun k : P × K ↦ {z | (∃ t ≤ H, allowance k <
    |(E k.1).linearNoise (a k.1 k.2) t z|) ∧
      linearBracket (E k.1) (a k.1 k.2) H z ≤ ENNReal.ofReal (Q k)}
  have tails (k : P × K) : G.μ.real (bad k) ≤ bracketPrice (allowance k) (Q k) := by
    rw [← ground k.1]
    exact linear_bracket_tail (E k.1) (a k.1 k.2) (hH k.1) (hQ k) (hallow k) (hpos k)
  have physical : ∀ᵐ z ∂G.μ, ∀ p, (E p).own.data.toPhysicalNoiseData.Good z := by
    apply ae_all_iff.mpr
    intro p
    rw [← ground p]
    exact physicalBrownian_good_ae (E p).own.data.toPhysicalNoiseData
  obtain ⟨good, hgm, hgc, hg, hmass⟩ := finite_certificate_event G.μ cap hm hcap bad
    (fun k ↦ bracketPrice (allowance k) (Q k)) tails physical
  refine ⟨good, hgm, hgc, ?_, ?_⟩
  · apply max_le measureReal_nonneg
    have hh := min_le_right (1 : ℝ) (epsilon + ∑ k, bracketPrice (allowance k) (Q k))
    linarith
  · intro z hz k
    have hn : |(E k.1).linearNoise (a k.1 k.2) H z| ≤ allowance k := by
      by_contra h
      exact (hg z hz).2 k ⟨⟨H,le_rfl,lt_of_not_ge h⟩,budget z (hgc hz) k⟩
    have he := own_value_accounting (E k.1) (a k.1 k.2) (ha k.1 k.2) H ((hg z hz).1 k.1)
    have hd := drift z (hgc hz) k
    exact ⟨by linarith [(abs_le.mp hn).1], by linarith [(abs_le.mp hn).2]⟩

/-- A complete net write exceeding entering disadvantage and the original
innovation allowance teaches approval simultaneously throughout a finite population. -/
theorem approval_taught {P K : Type*} [Fintype P] [Fintype K]
    (G : EquationGround Ω J) (E : P → StateExperiment Ω N n T Λ J)
    (ground : ∀ p, (E p).ground = G)
    (a : P → K → CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : ∀ p k c, mindFloor c = true → a p k c = 0)
    {H : ℝ≥0} (hH : ∀ p, H ≤ (E p).horizon) (allowance Q lower upper : P × K → ℝ)
    (hQ : ∀ k, 0 ≤ Q k) (hallow : ∀ k, 0 ≤ allowance k)
    (hpos : ∀ k, Q k ≠ 0 → 0 < allowance k)
    (cap : Set Ω) (hm : MeasurableSet cap) {epsilon : ℝ}
    (hcap : 1 - epsilon ≤ G.μ.real cap)
    (budget : ∀ z ∈ cap, ∀ k : P × K,
      linearBracket (E k.1) (a k.1 k.2) H z ≤ ENNReal.ofReal (Q k))
    (drift : ∀ z ∈ cap, ∀ k : P × K,
      lower k ≤ (∫ s in (0 : ℝ)..H, linearDrift ((E k.1).supportHistory z) (a k.1 k.2) s) ∧
      (∫ s in (0 : ℝ)..H, linearDrift ((E k.1).supportHistory z) (a k.1 k.2) s) ≤ upper k)
    (teaching : ∀ z ∈ cap, ∀ k : P × K,
      -linearValue ((E k.1).supportHistory z) (a k.1 k.2) 0 + allowance k < lower k) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ cap ∧
      max 0 (1 - epsilon - ∑ k, bracketPrice (allowance k) (Q k)) ≤ G.μ.real good ∧
      ∀ z ∈ good, ∀ k : P × K,
        0 < linearValue ((E k.1).supportHistory z) (a k.1 k.2) H := by
  obtain ⟨good, hgm, hgc, hmass, bounds⟩ := approval_population_intervals G E ground a ha hH
    allowance Q lower upper hQ hallow hpos cap hm hcap budget drift
  refine ⟨good, hgm, hgc, hmass, ?_⟩
  intro z hz k
  exact (approval_from_intervals (bounds z hz k)).1 (teaching z (hgc hz) k)

end
end MindFormal.MarketWelfare
