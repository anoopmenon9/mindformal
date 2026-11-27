import MindFormal.Chapters.Ch15.StoppedComparison
set_option linter.style.header false

namespace MindFormal.Transactions
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal ENNReal
open ItoFiltration
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Zero reference innovations vanish simultaneously, from integral linearity. -/
theorem zero_reference_innovation (E : StateExperiment Ω N n T Λ J) :
    letI := E.ground.probability
    ∀ᵐ z ∂E.ground.μ, ∀ t, itoVecCont E.ground.brownian E.horizon
      (0 : J → Lp ℝ 2 (predMeasure E.ground.filtration E.ground.μ E.horizon)) t z = 0 := by
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  filter_upwards [itoVecCont_sub hB E.horizon 0 0] with z hz t
  simpa only [sub_self] using (hz t).symm

/-- TX3.2 at an arbitrary chosen stopping time, for a finite contrast battery.
All drift, margin and accumulated bracket conditions share the same cap event.
Zero energy has zero tail and may use zero innovation allowance. Both the
preservation and reversal claims concern the original state-dependent run. -/
theorem stopped_finite_contrast_margin (E : StateExperiment Ω N n T Λ J)
    {K : Type*} [Fintype K] (a : K → CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : ∀ k c, mindFloor c = true → a k c = 0)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime E.ground.filtration τ)
    {H : ℝ≥0} (hH : H ≤ E.horizon)
    (allowance Q : K → ℝ) (hQ : ∀ k, 0 ≤ Q k) (hallow : ∀ k, 0 ≤ allowance k)
    (hpos : ∀ k, Q k ≠ 0 → 0 < allowance k)
    (cap : Set Ω) (hm : MeasurableSet cap) {epsilon : ℝ}
    (hcap : 1 - epsilon ≤ E.ground.μ.real cap)
    (budget : ∀ z ∈ cap, ∀ k, comparisonBracket E (a k) 0 τ H z ≤
      ENNReal.ofReal (Q k)) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ cap ∧
      max 0 (1 - epsilon - ∑ k, bracketPrice (allowance k) (Q k)) ≤ E.ground.μ.real good ∧
      ∀ z ∈ good, ∀ k,
        (∀ V, (∫ s in (0 : ℝ)..(stopTime (τ z) H : ℝ),
            max (-linearDrift (E.supportHistory z) (a k) s) 0) ≤ V →
          V + allowance k < linearValue (E.supportHistory z) (a k) 0 →
          ∀ t ≤ H, 0 < linearValue (E.supportHistory z) (a k) (stopTime (τ z) t)) ∧
        (∀ chi, 0 < chi →
          (∫ s in (0 : ℝ)..(stopTime (τ z) H : ℝ),
            linearDrift (E.supportHistory z) (a k) s) ≤
              -linearValue (E.supportHistory z) (a k) 0 - allowance k - chi →
          linearValue (E.supportHistory z) (a k) (stopTime (τ z) H) < 0) := by
  have := E.ground.probability
  let bad (k : K) : Set Ω := {z | (∃ t ≤ H,
      allowance k < |comparisonInnovation E (a k) 0 τ t z|) ∧
    comparisonBracket E (a k) 0 τ H z ≤ ENNReal.ofReal (Q k)}
  have hgoodae : ∀ᵐ z ∂E.ground.μ, E.own.data.toPhysicalNoiseData.Good z ∧
      ∀ t, itoVecCont E.ground.brownian E.horizon
        (0 : J → Lp ℝ 2 (predMeasure E.ground.filtration E.ground.μ E.horizon)) t z = 0 :=
    (physicalBrownian_good_ae E.own.data.toPhysicalNoiseData).and (zero_reference_innovation E)
  obtain ⟨good,hgm,hgc,hgq,hgp⟩ := finite_certificate_event E.ground.μ cap hm hcap bad
    (fun k ↦ bracketPrice (allowance k) (Q k))
    (fun k ↦ comparison_innovation_tail E (a k) 0 τ hτ hH (hQ k) (hallow k) (hpos k))
    hgoodae
  refine ⟨good,hgm,hgc,?_,?_⟩
  · apply max_le measureReal_nonneg
    have hh := min_le_right (1 : ℝ) (epsilon + ∑ k, bracketPrice (allowance k) (Q k))
    linarith
  · intro z hz k
    let G := E.supportHistory z
    have hnoise (t : ℝ≥0) (ht : t ≤ H) :
        |E.linearNoise (a k) (stopTime (τ z) t) z| ≤ allowance k := by
      have h : |comparisonInnovation E (a k) 0 τ t z| ≤ allowance k := by
        by_contra hn
        exact (hgq z hz).2 k ⟨⟨t,ht,lt_of_not_ge hn⟩,budget z (hgc hz) k⟩
      simpa only [comparisonInnovation, (hgq z hz).1.2, sub_zero] using h
    have haccount (s : ℝ≥0) : linearValue G (a k) s - linearValue G (a k) 0 =
        (∫ u in (0 : ℝ)..(s : ℝ), linearDrift G (a k) u) + E.linearNoise (a k) s z := by
      have hh := linear_accounting G (a k) (ha k) (le_refl 0) s.coe_nonneg
      rw [Real.toNNReal_zero, Real.toNNReal_coe, G.driver_zero] at hh
      simpa only [Pi.zero_apply, sub_zero, G, StateExperiment.supportHistory,
        E.own_driver_eq (hgq z hz).1.1, StateExperiment.linearNoise] using hh
    constructor
    · intro V hV hmargin t ht
      have hst : stopTime (τ z) t ≤ stopTime (τ z) H := by
        apply WithTop.coe_le_coe.mp
        rw [coe_stopTime, coe_stopTime]
        exact min_le_min (by exact_mod_cast ht) le_rfl
      have hd := drift_above_negative_variation G (a k) (stopTime (τ z) t).coe_nonneg
        (by exact_mod_cast hst)
      have hn := (abs_le.mp (hnoise t ht)).1
      have hh := haccount (stopTime (τ z) t)
      dsimp only [G] at hd hh
      have hd' := (neg_le_neg hV).trans hd
      linarith only [hd', hmargin, hn, hh]
    · intro chi hchi hfall
      have hn := (abs_le.mp (hnoise H le_rfl)).2
      have hh := haccount (stopTime (τ z) H)
      dsimp only [G] at hh
      linarith

end
end MindFormal.Transactions
