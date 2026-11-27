import MindFormal.Tools.GroupsWorld.HilbertPushLocality
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! The actual regulator of a cutoff solution and its stopped locality.
The free-path comparison is proved for original stochastic integrals. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {hB : BrownianFiltration μ ℱ B}
  {c c' : HSLipschitzCoeff ℱ I J} {x₀ : Ω → I → ℝ}
  {mask : I → Bool} {Z Z' : ℝ≥0 → Ω → I → ℝ}

namespace HSLipschitzCoeff.IsSolution

def integrand (hZ : c.IsSolution (T := T) hB (.floor mask) x₀ Z) :
    Lp (I → ℝ) 2 (predMeasure ℱ μ T) := hZ.2.2.choose.toLp _

def regulator (hZ : c.IsSolution (T := T) hB (.floor mask) x₀ Z) :=
  c.push hB mask x₀ hZ.integrand

theorem regulator_continuous (hZ : c.IsSolution (T := T) hB (.floor mask) x₀ Z) (ω : Ω) :
    Continuous fun t ↦ hZ.regulator t ω := c.push_continuous hB mask x₀ _ ω

theorem regulator_adapted (hZ : c.IsSolution (T := T) hB (.floor mask) x₀ Z)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) : StronglyAdapted ℱ hZ.regulator :=
  c.push_adapted hB mask hnull hx₀ _

theorem regulator_monotone (hZ : c.IsSolution (T := T) hB (.floor mask) x₀ Z)
    (ω : Ω) (i : I) : Monotone fun t ↦ hZ.regulator t ω i :=
  floorPush_monotone T mask _ i

theorem regulator_boundedVariation (hZ : c.IsSolution (T := T) hB (.floor mask) x₀ Z)
    (ω : Ω) (i : I) (H : ℝ≥0) :
    BoundedVariationOn (fun t ↦ hZ.regulator t ω i) (Icc 0 H) :=
  c.push_boundedVariation hB mask x₀ _ ω i H

theorem regulator_eq_until
    (hZ : c.IsSolution (T := T) hB (.floor mask) x₀ Z)
    (hZ' : c'.IsSolution (T := T) hB (.floor mask) x₀ Z')
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (he : ∀ᵐ ω ∂μ, ∀ s : ℝ≥0, 0 < s → (s : WithTop ℝ≥0) ≤ τ ω →
      c.drift (s, ω) (Z s ω) = c'.drift (s, ω) (Z s ω) ∧
      c.amp (s, ω) (Z s ω) = c'.amp (s, ω) (Z s ω)) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
      hZ.regulator t ω = hZ'.regulator t ω := by
  have hstate := HSLipschitzCoeff.eq_of_agree_until hB hτ hnull (.floor mask) c c' hZ hZ' he
  have hp : ∀ᵐ z ∂(predMeasure ℱ μ T), 0 < z.1 := by
    have hs : ∀ᵐ z ∂(predMeasure ℱ μ T), z ∈ Ioc 0 T ×ˢ (univ : Set Ω) := by
      rw [predMeasure_eq_restrict]
      exact ae_restrict_mem (measurableSet_predictable_Ioc_prod (𝓕 := ℱ) 0 T MeasurableSet.univ)
    exact hs.mono fun _ h ↦ h.1.1
  have he' := ae_predMeasure_of_ae_all (T := T) hnull
    (P := fun z ↦ 0 < z.1 → z ∈ stopSet τ →
      c.drift z (Z z.1 z.2) = c'.drift z (Z z.1 z.2) ∧
      c.amp z (Z z.1 z.2) = c'.amp z (Z z.1 z.2)) he
  have hs' := ae_predMeasure_of_ae_all (T := T) hnull
    (P := fun z ↦ z ∈ stopSet τ → Z z.1 z.2 = Z' z.1 z.2) hstate
  have hcoeff : ∀ᵐ z ∂(predMeasure ℱ μ T), z ∈ stopSet τ →
      c.drift z (hZ.integrand z) = c'.drift z (hZ'.integrand z) ∧
      c.amp z (hZ.integrand z) = c'.amp z (hZ'.integrand z) := by
    filter_upwards [hZ.2.2.choose.coeFn_toLp, hZ'.2.2.choose.coeFn_toLp, he', hs', hp]
      with z hz hz' heω hsω hpos ht
    dsimp only [integrand]
    rw [hz, hz', ← hsω ht]
    exact heω hpos ht
  have hfree := HSLipschitzCoeff.freePath_eq_until hB hτ c c' x₀
    hZ.integrand hZ'.integrand hcoeff
  filter_upwards [hfree, hstate, hZ.2.2.choose_spec, hZ'.2.2.choose_spec,
    c.continuous_freePath hB x₀ hZ.integrand,
    c'.continuous_freePath hB x₀ hZ'.integrand] with ω hf hs hz hz' hc hc' t ht
  change c.push hB mask x₀ hZ.integrand t ω = c'.push hB mask x₀ hZ'.integrand t ω
  change ∀ t, Z t ω = c.solPath hB (.floor mask) x₀ hZ.integrand t ω at hz
  change ∀ t, Z' t ω = c'.solPath hB (.floor mask) x₀ hZ'.integrand t ω at hz'
  rw [c.push_eq_sub, c'.push_eq_sub, ← hz t, ← hz' t]
  simp only [continuousPatch, ite_eq_left hc, ite_eq_left hc']
  rw [hs t ht, hf (min t T) ((WithTop.coe_le_coe.mpr (min_le_left t T)).trans ht)]

end HSLipschitzCoeff.IsSolution
end
end MindFormal.GroupsWorld
