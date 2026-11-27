import MindFormal.Tools.GroupsWorld.LocalPush
import MindFormal.Tools.GroupsWorld.LocalRealizationLocality
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Transfer of the actual regulator through state and receipt cutoffs.
Coefficient equality is required only in the original predictable measure. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {hB : BrownianFiltration μ ℱ B}
  {x₀ : Ω → I → ℝ} {mask : I → Bool}

theorem HSLipschitzCoeff.IsSolution.regulator_eq_of_coefficients
    {c d : HSLipschitzCoeff ℱ I J} {Z W : ℝ≥0 → Ω → I → ℝ}
    (hZ : c.IsSolution (T := T) hB (.floor mask) x₀ Z)
    (hW : d.IsSolution (T := T) hB (.floor mask) x₀ W)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hs : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → Z t ω = W t ω)
    (he : ∀ᵐ z ∂(predMeasure ℱ μ T), z ∈ stopSet τ →
      c.drift z (Z z.1 z.2) = d.drift z (W z.1 z.2) ∧
      c.amp z (Z z.1 z.2) = d.amp z (W z.1 z.2)) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
      hZ.regulator t ω = hW.regulator t ω := by
  have hcoeff : ∀ᵐ z ∂(predMeasure ℱ μ T), z ∈ stopSet τ →
      c.drift z (hZ.integrand z) = d.drift z (hW.integrand z) ∧
      c.amp z (hZ.integrand z) = d.amp z (hW.integrand z) := by
    filter_upwards [hZ.2.2.choose.coeFn_toLp, hW.2.2.choose.coeFn_toLp, he]
      with z hz hw heω ht
    dsimp only [HSLipschitzCoeff.IsSolution.integrand]
    rw [hz, hw]
    exact heω ht
  have hfree := HSLipschitzCoeff.freePath_eq_until hB hτ c d x₀
    hZ.integrand hW.integrand hcoeff
  filter_upwards [hfree, hs, hZ.2.2.choose_spec, hW.2.2.choose_spec,
    c.continuous_freePath hB x₀ hZ.integrand,
    d.continuous_freePath hB x₀ hW.integrand] with ω hf hs hz hw hc hd t ht
  change c.push hB mask x₀ hZ.integrand t ω = d.push hB mask x₀ hW.integrand t ω
  change ∀ t, Z t ω = c.solPath hB (.floor mask) x₀ hZ.integrand t ω at hz
  change ∀ t, W t ω = d.solPath hB (.floor mask) x₀ hW.integrand t ω at hw
  rw [c.push_eq_sub, d.push_eq_sub, ← hz t, ← hw t]
  simp only [continuousPatch, ite_eq_left hc, ite_eq_left hd]
  rw [hs t ht, hf (min t T) ((WithTop.coe_le_coe.mpr (min_le_left t T)).trans ht)]

namespace HSLocalCoeff.Realization
variable {c d : HSLocalCoeff ℱ I J}

set_option maxHeartbeats 1000000 in
-- Two independent state-cutoff witnesses are compared in the predictable measure.
theorem Regulator.eq_of_agree_until
    {r : c.Realization hB T (.floor mask) x₀} {r' : d.Realization hB T (.floor mask) x₀}
    (L : r.Regulator) (L' : r'.Regulator)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (he : ∀ᵐ z ∂(predMeasure ℱ μ T), z ∈ stopSet τ →
      c.drift z (r.path z.1 z.2) = d.drift z (r.path z.1 z.2) ∧
      c.amp z (r.path z.1 z.2) = d.amp z (r.path z.1 z.2)) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → L.path t ω = L'.path t ω := by
  have hs := r.eq_of_agree_until r' hτ hnull he
  let θ (n m : ℕ) (ω : Ω) := min (τ ω)
    (min (exitTime (r.cutoffs n) n ω) (exitTime (r'.cutoffs m) m ω))
  have hθ (n m : ℕ) : IsStoppingTime ℱ (θ n m) := hτ.min
    ((isStoppingTime_exitTime (r.solves n).2.1 (r.solves n).1 n).min
      (isStoppingTime_exitTime (r'.solves m).2.1 (r'.solves m).1 m))
  have hi := ae_predMeasure_of_ae_all (T := T) hnull
    (P := fun z ↦ ∀ n : ℕ, (z.1 : WithTop ℝ≥0) ≤ exitTime (r.cutoffs n) n z.2 →
      r.path z.1 z.2 = r.cutoffs n z.1 z.2) (by
        filter_upwards [r.identifies] with ω hω t n ht using hω n t ht)
  have hi' := ae_predMeasure_of_ae_all (T := T) hnull
    (P := fun z ↦ ∀ n : ℕ, (z.1 : WithTop ℝ≥0) ≤ exitTime (r'.cutoffs n) n z.2 →
      r'.path z.1 z.2 = r'.cutoffs n z.1 z.2) (by
        filter_upwards [r'.identifies] with ω hω t n ht using hω n t ht)
  have hsp := ae_predMeasure_of_ae_all (T := T) hnull
    (P := fun z ↦ z ∈ stopSet τ → r.path z.1 z.2 = r'.path z.1 z.2) hs
  have hp := ae_mem_pred_horizon (ℱ := ℱ) (μ := μ) T
  have hc (n m : ℕ) : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ θ n m ω →
      (r.solves n).regulator t ω = (r'.solves m).regulator t ω := by
    apply (r.solves n).regulator_eq_of_coefficients (r'.solves m) (hθ n m)
    · filter_upwards [r.identifies, r'.identifies, hs] with ω hx hy hsω t ht
      have hn := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hm := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [← hx n t hn, ← hy m t hm]
      exact hsω t (ht.trans (min_le_left _ _))
    · filter_upwards [he, hi, hi', hsp, hp] with z heω hiω hiω' hsω hpω ht
      change (z.1 : WithTop ℝ≥0) ≤ min (τ z.2)
        (min (exitTime (r.cutoffs n) n z.2) (exitTime (r'.cutoffs m) m z.2)) at ht
      have hn := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hm := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hτz := ht.trans (min_le_left _ _)
      have h1 := c.truncate_eq (norm_le_of_le_exitTime ((r.solves n).1 z.2) hpω.1.1 hn) z
      have h2 := d.truncate_eq (norm_le_of_le_exitTime ((r'.solves m).1 z.2) hpω.1.1 hm) z
      rw [h1.1, h2.1, h1.2, h2.2, ← hiω n hn, ← hiω' m hm, ← hsω hτz]
      exact heω hτz
  filter_upwards [L.identifies, L'.identifies, ae_all_iff.mpr fun n ↦ ae_all_iff.mpr (hc n),
    r.stable, r'.stable] with ω hL hL' hcω hs hs'
  intro t ht
  obtain ⟨k, hk, hexit⟩ := (hs.and
    (eventually_lt_exitTime (r.continuous ω) t)).exists
  have heqn : exitTime (r.cutoffs k) k ω = exitTime r.path k ω := by
    classical
    exact congrArg (fun p : ℝ≥0 → I → ℝ ↦
      if ∃ s, ((k : ℝ≥0) : ℝ) ≤ ‖p s‖ then
        ((sInf {s | ((k : ℝ≥0) : ℝ) ≤ ‖p s‖} : ℝ≥0) : WithTop ℝ≥0) else ⊤)
      (funext fun s ↦ (hk s).symm)
  obtain ⟨l, hl, hexit'⟩ := (hs'.and
    (eventually_lt_exitTime (r'.continuous ω) t)).exists
  have hexitR : (t : WithTop ℝ≥0) ≤ exitTime (r.cutoffs k) k ω := by
    rw [heqn]; exact hexit.le
  have heql : exitTime (r'.cutoffs l) l ω = exitTime r'.path l ω := by
    classical
    exact congrArg (fun p : ℝ≥0 → I → ℝ ↦
      if ∃ s, ((l : ℝ≥0) : ℝ) ≤ ‖p s‖ then
        ((sInf {s | ((l : ℝ≥0) : ℝ) ≤ ‖p s‖} : ℝ≥0) : WithTop ℝ≥0) else ⊤)
      (funext fun s ↦ (hl s).symm)
  have hexitL : (t : WithTop ℝ≥0) ≤ exitTime (r'.cutoffs l) l ω := by
    rw [heql]; exact hexit'.le
  rw [hL k t hexitR, hL' l t hexitL]
  exact hcω k l t (le_min ht (le_min hexitR hexitL))

end HSLocalCoeff.Realization
end
end MindFormal.GroupsWorld
