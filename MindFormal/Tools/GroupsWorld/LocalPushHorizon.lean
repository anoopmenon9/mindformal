import MindFormal.Tools.GroupsWorld.PushHorizon
import MindFormal.Tools.GroupsWorld.LocalHorizon
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! The locally constructed regulator has the same stable cutoffs as the
state. Restriction of both objects preserves the original equation. -/

namespace MindFormal.GroupsWorld.HSLocalCoeff.Realization
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
open ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {c d : HSLocalCoeff ℱ I J} {S T : ℝ≥0} {mask : I → Bool}
  {x₀ : Ω → I → ℝ}

theorem Regulator.stable {r : c.Realization hB T (.floor mask) x₀}
    (L : r.Regulator) : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      ∀ t, L.path t ω = (r.solves n).regulator t ω := by
  have hf (n : ℕ) : ∀ᵐ ω ∂μ, ∀ t, r.cutoffs n t ω = r.cutoffs n (min t T) ω := by
    filter_upwards [(r.solves n).2.2.choose_spec] with ω hω t
    rw [hω t, hω (min t T)]
    exact (reflectPath_min (.floor mask) T _ t).symm
  filter_upwards [r.stable, L.identifies, ae_all_iff.mpr hf] with ω hs hi hfω
  filter_upwards [hs, eventually_lt_exitTime (r.continuous ω) T] with n hn ht
  have he : exitTime (r.cutoffs n) n ω = exitTime r.path n ω := by
    classical
    exact congrArg (fun p : ℝ≥0 → I → ℝ ↦
      if ∃ s, ((n : ℝ≥0) : ℝ) ≤ ‖p s‖ then
        ((sInf {s | ((n : ℝ≥0) : ℝ) ≤ ‖p s‖} : ℝ≥0) : WithTop ℝ≥0) else ⊤)
      (funext fun s ↦ (hn s).symm)
  have htop := exitTime_eq_top_of_frozen ((r.solves n).1 ω) (hfω n) (he ▸ ht)
  exact fun t ↦ hi n t (htop ▸ le_top)

theorem Regulator.eq_horizon
    {r : c.Realization hB T (.floor mask) x₀}
    {r' : d.Realization hB S (.floor mask) x₀}
    (L : r.Regulator) (L' : r'.Regulator)
    (hST : S ≤ T) (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hβ : ∀ z x, c.drift z x = d.drift z x)
    (ha : ∀ z x, c.amp z x = d.amp z x) :
    ∀ᵐ ω ∂μ, ∀ t, L.path (min t S) ω = L'.path t ω := by
  have hc (k : ℕ) : ∀ᵐ ω ∂μ, ∀ t,
      (r.solves k).regulator (min t S) ω = (r'.solves k).regulator t ω := by
    have hs : (d.truncate k).IsSolution (T := T) hB (.floor mask) x₀ (r.cutoffs k) :=
      (r.solves k).congr_coeff (.of_forall fun _ ↦ rfl) (fun z x ↦ hβ z (clampBox k x))
        (fun z x ↦ ha z (clampBox k x))
    filter_upwards [(r.solves k).regulator_congr_coeff hs
      (fun z x ↦ hβ z (clampBox k x)) (fun z x ↦ ha z (clampBox k x)),
      hs.regulator_eq_horizon (r'.solves k) hST hnull] with ω he hh t
    exact (he (min t S)).trans (hh t)
  filter_upwards [L.stable, L'.stable, ae_all_iff.mpr hc] with ω hs hs' hω
  obtain ⟨k, hk, hk'⟩ := (hs.and hs').exists
  intro t
  exact (hk _).trans ((hω k t).trans (hk' _).symm)

end
end MindFormal.GroupsWorld.HSLocalCoeff.Realization
