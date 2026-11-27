import MindFormal.Tools.GroupsWorld.LocalRealization
import MindFormal.Tools.GroupsWorld.SolutionPush
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! The nonlinear local equation retains its original minimal floor push.
The push is pasted using proved stopped integral locality, together with
the same state exits used in the nonexplosion construction. -/

namespace MindFormal.GroupsWorld.HSLocalCoeff
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {hB : BrownianFiltration μ ℱ B}
  {c : HSLocalCoeff ℱ I J} {x₀ : Ω → I → ℝ} {mask : I → Bool}

namespace Realization

structure Regulator (r : c.Realization hB T (.floor mask) x₀) where
  path : ℝ≥0 → Ω → I → ℝ
  adapted : StronglyAdapted ℱ path
  continuous : ∀ ω, Continuous fun t ↦ path t ω
  identifies : ∀ᵐ ω ∂μ, ∀ n (t : ℝ≥0),
    (t : WithTop ℝ≥0) ≤ exitTime (r.cutoffs n) n ω →
      path t ω = (r.solves n).regulator t ω

theorem exists_regulator (r : c.Realization hB T (.floor mask) x₀)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) : Nonempty r.Regulator := by
  have hc (n m : ℕ) (hnm : n ≤ m) : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ exitTime (r.cutoffs n) n ω →
      (r.solves n).regulator t ω = (r.solves m).regulator t ω := by
    apply (r.solves n).regulator_eq_until (r.solves m)
      (isStoppingTime_exitTime (r.solves n).2.1 (r.solves n).1 n) hnull
    exact .of_forall fun ω s hs0 hs ↦ c.truncate_agree (by exact_mod_cast hnm)
      (norm_le_of_le_exitTime ((r.solves n).1 ω) hs0 hs) (s, ω)
  have hf (n : ℕ) : ∀ᵐ ω ∂μ, ∀ t, r.cutoffs n t ω = r.cutoffs n (min t T) ω := by
    filter_upwards [(r.solves n).2.2.choose_spec] with ω hω t
    rw [hω t, hω (min t T)]
    exact (reflectPath_min (.floor mask) T _ t).symm
  have hcover : ∀ᵐ ω ∂μ, ∀ H : ℝ≥0, ∃ n : ℕ,
      (H : WithTop ℝ≥0) < exitTime (r.cutoffs n) n ω := by
    filter_upwards [r.coverage, ae_all_iff.mpr hf] with ω ⟨n, hn⟩ hfω H
    refine ⟨n, ?_⟩
    rw [exitTime_eq_top_of_frozen ((r.solves n).1 ω) (hfω n) hn]
    exact WithTop.coe_lt_top H
  obtain ⟨L, ha, hct, hi⟩ := exists_continuous_state_pasting hnull
    (fun n ↦ (r.solves n).regulator) (fun n ↦ exitTime (r.cutoffs n) n)
    (fun n ↦ (r.solves n).regulator_adapted hnull hx₀)
    (fun n ↦ .of_forall (r.solves n).regulator_continuous) hcover hc
  exact ⟨⟨L, ha, hct, hi⟩⟩

theorem Regulator.same_as_cutoff {r : c.Realization hB T (.floor mask) x₀}
    (L : r.Regulator) : ∀ᵐ ω ∂μ, ∃ n : ℕ,
      (∀ t, r.path t ω = r.cutoffs n t ω) ∧
      (∀ t, L.path t ω = (r.solves n).regulator t ω) := by
  have hf (n : ℕ) : ∀ᵐ ω ∂μ, ∀ t, r.cutoffs n t ω = r.cutoffs n (min t T) ω := by
    filter_upwards [(r.solves n).2.2.choose_spec] with ω hω t
    rw [hω t, hω (min t T)]
    exact (reflectPath_min (.floor mask) T _ t).symm
  filter_upwards [r.coverage, r.identifies, L.identifies, ae_all_iff.mpr hf]
    with ω ⟨n, hn⟩ hx hL hfω
  have he := exitTime_eq_top_of_frozen ((r.solves n).1 ω) (hfω n) hn
  exact ⟨n, fun t ↦ hx n t (he ▸ le_top), fun t ↦ hL n t (he ▸ le_top)⟩

theorem Regulator.monotone {r : c.Realization hB T (.floor mask) x₀}
    (L : r.Regulator) : ∀ᵐ ω ∂μ, ∀ i, Monotone fun t ↦ L.path t ω i := by
  filter_upwards [L.same_as_cutoff] with ω ⟨n, _, hL⟩ i s t hst
  change L.path s ω i ≤ L.path t ω i
  rw [hL s, hL t]
  exact (r.solves n).regulator_monotone ω i hst

theorem Regulator.boundedVariation {r : c.Realization hB T (.floor mask) x₀}
    (L : r.Regulator) : ∀ᵐ ω ∂μ, ∀ i H,
      BoundedVariationOn (fun t ↦ L.path t ω i) (Icc 0 H) := by
  filter_upwards [L.same_as_cutoff] with ω ⟨n, _, hL⟩ i H
  have he : (fun t ↦ L.path t ω i) = fun t ↦ (r.solves n).regulator t ω i :=
    funext fun t ↦ congrFun (hL t) i
  rw [he]
  exact (r.solves n).regulator_boundedVariation ω i H

end Realization
end
end MindFormal.GroupsWorld.HSLocalCoeff
