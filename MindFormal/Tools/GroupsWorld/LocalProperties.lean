import MindFormal.Tools.GroupsWorld.LocalRealization
import MindFormal.Tools.GroupsWorld.FloorPaths
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Properties of the constructed local realization, transferred from
its eventually identical cutoff solutions on the original ground. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
open ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {c : HSLocalCoeff ℱ I J} {T : ℝ≥0} {reflect : PathReflection I}
  {x₀ : Ω → I → ℝ}

namespace HSLocalCoeff.Realization

theorem transfer (r : c.Realization hB T reflect x₀)
    (P : (ℝ≥0 → I → ℝ) → Prop)
    (hP : ∀ n, ∀ᵐ ω ∂μ, P (fun t ↦ r.cutoffs n t ω)) :
    ∀ᵐ ω ∂μ, P (fun t ↦ r.path t ω) := by
  filter_upwards [r.stable, ae_all_iff.mpr hP] with ω hs hp
  obtain ⟨n, hn⟩ := hs.exists
  have he : (fun t ↦ r.path t ω) = fun t ↦ r.cutoffs n t ω := funext hn
  rw [he]
  exact hp n

theorem frozen (r : c.Realization hB T reflect x₀) :
    ∀ᵐ ω ∂μ, ∀ t, r.path (min t T) ω = r.path t ω := by
  apply r.transfer (fun p ↦ ∀ t, p (min t T) = p t)
  intro n
  obtain ⟨_, _, hm, heq⟩ := r.solves n
  filter_upwards [heq] with ω hω t
  rw [hω, hω]
  exact reflectPath_min _ _ _ _

theorem floor_nonneg {mask : I → Bool} (r : c.Realization hB T (.floor mask) x₀) :
    ∀ᵐ ω ∂μ, ∀ t i, mask i = true → 0 ≤ r.path t ω i := by
  apply r.transfer (fun p ↦ ∀ t i, mask i = true → 0 ≤ p t i)
  intro n
  obtain ⟨_, _, hm, heq⟩ := r.solves n
  filter_upwards [heq] with ω hω t i hi
  rw [hω]
  change 0 ≤ reflectPath (.floor mask) T
    (fun s ↦ (c.truncate n).freePath hB x₀ (hm.toLp _) s ω) t i
  by_cases hp : Continuous (fun s ↦ (c.truncate n).freePath hB x₀ (hm.toLp _) s ω)
  · exact reflectPath_floor_nonneg T mask hp hi t
  · simp only [reflectPath, dite_eq_right hp, Pi.zero_apply]
    exact le_rfl

theorem unique (r r' : c.Realization hB T reflect x₀)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∀ᵐ ω ∂μ, ∀ t, r.path t ω = r'.path t ω := by
  have hcuts : ∀ n, ∀ᵐ ω ∂μ, ∀ t, r.cutoffs n t ω = r'.cutoffs n t ω := by
    intro n
    have htop : IsStoppingTime ℱ (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) := by
      intro t
      simp only [WithTop.not_top_le_coe, Set.ofPred_false, MeasurableSet.empty]
    have he := HSLipschitzCoeff.eq_of_agree_until hB htop
      hnull reflect (c.truncate n) (c.truncate n) (r.solves n) (r'.solves n)
      (.of_forall fun _ _ _ _ ↦ ⟨rfl, rfl⟩)
    filter_upwards [he] with ω hω t using hω t le_top
  filter_upwards [r.stable, r'.stable, ae_all_iff.mpr hcuts] with ω hs hs' hcω
  obtain ⟨n, hn, hn'⟩ := (hs.and hs').exists
  intro t
  exact (hn t).trans ((hcω n t).trans (hn' t).symm)

end HSLocalCoeff.Realization
end
end MindFormal.GroupsWorld
