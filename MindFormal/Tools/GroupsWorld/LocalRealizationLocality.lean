import MindFormal.Tools.GroupsWorld.LocalProperties
import MindFormal.Tools.ReflectedProcess
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Stopped locality for the constructed local original-row equations.
Coefficient agreement is only almost everywhere for the integrand measure,
as required for raw progressive inputs and their predictable versions. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
open ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {c d : HSLocalCoeff ℱ I J} {T : ℝ≥0} {reflect : PathReflection I}
  {x₀ : Ω → I → ℝ}

namespace HSLocalCoeff.Realization

set_option maxHeartbeats 1000000 in
-- Both cutoff systems and their stopped coefficient identities enter the comparison.
theorem eq_of_agree_until (r : c.Realization hB T reflect x₀)
    (r' : d.Realization hB T reflect x₀)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hagree : ∀ᵐ z ∂(predMeasure ℱ μ T), z ∈ stopSet τ →
      c.drift z (r.path z.1 z.2) = d.drift z (r.path z.1 z.2) ∧
      c.amp z (r.path z.1 z.2) = d.amp z (r.path z.1 z.2)) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → r.path t ω = r'.path t ω := by
  let θ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (τ ω) (exitTime (r.cutoffs n) n ω)
  have hθ : ∀ n, IsStoppingTime ℱ (θ n) := fun n ↦
    hτ.min (isStoppingTime_exitTime (r.solves n).2.1 (r.solves n).1 n)
  have hcomp : ∀ n, ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ θ n ω →
      r.cutoffs n t ω = r'.cutoffs n t ω := by
    intro n
    apply HSLipschitzCoeff.eq_of_agree_cut hB (measurableSet_stopSet (hθ n))
      reflect (c.truncate n) (d.truncate n)
      ((r.solves n).isSolutionUntil hB (θ n)) ((r'.solves n).isSolutionUntil hB (θ n))
    · intro X X'
      filter_upwards [HSLipschitzCoeff.freePath_stopTime_sub hB (hθ n)
        (c.truncate n) (d.truncate n) x₀ X X'] with ω hω s hs
      have h := hω s
      rwa [stopTime_of_le hs] at h
    · have hid : ∀ᵐ z ∂(predMeasure ℱ μ T), z ∈ stopSet (θ n) →
          r.path z.1 z.2 = r.cutoffs n z.1 z.2 :=
        ae_predMeasure_of_ae_all hnull (by
          filter_upwards [r.identifies] with ω hω s hs
          exact hω n s (hs.trans (min_le_right _ _)))
      have hnorm : ∀ᵐ z ∂(predMeasure ℱ μ T), 0 < z.1 → z ∈ stopSet (θ n) →
          ‖r.cutoffs n z.1 z.2‖ ≤ (n : ℝ≥0) :=
        .of_forall fun z hs0 hs ↦ norm_le_of_le_exitTime ((r.solves n).1 z.2) hs0
          (hs.trans (min_le_right _ _))
      have hpos : ∀ᵐ z ∂(predMeasure ℱ μ T), 0 < z.1 := by
        have hsupp : ∀ᵐ z ∂(predMeasure ℱ μ T),
            z ∈ Ioc 0 T ×ˢ (univ : Set Ω) := by
          rw [predMeasure_eq_restrict]
          exact ae_restrict_mem
            (measurableSet_predictable_Ioc_prod (𝓕 := ℱ) 0 T MeasurableSet.univ)
        filter_upwards [hsupp] with z hz using hz.1.1
      filter_upwards [hagree, hid, hnorm, hpos] with z ha hi hn hp hz
      have hzτ : (z.1 : WithTop ℝ≥0) ≤ τ z.2 :=
        (hz : (z.1 : WithTop ℝ≥0) ≤ min (τ z.2)
          (exitTime (r.cutoffs n) n z.2)).trans (min_le_left _ _)
      have he := ha hzτ
      rw [hi hz] at he
      have h1 := c.truncate_eq (R := (n : ℝ≥0)) (hn hp hz) z
      have h2 := d.truncate_eq (R := (n : ℝ≥0)) (hn hp hz) z
      exact ⟨h1.1.trans (he.1.trans h2.1.symm), h1.2.trans (he.2.trans h2.2.symm)⟩
  filter_upwards [r.stable, r'.stable, ae_all_iff.mpr hcomp, r.frozen, r'.frozen]
    with ω hs hs' hc hf hf'
  obtain ⟨n, ⟨hn, hn'⟩, hexit⟩ := ((hs.and hs').and
    (eventually_lt_exitTime (r.continuous ω) T)).exists
  intro t ht
  have hτn : (min t T : WithTop ℝ≥0) ≤ θ n ω := by
    change _ ≤ min _ _
    refine le_min ((WithTop.coe_le_coe.mpr (min_le_left t T)).trans ht) ?_
    have hxeq : exitTime (r.cutoffs n) n ω = exitTime r.path n ω := by
      classical
      exact congrArg (fun p : ℝ≥0 → I → ℝ ↦
        if ∃ s, ((n : ℝ≥0) : ℝ) ≤ ‖p s‖ then
          ((sInf {s | ((n : ℝ≥0) : ℝ) ≤ ‖p s‖} : ℝ≥0) : WithTop ℝ≥0) else ⊤)
        (funext fun s ↦ (hn s).symm)
    rw [hxeq]
    exact (WithTop.coe_le_coe.mpr (min_le_right t T)).trans hexit.le
  have he := hc n (min t T) hτn
  calc
    r.path t ω = r.path (min t T) ω := (hf t).symm
    _ = r.cutoffs n (min t T) ω := hn _
    _ = r'.cutoffs n (min t T) ω := he
    _ = r'.path (min t T) ω := (hn' _).symm
    _ = r'.path t ω := hf' t

end HSLocalCoeff.Realization
end
end MindFormal.GroupsWorld
