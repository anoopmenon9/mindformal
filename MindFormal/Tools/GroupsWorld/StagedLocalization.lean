import MindFormal.Tools.GroupsWorld.LocalRealization
import MindFormal.Tools.ReflectedProcess
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Two-stage nonexplosion on the original common Brownian ground.
First construct the equation after capping the base coordinates; then
remove those caps using bounds independent of the learned coordinates. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω I K J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Fintype K]
  [Countable J] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

namespace HSLocalCoeff

set_option maxHeartbeats 1200000 in
-- The stopped comparison expands both coefficient truncations and the full path system.
theorem exists_realization_of_staged_growth
    (c : HSLocalCoeff ℱ I J) (hB : BrownianFiltration μ ℱ B)
    (e : K → I) (mask : I → Bool) {T : ℝ≥0} {x₀ : Ω → I → ℝ}
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ)
    (caps : ℕ → HSLocalCoeff ℱ I J)
    (hmatch : ∀ (R : ℕ) z x, ‖stateSelect e x‖ ≤ R →
      (caps R).drift z x = c.drift z x ∧ (caps R).amp z x = c.amp z x)
    (hgrowth : ∀ R, ∃ L : ℝ≥0,
      (∀ z x, ‖(caps R).drift z x‖ ≤ L * (1 + ‖x‖)) ∧
      (∀ z x, ‖(caps R).amp z x‖ ≤ L * (1 + ‖x‖)))
    {K₀ : ℝ≥0}
    (hb : ∀ R z x, ‖stateSelect e ((caps R).drift z x)‖ ≤
      K₀ * (1 + ‖stateSelect e x‖))
    (ha : ∀ R z x, ‖loadingSelect e ((caps R).amp z x)‖ ≤
      K₀ * (1 + ‖stateSelect e x‖)) :
    Nonempty (c.Realization hB T (.floor mask) x₀) := by
  classical
  have hcap : ∀ R, Nonempty ((caps R).Realization hB T (.floor mask) x₀) := by
    intro R
    obtain ⟨L, hLβ, hLa⟩ := hgrowth R
    exact (caps R).exists_realization_of_growth hB (.floor mask) hnull hx₀ hx₀2 hLβ hLa
  let Q : (R : ℕ) → (caps R).Realization hB T (.floor mask) x₀ :=
    fun R ↦ Classical.choice (hcap R)
  obtain ⟨Z, hZ, _, hcons, _⟩ := c.exists_cutoff_system hB (.floor mask) hnull hx₀ hx₀2
  have hRstop : ∀ R m : ℕ, IsStoppingTime ℱ
      (exitTime (fun t ω ↦ stateSelect e ((Q R).cutoffs m t ω)) R) := by
    intro R m
    exact isStoppingTime_exitTime
      (fun t ↦ (stateSelect e).continuous.comp_stronglyMeasurable (((Q R).solves m).2.1 t))
      (fun ω ↦ (stateSelect e).continuous.comp (((Q R).solves m).1 ω)) R
  let τ : ℕ → ℕ → Ω → WithTop ℝ≥0 := fun R m ω ↦
    min (exitTime (fun t ω ↦ stateSelect e ((Q R).cutoffs m t ω)) R ω)
      (exitTime ((Q R).cutoffs m) m ω)
  have hτ : ∀ R m, IsStoppingTime ℱ (τ R m) := fun R m ↦
    (hRstop R m).min (isStoppingTime_exitTime ((Q R).solves m).2.1 ((Q R).solves m).1 m)
  have hcomp : ∀ R m : ℕ, ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ τ R m ω → (Q R).cutoffs m t ω = Z m t ω := by
    intro R m
    apply HSLipschitzCoeff.eq_of_agree_until hB (hτ R m) hnull (.floor mask)
      ((caps R).truncate m) (c.truncate m) ((Q R).solves m) (hZ m)
    exact .of_forall fun ω s hs0 hs ↦ by
      have hbase : ‖stateSelect e ((Q R).cutoffs m s ω)‖ ≤ R :=
        norm_le_of_le_exitTime
          (Z := fun t ω ↦ stateSelect e ((Q R).cutoffs m t ω))
          ((stateSelect e).continuous.comp (((Q R).solves m).1 ω)) hs0
          (hs.trans (min_le_left _ _))
      have hfull : ‖(Q R).cutoffs m s ω‖ ≤ m :=
        norm_le_of_le_exitTime (((Q R).solves m).1 ω) hs0 (hs.trans (min_le_right _ _))
      have h1 := (caps R).truncate_eq (R := (m : ℝ≥0))
        (x := (Q R).cutoffs m s ω) hfull (s, ω)
      have h2 := c.truncate_eq (R := (m : ℝ≥0))
        (x := (Q R).cutoffs m s ω) hfull (s, ω)
      have h3 := hmatch R (s, ω) ((Q R).cutoffs m s ω) hbase
      exact ⟨h1.1.trans (h3.1.trans h2.1.symm), h1.2.trans (h3.2.trans h2.2.symm)⟩
  have hbasecover : ∀ᵐ ω ∂μ, ∃ R : ℕ,
      (T : WithTop ℝ≥0) < exitTime (fun t ω ↦ stateSelect e ((Q R).path t ω)) R ω := by
    have hzero : μ (⋂ R : ℕ,
        {ω | exitTime (fun t ω ↦ stateSelect e ((Q R).path t ω)) R ω ≤ T}) = 0 := by
      apply measure_iInter_zero_of_sq_bound _
        (floorMomentBound_lt_top (T := T) (K₀ := K₀)
          (hx₀2.continuousLinearMap_comp (stateSelect e)))
      intro R
      exact (exitTime_sq_measure_le
        (fun t ↦ (stateSelect e).continuous.comp_stronglyMeasurable ((Q R).adapted t))
        (fun ω ↦ (stateSelect e).continuous.comp ((Q R).continuous ω)) T R).trans
          ((Q R).projected_moment_bound e hx₀ hx₀2 (hb R) (ha R))
    rw [ae_iff]
    apply measure_mono_null _ hzero
    intro ω hω
    simp only [mem_ofPred_eq, not_exists, not_lt] at hω
    exact mem_iInter.mpr hω
  have hcover : ∀ᵐ ω ∂μ, ∃ m : ℕ, (T : WithTop ℝ≥0) < exitTime (Z m) m ω := by
    filter_upwards [hbasecover, ae_all_iff.mpr fun R ↦ (Q R).stable,
      ae_all_iff.mpr fun R ↦ ae_all_iff.mpr (hcomp R)] with ω ⟨R, hR⟩ hstable hcompω
    obtain ⟨m, hm, hexit⟩ := ((hstable R).and
      (eventually_lt_exitTime ((Q R).continuous ω) T)).exists
    have hτT : (T : WithTop ℝ≥0) < τ R m ω := by
      change _ < min _ _
      rw [show exitTime (fun t ω ↦ stateSelect e ((Q R).cutoffs m t ω)) R ω =
          exitTime (fun t ω ↦ stateSelect e ((Q R).path t ω)) R ω from by
            simp only [exitTime, ← hm],
        show exitTime ((Q R).cutoffs m) m ω = exitTime (Q R).path m ω from by
          simp only [exitTime, ← hm]]
      exact lt_min hR hexit
    refine ⟨m, not_le.mp fun hbad ↦ ?_⟩
    obtain ⟨s, hs, hnorm⟩ := (exitTime_le_iff ((hZ m).1 ω) T).mp hbad
    have he := hcompω R m s ((WithTop.coe_le_coe.mpr hs).trans hτT.le)
    have hlt := norm_lt_of_lt_exitTime ((Q R).continuous ω)
      ((WithTop.coe_le_coe.mpr hs).trans_lt hexit)
    rw [← he, ← hm s] at hnorm
    exact (not_le.mpr hlt) hnorm
  exact c.realization_of_cutoff_coverage hB (.floor mask) hnull Z hZ hcons hcover

end HSLocalCoeff
end
end MindFormal.GroupsWorld
