import MindFormal.Tools.GroupsWorld.DeterministicCoordinate
import MindFormal.Tools.GroupsWorld.LocalProperties
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Deterministic coordinates of the local original-row construction.
The state cutoffs disappear on each continuous finite-horizon path. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {c : HSLocalCoeff ℱ I J} {T : ℝ≥0} {mask : I → Bool} {x₀ : Ω → I → ℝ}

namespace HSLocalCoeff.Realization

theorem deterministic_coordinate (r : c.Realization hB T (.floor mask) x₀)
    (i : I) (hi : mask i = false) (F : (I → ℝ) → ℝ)
    (hβ : ∀ z x, c.drift z x i = F x)
    (ha : ∀ z x j, c.amp z x i j = 0) :
    ∀ᵐ ω ∂μ, ∀ t, r.path t ω i = x₀ ω i +
      ∫ s in Ioc 0 (min t T), F (r.path s ω) ∂timeMeasure := by
  have he (k : ℕ) := (r.solves k).deterministic_coordinate i hi
    (fun x ↦ F (clampBox k x)) (fun z x ↦ hβ z (clampBox k x))
    (fun z x j ↦ ha z (clampBox k x) j)
  filter_upwards [r.stable, ae_all_iff.mpr he] with ω hs heω t
  have hb := eventually_lt_exitTime (r.continuous ω) T
  obtain ⟨k, hk, hTk⟩ := (hs.and hb).exists
  rw [hk t, heω k t]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hst
  change F (clampBox k (r.cutoffs k s ω)) = F (r.path s ω)
  rw [← hk s]
  exact congrArg F (clampBox_of_mem (mem_closedBall_zero_iff.mpr
    (norm_lt_of_lt_exitTime (r.continuous ω)
      ((WithTop.coe_le_coe.mpr (hst.2.trans (min_le_right t T))).trans_lt hTk)).le))

end HSLocalCoeff.Realization
end
end MindFormal.GroupsWorld
