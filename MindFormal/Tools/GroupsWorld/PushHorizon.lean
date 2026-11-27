import MindFormal.Tools.GroupsWorld.PushTransfer
import MindFormal.Tools.GroupsWorld.HilbertHorizon
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Horizon restriction of the original Skorokhod regulator. Both the
state and its unreflected original integral are identified simultaneously. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
open ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {c d : HSLipschitzCoeff ℱ I J} {S T : ℝ≥0}
  {x₀ : Ω → I → ℝ} {mask : I → Bool} {Z W : ℝ≥0 → Ω → I → ℝ}

namespace HSLipschitzCoeff.IsSolution

theorem regulator_eq_horizon
    (hZ : c.IsSolution (T := T) hB (.floor mask) x₀ Z)
    (hW : c.IsSolution (T := S) hB (.floor mask) x₀ W)
    (hST : S ≤ T) (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∀ᵐ ω ∂μ, ∀ t, hZ.regulator (min t S) ω = hW.regulator t ω := by
  have hs := HSLipschitzCoeff.eq_horizon hZ hW hST hnull
  have hsp := ae_predMeasure_of_ae_all (T := S) hnull
    (P := fun z ↦ Z (min z.1 S) z.2 = W z.1 z.2) hs
  have hYX : hW.integrand =ᵐ[predMeasure ℱ μ S] hZ.integrand := by
    filter_upwards [hW.2.2.choose.coeFn_toLp,
      (ae_mono (predMeasure_mono hST)) hZ.2.2.choose.coeFn_toLp,
      hsp, ae_mem_pred_horizon (ℱ := ℱ) (μ := μ) S] with z hw hz he ht
    dsimp only [integrand]
    rw [hw, hz]
    simpa only [min_eq_left ht.1.2] using he.symm
  have hf := HSLipschitzCoeff.freePath_horizon (c := c) (hB := hB) hST x₀
    hZ.integrand hW.integrand hYX
  filter_upwards [hs, hf, hZ.2.2.choose_spec, hW.2.2.choose_spec,
    c.continuous_freePath hB x₀ hZ.integrand,
    c.continuous_freePath hB x₀ hW.integrand] with ω hs hf hz hw hc hd t
  change c.push hB mask x₀ hZ.integrand (min t S) ω =
    c.push hB mask x₀ hW.integrand t ω
  change ∀ t, Z t ω = c.solPath hB (.floor mask) x₀ hZ.integrand t ω at hz
  change ∀ t, W t ω = c.solPath hB (.floor mask) x₀ hW.integrand t ω at hw
  rw [c.push_eq_sub, c.push_eq_sub, ← hz (min t S), ← hw t]
  simp only [continuousPatch, ite_eq_left hc, ite_eq_left hd]
  rw [hs t, hf (min t S), min_eq_left (min_le_right t S),
    min_eq_left ((min_le_right t S).trans hST)]

theorem regulator_congr_coeff
    (hZ : c.IsSolution (T := T) hB (.floor mask) x₀ Z)
    (hW : d.IsSolution (T := T) hB (.floor mask) x₀ Z)
    (hβ : ∀ z x, c.drift z x = d.drift z x)
    (ha : ∀ z x, c.amp z x = d.amp z x) :
    ∀ᵐ ω ∂μ, ∀ t, hZ.regulator t ω = hW.regulator t ω := by
  have hτ : IsStoppingTime ℱ (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) := by
    intro t
    simp only [WithTop.not_top_le_coe, Set.ofPred_false, MeasurableSet.empty]
  have he := hZ.regulator_eq_of_coefficients hW hτ
    (.of_forall fun _ _ _ ↦ rfl) (.of_forall fun z _ ↦ ⟨hβ z _, ha z _⟩)
  filter_upwards [he] with ω he t using he t le_top

end HSLipschitzCoeff.IsSolution
end
end MindFormal.GroupsWorld
