import MindFormal.Chapters.Ch15.NativeTube
import MindFormal.Tools.ConstantIntegral
import MindFormal.Tools.ScalarExit.ContinuousGround
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators
open ItoFiltration Transactions
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- OC1.13 on the original own-noise experiment. The residual integrals are
identified with the actual driver minus the specified common Brownian loading;
no driver identity or independent-coordinate premise is supplied. -/
theorem residual_bracket_event (E : StateExperiment Ω N n T Λ J)
    {K : Type*} [Fintype K] (coord : K → CoordinateIndex (Fin N) n T Λ)
    (β : K → J → ℝ) (τ : Ω → WithTop ℝ≥0)
    (hτ : IsStoppingTime E.ground.filtration τ) {H : ℝ≥0} (hH : H ≤ E.horizon)
    (b V : K → ℝ) (hV : ∀ k, 0 ≤ V k) (hb : ∀ k, 0 ≤ b k)
    (hpos : ∀ k, V k ≠ 0 → 0 < b k)
    (cap : Set Ω) (hcapm : MeasurableSet cap) {ε : ℝ}
    (hcap : 1-ε ≤ E.ground.μ.real cap)
    (budget : ∀ ω ∈ cap, ∀ k, comparisonBracket E (coordinateRead (coord k))
      (fun j ↦ haveI := E.ground.probability; constRow E.horizon (β k j)) τ H ω ≤ ENNReal.ofReal (V k)) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ cap ∧
      1-min 1 (ε+∑ k,bracketPrice (b k) (V k)) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ≤ H, (t:WithTop ℝ≥0) ≤ τ ω → ∀ k,
          |(E.supportHistory ω).driver t (coord k)-
            ∑ j, β k j*BrownianFiltration.continuousSources E.ground.brownian ω j t| ≤ b k := by
  have := E.ground.probability
  let f := fun k j ↦ constRow (ℱ := E.ground.filtration) (μ := E.ground.μ) E.horizon (β k j)
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian := E.bridge.brownian
  have hid : ∀ᵐ ω ∂E.ground.μ, E.own.data.toPhysicalNoiseData.Good ω ∧
      ∀ k t, t ≤ E.horizon → itoVecCont E.ground.brownian E.horizon (f k) t ω =
        ∑ j, β k j*BrownianFiltration.continuousSources E.ground.brownian ω j t := by
    filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,
      ae_all_iff.mpr fun k ↦ itoVecCont_constRow hB E.horizon (β k),hB.continuousSources_eq]
      with ω hω hi hc
    refine ⟨hω,fun k t ht ↦ ?_⟩
    rw [hi k t,min_eq_left ht]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hc j t,← hc j 0,BrownianFiltration.continuousSources_zero,sub_zero]
  obtain ⟨good,hm,hgc,hgp,hmass⟩ := finite_certificate_event E.ground.μ cap hcapm hcap
    (fun k ↦ {ω | (∃ t ≤ H,b k < |comparisonInnovation E (coordinateRead (coord k)) (f k) τ t ω|) ∧
      comparisonBracket E (coordinateRead (coord k)) (f k) τ H ω ≤ ENNReal.ofReal (V k)})
    (fun k ↦ bracketPrice (b k) (V k))
    (fun k ↦ comparison_innovation_tail E (coordinateRead (coord k)) (f k) τ hτ hH
      (hV k) (hb k) (hpos k)) hid
  refine ⟨good,hm,hgc,hmass,fun ω hω ↦ ⟨(hgp ω hω).1.1,?_⟩⟩
  intro t ht htτ k
  have hsmall : |comparisonInnovation E (coordinateRead (coord k)) (f k) τ t ω| ≤ b k := by
    apply le_of_not_gt
    intro hn
    exact (hgp ω hω).2 k ⟨⟨t,ht,hn⟩,budget ω (hgc hω) k⟩
  unfold comparisonInnovation at hsmall
  rw [stopTime_of_le htτ,(hgp ω hω).1.2 k t (ht.trans hH)] at hsmall
  rw [StateExperiment.linearNoise,coordinate_read_sum] at hsmall
  rw [E.own_driver_eq (hgp ω hω).1.1]
  exact hsmall

end
end MindFormal.LeadConfidence
