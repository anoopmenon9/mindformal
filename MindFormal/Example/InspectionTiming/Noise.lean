import MindFormal.Example.InspectionTiming.Streams

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! SF1.18's exact 28-coordinate noise bill, on the original own-noise run. -/
namespace MindFormal.InspectionTiming
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators NNReal

/-- The common scalar innovation excursion allowance in paragraph 8. -/
def allowance : ℝ := 1/1000000

theorem noise_price :
    (∑ c ∈ Finset.univ.filter (fun c : Coord ↦ loadingBound c ≠ 0),
      2*Real.exp (-(allowance^2/(2*loadingBound c^2*2)))) = 56*Real.exp (-2500) := by
  norm_num [loadingBound,allowance,epsilon,Finset.sum_filter,Fintype.sum_sum_type]
  ring

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The complete state retains all 28 independent positive innovations.
The given completed Brownian ground is primitive data. No actual path,
stream event, focus mode or native winner is assumed in this conclusion. -/
theorem noise_event (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (sequential : Bool) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1-56*Real.exp (-2500) ≤ G.μ.real good ∧
      ∀ z ∈ good,
        (experiment G hG sequential).own.data.toPhysicalNoiseData.Good z ∧
        ∀ t : ℝ≥0, t ≤ 2 → ∀ c,
          |((experiment G hG sequential).supportHistory z).driver t c| < allowance := by
  let E := experiment G hG sequential
  let := G.probability
  obtain ⟨good,hgm,_,hgood,hm,hn⟩ := E.own_allowance_event (H := 2) (εu := 0)
    (by rfl) (fun _ ↦ allowance) loadingBound (fun _ ↦ by norm_num [allowance])
    univ MeasurableSet.univ (by change 1-0 ≤ G.μ.real univ; simp)
  refine ⟨good,hgm,?_,fun z hz ↦ ⟨hgood z hz,?_⟩⟩
  · norm_num only [NNReal.coe_ofNat,zero_add] at hm
    rw [noise_price] at hm
    exact le_trans (sub_le_sub_left (min_le_right _ _) 1) hm
  · apply hn z hz 2 le_rfl
    exact Eventually.of_forall fun t _ c ↦ by
      change (∑ k, (mind.amplitude _ c k)^2) ≤ loadingBound c^2
      exact (loading_square _ c).le

end
end MindFormal.InspectionTiming
