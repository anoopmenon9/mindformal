import MindFormal.Example.InspectionTiming.CreditCoefficients
import MindFormal.Example.InspectionTiming.Noise

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Credit experiments on their own noisy histories, including every return.
The trace displacement estimate keeps track of which content carries credit. -/
namespace MindFormal.InspectionTiming.Credit
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators NNReal
attribute [local instance] Classical.propDecidable

def allowance : ℝ := 1/10000000000000000
def valueBudget : ℝ := (42/100)*(1/100)+allowance

theorem noise_price :
    (∑ c ∈ Finset.univ.filter (fun c : Coord ↦ loadingBound c≠0),
      2*Real.exp (-(allowance^2/(2*loadingBound c^2*(1/100))))) =
        56*Real.exp (-5000000000) := by
  norm_num [loadingBound,allowance,tiny,tinyQ,Finset.sum_filter,Fintype.sum_sum_type]
  ring

theorem noise_price_positive : 0<1-56*Real.exp (-5000000000) := by
  have he := Real.add_one_le_exp (5000000000:ℝ)
  have h : 56*Real.exp (-(5000000000:ℝ))<1 := by
    rw [Real.exp_neg,mul_inv_lt_iff₀ (Real.exp_pos _)]
    linarith
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]
variable (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
  (success candidate : Bool) (ω : Ω)
local notation "E" => experiment B hB success candidate
local notation "G" => StateExperiment.supportHistory (experiment B hB success candidate) ω

theorem noise_event :
    ∃ good : Set Ω, MeasurableSet good ∧
      1-56*Real.exp (-5000000000)≤B.μ.real good ∧
      ∀ z∈good, (E).own.data.toPhysicalNoiseData.Good z ∧
        ∀ t : ℝ≥0, t≤1/100 → ∀ c,
          |((E).supportHistory z).driver t c|<allowance := by
  let := B.probability
  obtain ⟨good,hgm,_,hgood,hm,hn⟩ := (E).own_allowance_event (H := 1/100) (εu := 0)
    (by rfl) (fun _ ↦ allowance) loadingBound (fun _ ↦ by norm_num [allowance])
    univ MeasurableSet.univ (by change 1-0≤B.μ.real univ; simp)
  refine ⟨good,hgm,?_,fun z hz ↦ ⟨hgood z hz,?_⟩⟩
  · norm_num only [NNReal.coe_div,NNReal.coe_ofNat,NNReal.coe_one,zero_add] at hm
    rw [noise_price] at hm
    exact le_trans (sub_le_sub_left (min_le_right _ _) 1) hm
  · apply hn z hz (1/100) le_rfl
    exact Eventually.of_forall fun t _ c ↦ by
      change (∑ k, (mind.amplitude _ c k)^2)≤loadingBound c^2
      exact (loading_square _ c).le

theorem input_from_record (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (H : ℝ≥0) (t : ℝ) (ht : t∈Icc 0 (H:ℝ)) :
    (G).input t=received true (t,actionPast t (((G).toFinite H).coupledHistory false).val) := by
  rw [physicalGlobal_input_eq G H t ht]
  unfold PhysicalWorld.input
  rw [max_eq_left ht.1]
  change (if (E).own.data.toPhysicalNoiseData.Good ω then _ else 0)=_
  rw [ite_eq_left hω]
  rfl

theorem input_bounds (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    {t : ℝ} (ht : t∈Icc 0 (1/100)) :
    (∀ i,0≤(G).input t i ∧ (G).input t i≤5) ∧ 1≤(G).input t 3 := by
  rw [input_from_record B hB success candidate ω hω (1/100) t (by exact_mod_cast ht)]
  refine ⟨received_bounds true t _,?_⟩
  dsimp [received]
  split_ifs
  · norm_num [presentation]
  · unfold returnVector
    simp only [ite_true]
    split
    · rename_i j hj
      have := Nat.cast_nonneg (α := ℝ) j.val
      linarith
    · norm_num

theorem run_box (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (hnoise : ∀ t : ℝ≥0, t≤1/100 → ∀ c, |(G).driver t c|<allowance) :
    ∀ t∈Icc 0 (1/100), InCorridorBox (start success candidate).val 1 1 1 1 ((G).state t) ∧
      (∀ i b τ, |mindValue ((G).state t) i b τ|≤valueBudget) ∧
      (∀ i l, |mindTrace ((G).state t) i l-
        mindTrace (start success candidate).val i l|≤t) := by
  have hstart : (G).state 0=(start success candidate).val := physicalGlobal_state_zero G
  have hdata : (G).data=mind.drift := rfl
  let U : Set (Fin 4 → ℝ) := {u | ∀ i,0≤u i ∧ u i≤5}
  have hinput (t : ℝ) (ht : t∈Icc 0 (1/100)) : (G).input t∈U :=
    (input_bounds B hB success candidate ω hω ht).1
  have hξ (t : ℝ) (ht : t∈Icc 0 (1/100)) (c : Coord) :
      |(G).driver t.toNNReal c|≤allowance :=
    (hnoise t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (by exact_mod_cast ht.2)) c).le
  have hb := (G).box_closure (H := 1/100) (t1 := 1/100) (Ureg := U)
    (X := 1) (Xr := 1) (ρW := 1) (ρv := 1) (KW := 12*tiny) (Kv := 42/100)
    (ϖx := allowance) (ϖW := allowance) (ϖv := allowance) (lam := 1)
    le_rfl le_rfl
    (by rw [hstart]; exact (start_bounds success candidate).2)
    (by rw [hdata]; intro l; norm_num
      [mind,data,InspectionTiming.data,RationalMind.toInstance,EquationInstance.drift])
    (by have := tiny_pos; positivity) (by norm_num) hinput
    (by rw [hstart,hdata]; intro s hs u q _ hu hq i j; exact relation_drift_bound hs u q hu hq i j)
    (by rw [hstart,hdata]; intro s hs u q _ hu _ i b τ; exact value_drift_bound hs u q (hu 3) i b τ)
    (fun t ht i ↦ hξ t ht _) (fun t ht i j ↦ hξ t ht _)
    (fun t ht i b τ ↦ hξ t ht _)
    (by norm_num [tiny,tinyQ,allowance]) (by norm_num [allowance])
    (by
      rw [hstart,hdata]
      intro i
      have hx := (start_bounds success candidate).1 i
      have hg : mind.drift.activity.g=1/10 := by
        norm_num [mind,data,InspectionTiming.data,RationalMind.toInstance,EquationInstance.drift]
      rw [hg,max_eq_right (by linarith)]
      norm_num [allowance])
  intro t ht
  have hbt := hb t ht
  rw [hstart] at hbt
  refine ⟨hbt.1,fun i b τ ↦ ?_,fun i l ↦ ?_⟩
  · have hv := hbt.2.2.2.1 i b τ
    simp only [start_v,sub_zero] at hv
    dsimp [valueBudget]
    linarith [ht.2]
  · have hr := hbt.2.2.2.2 i l
    exact hr.trans (by simp)

end
end MindFormal.InspectionTiming.Credit
