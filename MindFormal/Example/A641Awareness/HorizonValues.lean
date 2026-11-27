import MindFormal.Example.A641Awareness.ParameterPrefix
import MindFormal.Run.A641Awareness.ValueDifference
import MindFormal.Tools.A641Awareness.DerivativeOrder

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness.ParameterFamily
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]

def withHorizon (P : Parameters) (τ : ℝ) (hτ : 0< τ) : Parameters :=
  {P with horizon:=τ,horizon_pos:=hτ}

def preparedValues (κ : ℝ) : Fin 2 → ℝ := ![κ,-4]

theorem horizon_value_derivative (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (κ : ℝ) (hκ : -2 ≤ κ) :
    ∀ᵐ ω ∂G.μ,HasDerivWithinAt
      (fun t ↦
        mindValue ((global (withHorizon P 2 (by norm_num)) G hG 2 2 0 (preparedValues κ) ω).state t) 0 0 ()-
        mindValue ((global (withHorizon P 1 (by norm_num)) G hG 2 2 0 (preparedValues κ) ω).state t) 0 0 ())
      ((2/9:ℝ)*κ) (Ici 0) 0 := by
  let P₁ := withHorizon P 1 (by norm_num)
  let P₂ := withHorizon P 2 (by norm_num)
  let v := preparedValues κ
  have hv : 0 ≤ v 0-v 1/2 := by dsimp [v,preparedValues];norm_num;linarith
  filter_upwards [ae_fields P₁ G hG 2 2 0 v,ae_fields P₂ G hG 2 2 0 v] with ω h₁ h₂
  let R := global P₂ G hG 2 2 0 v ω
  let S := global P₁ G hG 2 2 0 v ω
  have hdriver (t : ℝ≥0) :
      R.driver t (.inr (.inr (.inl (0,0,()))))=S.driver t (.inr (.inr (.inl (0,0,())))) := by
    rw [h₂.1,h₁.1]
    rfl
  have hd := native_value_difference_derivative R S 0 0 () (fun _ ↦ 2)
    (by intro i;norm_num) (H:=1) (by norm_num)
    (fun t ht ↦ first_return P₂ G hG 2 2 0 v hv ω h₂.2 ht)
    (fun t ht ↦ first_return P₁ G hG 2 2 0 v hv ω h₁.2 ht)
    (by rw [global_start,global_start]) hdriver
  dsimp only [R,S] at hd
  rw [global_drift,global_drift,global_start,global_start] at hd
  convert hd using 1
  norm_num [mind,withHorizon,EquationInstance.drift,assembledDrift,
    assembledResidual,assembledPresenceRate,mindActivity,mindTrace,mindValue,start,
    UnconfinedLearning.mind,P₁,P₂,v,preparedValues]
  change (2/9:ℝ)*κ=(2/3:ℝ)*(2+ -(1/3*κ))-(2/3:ℝ)*(2+ -(2/3*κ))
  ring

theorem horizon_value_both_directions (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    (∃ n : ℕ,0< G.μ {ω |
      mindValue ((global (withHorizon P 1 (by norm_num)) G hG 2 2 0 (preparedValues 1) ω).state (1/((n:ℝ)+1))) 0 0 ()<
      mindValue ((global (withHorizon P 2 (by norm_num)) G hG 2 2 0 (preparedValues 1) ω).state (1/((n:ℝ)+1))) 0 0 ()}) ∧
    (∃ n : ℕ,0< G.μ {ω |
      mindValue ((global (withHorizon P 2 (by norm_num)) G hG 2 2 0 (preparedValues (-1)) ω).state (1/((n:ℝ)+1))) 0 0 ()<
      mindValue ((global (withHorizon P 1 (by norm_num)) G hG 2 2 0 (preparedValues (-1)) ω).state (1/((n:ℝ)+1))) 0 0 ()}) := by
  let : IsProbabilityMeasure G.μ := G.probability
  constructor
  · have he : ∀ᵐ ω ∂G.μ,∃ δ : ℝ,0< δ ∧ ∀ t ∈ Ioo 0 δ,
        0< mindValue ((global (withHorizon P 2 (by norm_num)) G hG 2 2 0 (preparedValues 1) ω).state t) 0 0 ()-
          mindValue ((global (withHorizon P 1 (by norm_num)) G hG 2 2 0 (preparedValues 1) ω).state t) 0 0 () := by
      filter_upwards [horizon_value_derivative P G hG 1 (by norm_num)] with ω hω
      apply right_positive_of_derivative hω (by norm_num)
      rw [global_start,global_start,sub_self]
    obtain ⟨n,hn⟩ := positive_mass_at_small_time G.μ _ he
    exact ⟨n,by simpa only [sub_pos] using hn⟩
  · have he : ∀ᵐ ω ∂G.μ,∃ δ : ℝ,0< δ ∧ ∀ t ∈ Ioo 0 δ,
        0< mindValue ((global (withHorizon P 1 (by norm_num)) G hG 2 2 0 (preparedValues (-1)) ω).state t) 0 0 ()-
          mindValue ((global (withHorizon P 2 (by norm_num)) G hG 2 2 0 (preparedValues (-1)) ω).state t) 0 0 () := by
      filter_upwards [horizon_value_derivative P G hG (-1) (by norm_num)] with ω hω
      have hd := hω.neg
      obtain ⟨δ,hδ,hpos⟩ := right_positive_of_derivative hd (by norm_num) (by
        change -(mindValue _ 0 0 ()-mindValue _ 0 0 ())=0
        rw [global_start,global_start,sub_self,neg_zero])
      refine ⟨δ,hδ,fun t ht ↦ ?_⟩
      have hh := hpos t ht
      change 0< -(mindValue _ 0 0 ()-mindValue _ 0 0 ()) at hh
      linarith only [hh]
    obtain ⟨n,hn⟩ := positive_mass_at_small_time G.μ _ he
    exact ⟨n,by simpa only [sub_pos] using hn⟩

end
end MindFormal.A641Awareness.ParameterFamily
