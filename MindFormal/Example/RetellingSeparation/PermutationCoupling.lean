import MindFormal.Example.RetellingSeparation.PermutationFiniteFields
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory ContentPermutation
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (swap : Bool) (ω : Ω)
local notation "P" => experiment s hs G hG Use.original false false Symmetric.preparation
local notation "Q" => permutedSeparationExperiment s hs G hG swap
local notation "R" => StateExperiment.supportHistory P ω
local notation "S" => StateExperiment.supportHistory Q ω

theorem separation_coupling_certificate
    (hP : (P).own.data.toPhysicalNoiseData.Good ω)
    (hQ : (Q).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(R).driver t c| ≤ innovationAllowance)
    (hW : ∀ t ≤ horizon, (S).driver t = state (separationPermutation swap) ((R).driver t)) :
    PermutationCouplingCertificate ((R).toFinite horizon) ((S).toFinite horizon)
      (separationPermutation swap) :=
  ⟨separation_finite_data s hs G hG swap ω,
    separation_finite_start s hs G hG swap ω,
    separation_finite_driver s hs G hG swap ω hW,
    separation_finite_pause s hs G hG swap ω,
    separation_finite_guards s hs G hG swap ω,
    separation_finite_scores s hs G hG swap ω,
    (fun h k hk t _ht ↦ separation_world_transport s hs G hG swap ω hP hQ h k hk t),
    separation_finite_reward s hs G hG swap ω hP hQ,
    separation_finite_strict s hs G hG ω hP hb⟩

theorem separation_coupled_path
    (hP : (P).own.data.toPhysicalNoiseData.Good ω)
    (hQ : (Q).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(R).driver t c| ≤ innovationAllowance)
    (hW : ∀ t ≤ horizon, (S).driver t = state (separationPermutation swap) ((R).driver t)) :
    ((S).toFinite horizon).coupledPath=
      candidate ((R).toFinite horizon) ((R).toFinite horizon).coupledHistory
        (separationPermutation swap) :=
  coupled_permutation_certificate ((R).toFinite horizon) ((S).toFinite horizon)
    (separationPermutation swap) (separation_coupling_certificate s hs G hG swap ω hP hQ hb hW)

theorem separation_state_path
    (hP : (P).own.data.toPhysicalNoiseData.Good ω)
    (hQ : (Q).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(R).driver t c| ≤ innovationAllowance)
    (hW : ∀ t ≤ horizon, (S).driver t = state (separationPermutation swap) ((R).driver t))
    (t : ℝ) (ht : t ∈ Icc 0 (horizon : ℝ)) :
    (S).state t=state (separationPermutation swap) ((R).state t) := by
  have hh := congrArg (fun f : C(HorizonTime (horizon:ℝ),PhysicalState 15 1 Unit Unit) ↦
      (f ⟨t,ht⟩).val) (separation_coupled_path s hs G hG swap ω hP hQ hb hW)
  have hS : (S).state t=((((S).toFinite horizon).coupledPath) ⟨t,ht⟩).val := by
    exact congrArg Subtype.val ((physicalGlobal_realPath_eq S horizon t ht).trans
      (Set.IccExtend_val (by norm_num [horizon] : (0:ℝ)≤(horizon:ℝ))
        ((S).toFinite horizon).coupledPath (⟨t,ht⟩ : HorizonTime (horizon:ℝ))))
  have hR : (R).state t=((((R).toFinite horizon).coupledPath) ⟨t,ht⟩).val := by
    exact congrArg Subtype.val ((physicalGlobal_realPath_eq R horizon t ht).trans
      (Set.IccExtend_val (by norm_num [horizon] : (0:ℝ)≤(horizon:ℝ))
        ((R).toFinite horizon).coupledPath (⟨t,ht⟩ : HorizonTime (horizon:ℝ))))
  rw [hS,hR]
  exact hh
end
end MindFormal.RetellingSeparation
