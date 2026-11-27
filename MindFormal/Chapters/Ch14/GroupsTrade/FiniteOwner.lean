import MindFormal.Run.GroupsWorld.FiniteTradeBound
set_option linter.style.header false
set_option maxSynthPendingDepth 8

/-! Universal finite target-owner comparison. Both arms are native
experiments on their original grounds, with their own accumulated failure
prices; neither an exhaustive offer sweep nor independent traders is used. -/

namespace MindFormal.GroupsTrade
noncomputable section
open GroupsWorld MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators
open ItoFiltration

variable {Ω Ω' J : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
  [Countable J] {N n : Bool → ℕ} {V Λ : Bool → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
  {ℱ : Filtration ℝ≥0 mΩ} {ℱ' : Filtration ℝ≥0 mΩ'}
  {B : J → ℝ≥0 → Ω → ℝ} {B' : J → ℝ≥0 → Ω' → ℝ}
  {hB : BrownianFiltration μ ℱ B} {hB' : BrownianFiltration μ' ℱ' B'}
  {X Mark : Type*} [MeasurableSpace X] [MeasurableSpace Mark]
  [StandardBorelSpace Mark] [Nonempty Mark]

/-- For arbitrary admitted heterogeneous native experiments, the lower
arm's actual offer-kernel hazards, native execution margins and funding
give the deterministic finite product plus its failure price. The target
arm's native reverse barriers pay its separate price. The final-owner
total variation is their sum, clipped at one. No whole-run conclusion,
fixed price, scalar value calibration or exhaustive offers is required. -/
theorem finite_native_owner_comparison
    (E : NativeExperiment (A := Bool) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (E' : NativeExperiment (A := Bool) (N := N) (n := n) (V := V) (Λ := Λ) hB')
    (P : NativeTradeProtocol E.observed) (P' : NativeTradeProtocol E'.observed)
    (m : ℕ) (p : ℕ → ℝ)
    (C : P.FiniteOpportunities (X := X) (Mark := Mark) m p)
    (C' : P'.FiniteProtection m)
    (hi : ∀ ω, (P'.initial ω).owner = true)
    (ho : Measurable (P.owner m)) (ho' : Measurable (P'.owner m))
    {epsilon epsilon' : ℝ} (hf : μ.real (C.failed m) ≤ epsilon)
    (hf' : μ'.real (C'.failed m) ≤ epsilon') :
    μ.real {ω | P.owner m ω ≠ true} ≤ (∏ k ∈ Finset.range m, (1 - p k)) + epsilon ∧
    μ'.real {ω | P'.owner m ω ≠ true} ≤ epsilon' ∧
    Page.totalVariation (μ.map (P.owner m)) (μ'.map (P'.owner m)) ≤
      min 1 ((∏ k ∈ Finset.range m, (1 - p k)) + epsilon + epsilon') := by
  have h := C.transfer_bound hf
  have h' := C'.initial_target hi hf'
  exact ⟨h, h', actual_owner_totalVariation ho ho' true h h'⟩

end
end MindFormal.GroupsTrade
