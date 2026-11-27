import MindFormal.Chapters.Ch17.SecurityMathematics.TwoByTwo
import Mathlib.Probability.Kernel.Invariance
import Mathlib.Probability.Kernel.Composition.CompNotation
set_option linter.style.header false

namespace MindFormal.Security
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

/-- The source's drifting world coordinate (19.6, used by the settling
boundary of 19.13/19.39). Invariance forces each singleton mass to zero,
contradicting a probability law on the whole countable state space. -/
theorem drifting_world_no_invariant (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    μ.map Nat.succ ≠ μ := by
  intro invariant
  have hm : Measurable Nat.succ := measurable_of_countable _
  have masses (n : ℕ) : μ {n} = 0 := by
    induction n with
    | zero =>
      have h := congrArg (fun ν : Measure ℕ ↦ ν {0}) invariant
      rw [Measure.map_apply hm (measurableSet_singleton 0)] at h
      have empty : Nat.succ ⁻¹' ({0} : Set ℕ) = ∅ := by ext n; simp
      simpa only [empty,measure_empty] using h.symm
    | succ n ih =>
      have h := congrArg (fun ν : Measure ℕ ↦ ν {n+1}) invariant
      rw [Measure.map_apply hm (measurableSet_singleton (n+1))] at h
      have pre : Nat.succ ⁻¹' ({n+1} : Set ℕ) = {n} := by ext k; simp
      simpa only [pre,ih] using h.symm
  have hz : μ (⋃ n : ℕ, ({n} : Set ℕ)) = 0 := measure_iUnion_null fun n ↦ masses n
  have hu : (⋃ n : ℕ, ({n} : Set ℕ)) = univ := by ext n; simp
  rw [hu,measure_univ] at hz
  exact one_ne_zero hz

/-- The same successor world, started at zero, has law δ_n after n
encounters. This computes that actual deterministic iteration. -/
theorem drifting_world_law (n : ℕ) :
    (Measure.dirac (0 : ℕ)).map (Nat.succ^[n]) = Measure.dirac n := by
  rw [Measure.map_dirac' (measurable_of_countable _) 0]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih]

/-- The same successor world, started at zero, has law δ_n after n
encounters. Even its singleton probabilities have no probability-law
limit: they all tend to zero while a probability on ℕ has total one. -/
theorem drifting_world_no_probability_limit :
    ¬ ∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧ ∀ k : ℕ,
      Filter.Tendsto (fun n : ℕ ↦ if n = k then (1 : ℝ≥0∞) else 0)
        Filter.atTop (nhds (μ {k})) := by
  rintro ⟨μ,hμ,hlimit⟩
  have masses (k : ℕ) : μ {k} = 0 := by
    have hzero : Filter.Tendsto (fun n : ℕ ↦ if n = k then (1 : ℝ≥0∞) else 0)
        Filter.atTop (nhds 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [Filter.eventually_ge_atTop (k+1)] with n hn
      simp [show n ≠ k by omega]
    exact tendsto_nhds_unique (hlimit k) hzero
  have hz : μ (⋃ n : ℕ, ({n} : Set ℕ)) = 0 := measure_iUnion_null fun n ↦ masses n
  have hu : (⋃ n : ℕ, ({n} : Set ℕ)) = univ := by ext n; simp
  have hone : μ univ = 1 := @measure_univ ℕ _ μ hμ
  rw [hu,hone] at hz
  exact one_ne_zero hz

/-- The same obstruction transfers to any complete encounter kernel
whose retained world coordinate takes the printed successor step. This
applies to an actual native kernel as well as to its world projection;
no new run or second dynamical interface is introduced. -/
theorem drifting_projection_no_invariant {Z : Type*} [MeasurableSpace Z]
    (P : Kernel Z Z) (coordinate : Z → ℕ)
    (hc : Measurable coordinate)
    (step : P.map coordinate = Kernel.deterministic (Nat.succ ∘ coordinate)
      ((measurable_of_countable _).comp hc))
    (μ : Measure Z) [IsProbabilityMeasure μ] : P ∘ₘ μ ≠ μ := by
  intro hi
  have hm : Measurable Nat.succ := measurable_of_countable _
  apply drifting_world_no_invariant (μ.map coordinate)
  calc
    (μ.map coordinate).map Nat.succ = μ.map (Nat.succ ∘ coordinate) :=
      Measure.map_map hm hc
    _ = Kernel.deterministic (Nat.succ ∘ coordinate) (hm.comp hc) ∘ₘ μ :=
      (Measure.deterministic_comp_eq_map _).symm
    _ = (P.map coordinate) ∘ₘ μ := by rw [step]
    _ = (P ∘ₘ μ).map coordinate := (Measure.map_comp μ P hc).symm
    _ = μ.map coordinate := by rw [hi]

/-- Security imposes no recurrence premise on the world. The printed
drifting coordinate is compatible with the exact SD30 static security
test, yet it has no invariant probability and therefore no attracting
or stable invariant probability, whatever further stability test is
chosen. The separate SD30 comparison supplies the strict upside loss.
This is finite-game/world mathematics; no native routine is constructed. -/
theorem security_limits :
    worst quarterTable (rowMixture (1/4)) = value quarterTable ∧
    (¬ ∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧
      Kernel.deterministic Nat.succ (measurable_of_countable _) ∘ₘ μ = μ) ∧
    (¬ ∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧ ∀ k : ℕ,
      Filter.Tendsto (fun n : ℕ ↦ if n = k then (1 : ℝ≥0∞) else 0)
        Filter.atTop (nhds (μ {k}))) ∧
    (∀ stable : Measure ℕ → Prop, ¬ ∃ μ : Measure ℕ,
      IsProbabilityMeasure μ ∧
      Kernel.deterministic Nat.succ (measurable_of_countable _) ∘ₘ μ = μ ∧ stable μ) ∧
    payment quarterTable (rowMixture (1/4)) (rowMixture 1) <
      payment quarterTable (rowMixture 1) (rowMixture 1) := by
  have hn : ¬ ∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧
      Kernel.deterministic Nat.succ (measurable_of_countable _) ∘ₘ μ = μ := by
    rintro ⟨μ,hμ,h⟩
    exact @drifting_world_no_invariant μ hμ
      (by rwa [Measure.deterministic_comp_eq_map] at h)
  exact ⟨security_sacrifices_upside.1,hn,drifting_world_no_probability_limit,
    fun _ ⟨μ,hμ,hi,_⟩ ↦ hn ⟨μ,hμ,hi⟩,security_sacrifices_upside.2.2.2⟩

end
end MindFormal.Security
