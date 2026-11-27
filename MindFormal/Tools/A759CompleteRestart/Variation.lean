import MindFormal.Tools.A617Market.Information

set_option linter.style.header false

/-! Total-variation limits of iterated laws: symmetry, uniqueness of the
limit, and invariance of a limit of the iterates of one Markov kernel. -/

namespace MindFormal.A759CompleteRestart
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open Page (totalVariation totalVariation_attained)
open A617Market (totalVariation_nonnegative totalVariation_triangle channel_tv)

theorem totalVariation_comm {Y : Type*} [MeasurableSpace Y] (P Q : Measure Y) :
    totalVariation P Q = totalVariation Q P := by
  unfold totalVariation
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, abs_sub_comm]

/-- A limit in total variation of the iterates of a Markov kernel is invariant. -/
theorem invariant_of_tendsto {Y : Type*} [MeasurableSpace Y] (P : Kernel Y Y) [IsMarkovKernel P]
    (ν : ℕ → Measure Y) [∀ j, IsProbabilityMeasure (ν j)] (π : Measure Y) [IsProbabilityMeasure π]
    (hstep : ∀ j, ν (j + 1) = P ∘ₘ ν j)
    (h : Tendsto (fun j ↦ totalVariation (ν j) π) atTop (𝓝 0)) : P ∘ₘ π = π := by
  have hb : ∀ j, totalVariation (P ∘ₘ π) π ≤
      totalVariation (ν j) π + totalVariation (ν (j + 1)) π := by
    intro j
    calc totalVariation (P ∘ₘ π) π
        ≤ totalVariation (P ∘ₘ π) (ν (j + 1)) + totalVariation (ν (j + 1)) π :=
          totalVariation_triangle _ _ _
      _ ≤ totalVariation (ν j) π + totalVariation (ν (j + 1)) π := by
          rw [hstep j, totalVariation_comm]
          exact add_le_add (channel_tv _ _ P) le_rfl
  have hz : totalVariation (P ∘ₘ π) π = 0 := by
    apply le_antisymm _ (totalVariation_nonnegative _ _)
    have hl : Tendsto (fun j ↦ totalVariation (ν j) π + totalVariation (ν (j + 1)) π) atTop
        (𝓝 (0 + 0)) := h.add (h.comp (tendsto_add_atTop_nat 1))
    rw [add_zero] at hl
    exact ge_of_tendsto' hl hb
  ext S hS
  have he := (totalVariation_attained (P ∘ₘ π) π).2 S hS
  rw [hz, abs_nonpos_iff, sub_eq_zero] at he
  rw [← ENNReal.ofReal_toReal (measure_ne_top (P ∘ₘ π) S),
    ← ENNReal.ofReal_toReal (measure_ne_top π S)]
  exact congrArg ENNReal.ofReal he

/-- A total-variation limit of a sequence of probability laws is unique. -/
theorem limit_unique {Y : Type*} [MeasurableSpace Y] (ν : ℕ → Measure Y)
    [∀ j, IsProbabilityMeasure (ν j)] (π π' : Measure Y) [IsProbabilityMeasure π]
    [IsProbabilityMeasure π']
    (h : Tendsto (fun j ↦ totalVariation (ν j) π) atTop (𝓝 0))
    (h' : Tendsto (fun j ↦ totalVariation (ν j) π') atTop (𝓝 0)) : π = π' := by
  have hb : ∀ j, totalVariation π π' ≤ totalVariation (ν j) π + totalVariation (ν j) π' := by
    intro j
    calc totalVariation π π' ≤ totalVariation π (ν j) + totalVariation (ν j) π' :=
          totalVariation_triangle _ _ _
      _ = totalVariation (ν j) π + totalVariation (ν j) π' := by rw [totalVariation_comm π]
  have hz : totalVariation π π' = 0 := by
    apply le_antisymm _ (totalVariation_nonnegative _ _)
    have hl := h.add h'
    rw [add_zero] at hl
    exact ge_of_tendsto' hl hb
  ext S hS
  have he := (totalVariation_attained π π').2 S hS
  rw [hz, abs_nonpos_iff, sub_eq_zero] at he
  rw [← ENNReal.ofReal_toReal (measure_ne_top π S), ← ENNReal.ofReal_toReal (measure_ne_top π' S)]
  exact congrArg ENNReal.ofReal he

end
end MindFormal.A759CompleteRestart
