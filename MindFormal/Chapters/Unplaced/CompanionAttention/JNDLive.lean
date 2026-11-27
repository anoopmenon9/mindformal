/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.CompanionAttention.LiveJND
import MindTag

/-! Live attained-response half-distances. Continuity is the printed
extra premise, while the probability envelope is derived from the complete
native comparison. First quartiles and every attained quartile are covered. -/

namespace MindFormal.CompanionAttention
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 02.13.4, ORDER L866. A complete native paired-comparison family
with the printed full-target and original-noise budgets, common uniform
preparation, actual preparation action and response-release margins
has the derived psychometric envelope. Under the printed continuity,
positive-target and c-minus/c-plus bracket conditions, both response
quartiles are attained, every attained quartile lies in its bracket,
and the first-quartile half-distance obeys both sides of (13.8).
The first actual V report determines the heavier response probability. -/
@[clause "02.13" 4]
theorem result_02_13_4_L866
    (E : ℝ → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (H : ℝ≥0) (i j : Fin (N a)) (C : JNDExperiment E a H i j) :
    AttainedJND (nativeHeavierProbability E a H i) C.K C.k C.standard
      (C.c * (1 - 4 * C.ζ)) (C.c * (1 + 4 * C.ζ)) ∧
    comparisonJND C.K C.k C.standard (C.c * (1 - 4 * C.ζ)) ≤
      attainedHalfDistance (nativeHeavierProbability E a H i) C.K C.k C.standard
        (C.c * (1 + 4 * C.ζ)) ∧
    attainedHalfDistance (nativeHeavierProbability E a H i) C.K C.k C.standard
        (C.c * (1 + 4 * C.ζ)) ≤
      comparisonJND C.K C.k C.standard (C.c * (1 + 4 * C.ζ)) := by
  have hh := native_attained_jnd E a H i j C
  exact ⟨hh, attained_half_distance_bounds hh⟩

/-- 02.13.2, ORDER L866. Two complete native comparison families,
each with the printed finite-run, preparation, native response-release
and continuity conditions, have attained quartiles satisfying (13.8).
Separation of the second family's lower bound from the first family's
upper bound gives their strict attained half-distance order. This
general implication includes the printed heavier-standard comparison
with matched floor, coding and common preparation. Each experiment's
own target and original-noise budgets remain explicit; no unconditional
empirical ordering or finite-floor scale invariance is asserted. -/
@[clause "02.13" 2]
theorem result_02_13_2_L866
    (EL EH : ℝ → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (H : ℝ≥0) (i j : Fin (N a))
    (L : JNDExperiment EL a H i j) (C : JNDExperiment EH a H i j)
    (hgap : comparisonJND L.K L.k L.standard (L.c * (1 + 4 * L.ζ)) <
      comparisonJND C.K C.k C.standard (C.c * (1 - 4 * C.ζ))) :
    AttainedJND (nativeHeavierProbability EL a H i) L.K L.k L.standard
      (L.c * (1 - 4 * L.ζ)) (L.c * (1 + 4 * L.ζ)) ∧
    AttainedJND (nativeHeavierProbability EH a H i) C.K C.k C.standard
      (C.c * (1 - 4 * C.ζ)) (C.c * (1 + 4 * C.ζ)) ∧
    attainedHalfDistance (nativeHeavierProbability EL a H i) L.K L.k L.standard
        (L.c * (1 + 4 * L.ζ)) <
      attainedHalfDistance (nativeHeavierProbability EH a H i) C.K C.k C.standard
        (C.c * (1 + 4 * C.ζ)) := by
  have hl := native_attained_jnd EL a H i j L
  have hh := native_attained_jnd EH a H i j C
  exact ⟨hl, hh, (attained_half_distance_bounds hl).2.trans_lt
    (hgap.trans_le (attained_half_distance_bounds hh).1)⟩

end
end MindFormal.CompanionAttention
