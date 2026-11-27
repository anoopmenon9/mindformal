/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.CompanionBounds.Conditional
import MindTag

/-! The full native positive-interval C3 consumer, conditional on the entire
entering filtration and retaining its random entering activity. -/

namespace MindFormal.CompanionBounds
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A641Awareness A695LearningValue
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- 11.1.4: In the complete constant-loading native activity subclass, every
deterministic positive interval from c to H and every positive awareness bar
have the explicit two-Gaussian-tail C3 lower bound for the actual terminal
exceedance probability conditional on the entire entering filtration. Its
argument is the actual random activity at c. The zero-start minimum is
strictly positive and is below that random-start bound. The actual target
remains adapted and shares the original Brownian sources. -/
@[clause "11.1" 4]
theorem result_11_1_4 (a : A) (i : Fin (N a)) (H : ℝ≥0) (c : HorizonTime H)
    (hc : (c : ℝ) < H) (L : J → ℝ) (hL : 0 < loadNormSq L)
    (hloading : ∀ t ω j, (E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j = L j)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) {α : ℝ} (hα : 0 < α) :
    let d : ℝ≥0 := ⟨(H : ℝ) - c, sub_nonneg.mpr c.property.2⟩
    let s : ℝ≥0 := ⟨c, c.property.1⟩
    let ν : ℝ≥0 := ⟨(E.observed.member a).activity.ν,
      (E.observed.member a).activity.ν_pos.le⟩
    0 < sw12Floor ν (Real.sqrt (loadNormSq L)) d 0 α ∧
      ∀ᵐ ω ∂μ,
        sw12Floor ν (Real.sqrt (loadNormSq L)) d 0 α ≤
          sw12Floor ν (Real.sqrt (loadNormSq L)) d (activityPath E a i ω c) α ∧
        sw12Floor ν (Real.sqrt (loadNormSq L)) d (activityPath E a i ω c) α ≤
          μ[fun ω ↦ {ω | α ≤ activityPath E a i ω H}.indicator
            (fun _ ↦ (1 : ℝ)) ω | ℱ s] ω :=
  native_conditional_C3 E a i H c hc L hL hloading hlo hup hα

end
end MindFormal.CompanionBounds
