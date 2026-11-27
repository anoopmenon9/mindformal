import MindFormal.Run.A695LearningValue.SearchFloor
import MindFormal.Run.A674GeneralNoise.Contract

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A641Awareness
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- SW12 on a supplied complete learning run with its constant nonzero
original activity row. The zero-target reflected process, started at the
actual entering activity and driven by the same original row, lies below
actual activity throughout every finite interval. Its endpoint tail gives
the two-tail lower bound on a hit, with a positive minimum at entering zero.
Raw awareness occurs arbitrarily late almost surely. The actual complete
target, other innovations, both writers, III, D4, native focus, actions and
causal world remain in the supplied experiment; no future-path conditioning,
successful event, fairness or independent replacement loading is assumed. -/
theorem search_floor_certificate (floor : A674GeneralNoise.FloorOnly E)
    (a : A) (i : Fin (N a)) (L : J → ℝ) (hL : 0 < loadNormSq L)
    (hloading : ∀ t ω j, (E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j = L j) :
    (∀ H : ℝ≥0, ∀ᵐ ω ∂μ, ∀ t : HorizonTime (H : ℝ),
      scalarOU H.coe_nonneg
        ⟨(E.observed.member a).activity.ν, (E.observed.member a).activity.ν_pos.le⟩ 0
        (mindActivity (E.observed.path a 0 ω) i)
        (ReflectedOU.loadedPath (Real.sqrt (loadNormSq L))
          (ConstantOU.continuous_version hB L hL) H ω) t ≤
        mindActivity (E.observed.path a ⟨t, t.property.1⟩ ω) i) ∧
    (∀ H : ℝ≥0, 0 < H → ∀ x₀ b : ℝ, 0 ≤ x₀ → 0 < b →
      (∀ᵐ ω ∂μ, mindActivity (E.observed.path a 0 ω) i = x₀) →
      let ν := (E.observed.member a).activity.ν
      let G := Real.sqrt (loadNormSq L)
      0 < sw12Floor ν G H 0 b ∧
      sw12Floor ν G H 0 b ≤ sw12Floor ν G H x₀ b ∧
      sw12Floor ν G H x₀ b ≤ μ.real {ω | ∃ t : ℝ≥0, t ≤ H ∧
        b ≤ mindActivity (E.observed.path a t ω) i}) ∧
    (∀ b : ℝ, 0 < b → ∀ᵐ ω ∂μ, ∀ M : ℕ, ∃ k, M ≤ k ∧
      b ≤ mindActivity (E.observed.path a k ω) i) := by
  exact ⟨fun H ↦ native_search_floor_order E a H i (floor.activity a i)
      (floor.upper a _) L hL hloading,
    fun H hH x₀ b hx₀ hb hs ↦ native_sw12 E a H hH i (floor.activity a i)
      (floor.upper a _) L hL hloading x₀ b hx₀ hb hs,
    fun b hb ↦ native_awareness_recurrent E a i (floor.activity a i)
      (floor.upper a _) L hL hloading b hb⟩

end
end MindFormal.A695LearningValue
