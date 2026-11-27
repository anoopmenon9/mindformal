import MindFormal.Chapters.Ch19.GroupAware
import MindFormal.Run.PhysicalGroupMeasurability
set_option linter.style.header false

namespace MindFormal.Awareness
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {H : ℝ} {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]

/-- Fixed-time membership in the actual group is measurable once the
primitive-data construction has supplied its measurable member paths. -/
theorem group_membership_measurable
    (D : Ω → PhysicalGroupData A H N n T Λ)
    (hpath : ∀ a, Measurable (fun ω ↦ (D ω).path a))
    (bar : A → ℝ) (t : HorizonTime H) (a : A) (i : Fin (N a)) :
    MeasurableSet {ω | ⟨a,i⟩ ∈ groupAware (D ω) bar t} := by
  have hx : Measurable (fun ω ↦ mindActivity (((D ω).path a) t).val i) := by
    change Measurable (fun ω ↦ (((D ω).path a) t).val (.inr (.inl i)))
    exact (measurable_pi_apply (.inr (.inl i))).comp
      (measurable_subtype_coe.comp ((ContinuousMap.measurable_eval t).comp (hpath a)))
  exact measurableSet_le measurable_const hx

/-- AS1.9 on the actually coupled group, retaining its arbitrary common
randomness. Aligned joint and any-member probabilities obey the sharp
Frechet/union bounds. No product of marginal chances is substituted. -/
theorem group_frechet_additive_floor_corner
    (D : Ω → PhysicalGroupData A H N n T Λ)
    (hpath : ∀ a, Measurable (fun ω ↦ (D ω).path a))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (bar : A → ℝ)
    (t : HorizonTime H) (alignment : (a : A) → Fin (N a)) :
    let E := fun a ↦ {ω | ⟨a,alignment a⟩ ∈ groupAware (D ω) bar t}
    (∑ a, μ.real (E a)) - ((Fintype.card A : ℝ) - 1) ≤ μ.real (⋂ a, E a) ∧
      (∀ a, μ.real (⋂ b, E b) ≤ μ.real (E a)) ∧
      (∀ a, μ.real (E a) ≤ μ.real (⋃ b, E b)) ∧
      μ.real (⋃ a, E a) ≤ ∑ a, μ.real (E a) :=
  awareness_frechet μ _ (fun a ↦ group_membership_measurable D hpath bar t a (alignment a))

end
end MindFormal.Awareness
