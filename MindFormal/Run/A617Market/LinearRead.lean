import MindFormal.Run.A595Trade.Contracts
import MindFormal.Tools.A617Market.WholeBudget

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Market
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld ItoFiltration Filter
open CountableScopeRepair.CompleteProjection
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

omit [Countable J] in
/-- The complete fixed linear read on an original interacting run. An
absent boundary at each contributing coordinate is a physical scope
condition, rather than a new stopping-box reflection. -/
theorem complete_linear_change (a : A)
    (b : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
    (hl : ∀ c, b c ≠ 0 → (E.normal.range a).lower c = none)
    (hu : ∀ c, b c ≠ 0 → (E.normal.range a).upper c = none) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t ≤ H,
      read E a b t ω-read E a b 0 ω=
        (∑ c, b c * (∫ s in Ioc 0 t, writer E a s ω c ∂timeMeasure))+
          innovation E a b t ω := by
  have hn := E.normal.net
  filter_upwards [E.normal.lower_absent,E.normal.upper_absent,hn] with ω hlo hup hn t ht
  have hp c : b c * E.observed.push a t ω c = 0 := by
    by_cases hb : b c = 0
    · simp [hb]
    · rw [hn a t]
      simp only [Pi.sub_apply,hlo a c (hl c hb) t,hup a c (hu c hb) t,sub_self,mul_zero]
  have h := accounting E a b H ω ht
  unfold finitePart timePrimitive at h
  simp only [min_eq_left ht,mul_add,hp,add_zero] at h
  exact h

end
end MindFormal.A617Market
