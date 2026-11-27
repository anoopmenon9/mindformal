import MindFormal.Example.A595Carried.OmissionBindingComparison
import Mathlib.Topology.Order.IntermediateValue

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory
open scoped NNReal

abbrev BindingInterval := Icc (1 / 2 : ℝ) (9 / 10)

theorem binding_inside (β : BindingInterval) : (β : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  constructor <;> linarith [β.property.1,β.property.2]

def bindingFamily {N : ℕ} (P : Parameters) (D : Display N) (t : ℝ) (β : BindingInterval) : State N :=
  (reference (P.withBinding β (binding_inside β)) D).state t

/-- Continuity follows from a comparison of the complete native equations,
including the acquired state. No entering row is held while beta varies. -/
theorem bindingFamily_continuous {N : ℕ} (P : Parameters) (D : Display N)
    (H : ℝ≥0) (hH : 0 < H) (hsmall : (N + 1) * (4 * P.m * H) ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) : Continuous (bindingFamily P D t) := by
  apply Metric.continuous_iff.mpr
  intro b ε hε
  let Q := P.withBinding b (binding_inside b)
  let K : ℝ := 2*(Q.m*(N+3)*H)*Real.exp
    (2*(fullBoxLipschitz (reference Q D).data (reference Q D).regular 1 1 : ℝ)*H)
  have hm := Q.m_pos
  have hN : (0 : ℝ)≤N := Nat.cast_nonneg _
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hK1 : 0 < K+1 := by linarith
  refine ⟨ε/(K+1),div_pos hε hK1,?_⟩
  intro a ha
  have hc := binding_reference_bound Q D H hH hsmall a (binding_inside a) t ht
  have hc' : ‖bindingFamily P D t a-bindingFamily P D t b‖ ≤ K*|(a : ℝ)-(b : ℝ)| := hc
  have ha' : |(a : ℝ)-(b : ℝ)| < ε/(K+1) := by
    simpa only [Subtype.dist_eq,Real.dist_eq] using ha
  have hh := (lt_div_iff₀ hK1).mp ha'
  rw [dist_eq_norm]
  nlinarith [abs_nonneg ((a : ℝ)-(b : ℝ))]

def bindingNet (P : Parameters) (D : Display 2) (a b : ℝ)
    (β : BindingInterval) : ℝ :=
  mindRelation (bindingFamily P D b β) 1 0-mindRelation (bindingFamily P D a β) 1 0

theorem bindingNet_continuous (P : Parameters) (D : Display 2)
    (H : ℝ≥0) (hH : 0 < H) (hsmall : (2 + 1 : ℝ) * (4 * P.m * H) ≤ 1)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) H) (hb : b ∈ Icc (0 : ℝ) H) :
    Continuous (bindingNet P D a b) := by
  have ha' := (continuous_apply (.inl (1,0))).comp
    (bindingFamily_continuous P D H hH hsmall ha)
  have hb' := (continuous_apply (.inl (1,0))).comp
    (bindingFamily_continuous P D H hH hsmall hb)
  exact hb'.sub ha'

end
end MindFormal.A595Carried.Omission
