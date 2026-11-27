import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
set_option linter.style.header false

namespace MindFormal.CompanionNativeSupport
noncomputable section
open Set MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A common measurable conull subset makes an almost-sure property
literal without assuming that the underlying measure is complete. -/
theorem measurable_conull_core (p : X → Prop) (hp : ∀ᵐ x ∂μ, p x) :
    ∃ M : Set X, MeasurableSet M ∧ μ Mᶜ = 0 ∧ ∀ x ∈ M, p x := by
  obtain ⟨N,hN,hm,hz⟩ := exists_measurable_superset μ {x | ¬p x}
  refine ⟨Nᶜ,hm.compl,?_,?_⟩
  · simpa only [compl_compl,hz] using ae_iff.mp hp
  · intro x hx
    by_contra hn
    exact hx (hN hn)

/-- Exchangeable strict orders with no ties divide the entire restricted
event equally. No conditional probability or positive denominator is assumed. -/
theorem symmetric_orders_half [IsFiniteMeasure μ] (T : Set X) (hT : MeasurableSet T)
    (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hsym : μ {x | x ∈ T ∧ f x < g x} = μ {x | x ∈ T ∧ g x < f x})
    (hne : ∀ᵐ x ∂μ, x ∈ T → f x ≠ g x) :
    μ.real {x | x ∈ T ∧ f x < g x} = μ.real T/2 := by
  let A := {x | x ∈ T ∧ f x < g x}
  let B := {x | x ∈ T ∧ g x < f x}
  have hmB : MeasurableSet B := hT.inter (measurableSet_lt hg hf)
  have hd : Disjoint A B := disjoint_left.mpr fun x ha hb ↦ (not_lt_of_gt ha.2) hb.2
  have he : A ∪ B =ᵐ[μ] T := by
    filter_upwards [hne] with x hx
    apply propext
    change (x ∈ T ∧ f x < g x) ∨ (x ∈ T ∧ g x < f x) ↔ x ∈ T
    constructor
    · exact fun h ↦ h.elim And.left And.left
    · intro ht
      exact (lt_or_gt_of_ne (hx ht)).elim (fun h ↦ Or.inl ⟨ht,h⟩)
        (fun h ↦ Or.inr ⟨ht,h⟩)
  have hu := measureReal_union (μ := μ) hd hmB
  have hs : μ.real A = μ.real B := congrArg ENNReal.toReal hsym
  rw [measureReal_congr he] at hu
  linarith

/-- Half-event disagreement gives the precise unconditional escape
allowance, also for an outer-measured read before a measurability adapter. -/
theorem half_event_total_error [IsProbabilityMeasure μ] (D E : Set X)
    (hmE : MeasurableSet E) (hhalf : μ.real (D ∩ E) = μ.real E / 2) :
    |μ.real D-1/2| ≤ μ.real Eᶜ/2 := by
  have hlo := measureReal_mono (μ := μ) (s₁ := D ∩ E) (s₂ := D) inter_subset_left
  have hsub : D ⊆ (D ∩ E) ∪ Eᶜ := by
    intro x hx
    by_cases he : x ∈ E
    · exact Or.inl ⟨hx,he⟩
    · exact Or.inr he
  have hhi := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le (D ∩ E) Eᶜ)
  have he : μ.real E+μ.real Eᶜ = 1 := by
    simpa only [probReal_univ] using measureReal_add_measureReal_compl (μ := μ) hmE
  rw [hhalf] at hlo hhi
  rw [abs_le]
  constructor <;> linarith

end
end MindFormal.CompanionNativeSupport
