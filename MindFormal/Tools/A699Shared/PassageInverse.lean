import MindFormal.Tools.A699Shared.HeldStrict
import Mathlib.Topology.Order.IntermediateValue
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The inverse is defined only at a level in the actual attained range,
including any physical restriction of the target domain. -/
def attainedInverse (F : ℝ → ℝ) (D : Set ℝ) (p : F '' D) : ℝ := p.property.choose

theorem attainedInverse_mem (F : ℝ → ℝ) (D : Set ℝ) (p : F '' D) :
    attainedInverse F D p ∈ D := p.property.choose_spec.1

theorem attainedInverse_value (F : ℝ → ℝ) (D : Set ℝ) (p : F '' D) :
    F (attainedInverse F D p) = p := p.property.choose_spec.2

theorem attainedInverse_unique {F : ℝ → ℝ} (hF : StrictMono F) (D : Set ℝ)
    (p : F '' D) (T : ℝ) : F T = p ↔ T = attainedInverse F D p := by
  rw [← attainedInverse_value F D p, hF.injective.eq_iff]

theorem attainedInverse_interval {F : ℝ → ℝ} (hF : StrictMono F) (D : Set ℝ)
    (p q : F '' D) (T α : ℝ) :
    ((p : ℝ) < F T ∧ F T < q) ↔
      attainedInverse F D p - α < T - α ∧ T - α < attainedInverse F D q - α := by
  rw [← attainedInverse_value F D p, ← attainedInverse_value F D q,
    hF.lt_iff_lt, hF.lt_iff_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- A level outside the attained range of a continuous function on an
interval is entirely to one side of every attained value. Applied to each
borderline endpoint, this gives exactly an empty, full or one-sided
condition, without inventing an inverse outside the physical range. -/
theorem unattained_level_side {F : ℝ → ℝ} {D : Set ℝ}
    (hF : ContinuousOn F D) (hD : IsPreconnected D) {p : ℝ} (hp : p ∉ F '' D) :
    (∀ T ∈ D, F T < p) ∨ (∀ T ∈ D, p < F T) := by
  by_cases h : ∀ T ∈ D, F T < p
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨T, hT, hpT⟩ := h
  intro S hS
  by_contra hs
  exact hp (hD.intermediate_value hS hT hF ⟨le_of_not_gt hs, hpT⟩)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Unit → ℝ≥0 → Ω → ℝ}

/-- CC2.2 for the constructed scalar passage law, on the exact physical
target domain [0,1-g). Takes only the original scalar Brownian source,
positive rate/noise/deadline and a nonnegative subthreshold entering state.
Provides continuity, strict ordering, the unique attained-range inverse,
the exact normalized-margin interval, and the outside-range one-sided
alternative. The zero-target branch is the single value F(0). Sol supplies
its held comparison's primitive scalar data; no CDF, monotonicity or desired
interval is assumed. -/
theorem held_passage_inverse (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) {G : ℝ} (hG : 0 < G)
    {H : ℝ≥0} (hH : 0 < H) {start α : ℝ} (hs : 0 ≤ start) (ha : start < α) (g : ℝ) :
    let F := heldPassage hB ν G H start α
    let D := Ico (0 : ℝ) (1 - g)
    Continuous F ∧ StrictMono F ∧
      (∀ p : F '' D, attainedInverse F D p ∈ D ∧ F (attainedInverse F D p) = p ∧
        ∀ T, F T = p ↔ T = attainedInverse F D p) ∧
      (∀ p q : F '' D, ∀ T,
        ((p : ℝ) < F T ∧ F T < q) ↔
          attainedInverse F D p - α < T - α ∧ T - α < attainedInverse F D q - α) ∧
      (∀ p ∉ F '' D, (∀ T ∈ D, F T < p) ∨ (∀ T ∈ D, p < F T)) := by
  dsimp only
  have hc := heldPassage_continuous hB ν hG.ne' H hs α
  have hm := heldPassage_strictMono hB hν hG hH hs ha
  refine ⟨hc, hm, ?_, ?_, ?_⟩
  · intro p
    exact ⟨attainedInverse_mem _ _ p, attainedInverse_value _ _ p,
      attainedInverse_unique hm _ p⟩
  · intro p q T
    exact attainedInverse_interval hm _ p q T α
  · intro p hp
    exact unattained_level_side hc.continuousOn isPreconnected_Ico hp

/-- CC3.2 is an exact strict target test for every finite or infinite
declared collection of matched views; each probability is the same
constructed scalar passage read with its evaluated target. -/
theorem held_center_advantage {I : Type*} (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) {G : ℝ} (hG : 0 < G)
    {H : ℝ≥0} (hH : 0 < H) {start α : ℝ} (hs : 0 ≤ start) (ha : start < α)
    (center : ℝ) (member : I → ℝ) :
    (∀ i, heldPassage hB ν G H start α (member i) < heldPassage hB ν G H start α center) ↔
      ∀ i, member i < center :=
  forall_congr' fun _ ↦ (heldPassage_strictMono hB hν hG hH hs ha).lt_iff_lt

end
end MindFormal.A699Shared
