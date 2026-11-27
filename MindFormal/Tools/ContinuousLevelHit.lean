import MindFormal.Tools.NativeTimes
import Mathlib.Topology.Order.IntermediateValue
set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! The first closed-level hit of a continuous adapted scalar path and its finite cap. -/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}

def levelHit (X : ℝ≥0 → Ω → ℝ) (a : ℝ) : Ω → WithTop ℝ≥0 :=
  nativeTime (fun t ω (_ : Unit) ↦ X t ω - a) (fun _ ↦ 0)

omit mΩ in
theorem levelHit_le_iff {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : Continuous (fun t ↦ X t ω)) (a : ℝ) (T : ℝ≥0) :
    levelHit X a ω ≤ T ↔ ∃ t ≤ T, a ≤ X t ω := by
  simpa only [levelHit, zero_le, true_and, exists_const, sub_nonneg] using
    nativeTime_le_iff (G := fun t ω (_ : Unit) ↦ X t ω - a) (σ := fun _ ↦ 0)
      (fun _ ↦ hc.sub continuous_const) T

theorem isStoppingTime_levelHit {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted ℱ X)
    (hc : ∀ ω, Continuous (fun t ↦ X t ω)) (a : ℝ) : IsStoppingTime ℱ (levelHit X a) :=
  isStoppingTime_nativeTime (fun _ t ↦ (hX t).sub stronglyMeasurable_const)
    (fun ω _ ↦ (hc ω).sub continuous_const) (isStoppingTime_const ℱ 0)

omit mΩ in
/-- Continuity prevents overshooting at the first closed-level hit. -/
theorem levelHit_contact {X : ℝ≥0 → Ω → ℝ} {ω : Ω} {a : ℝ} {t : ℝ≥0}
    (hc : Continuous (fun t ↦ X t ω)) (h0 : X 0 ω ≤ a) (ht : levelHit X a ω = t) :
    X t ω = a := by
  obtain ⟨u, hut, hau⟩ := (levelHit_le_iff hc a t).mp ht.le
  have htu : t ≤ u := WithTop.coe_le_coe.mp
    (ht ▸ (levelHit_le_iff hc a u).mpr ⟨u, le_rfl, hau⟩)
  have ha : a ≤ X t ω := (le_antisymm hut htu) ▸ hau
  apply le_antisymm _ ha
  by_contra! hlt
  obtain ⟨v, hv, he⟩ := intermediate_value_Ico (show (0 : ℝ≥0) ≤ t from zero_le)
    hc.continuousOn ⟨h0, hlt⟩
  have htv : t ≤ v := WithTop.coe_le_coe.mp
    (ht ▸ (levelHit_le_iff hc a v).mpr ⟨v, le_rfl, he.ge⟩)
  exact (not_le_of_gt hv.2) htv

def cappedLevelHit (X : ℝ≥0 → Ω → ℝ) (a : ℝ) (T : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  (min (levelHit X a ω) (T : WithTop ℝ≥0)).untopD 0

omit mΩ in
theorem coe_cappedLevelHit (X : ℝ≥0 → Ω → ℝ) (a : ℝ) (T : ℝ≥0) (ω : Ω) :
    (cappedLevelHit X a T ω : WithTop ℝ≥0) = min (levelHit X a ω) (T : WithTop ℝ≥0) := by
  unfold cappedLevelHit
  induction levelHit X a ω using WithTop.recTopCoe with
  | top => rw [min_eq_right le_top]; rfl
  | coe t => rw [← WithTop.coe_min]; rfl

omit mΩ in
theorem cappedLevelHit_le (X : ℝ≥0 → Ω → ℝ) (a : ℝ) (T : ℝ≥0) (ω : Ω) :
    cappedLevelHit X a T ω ≤ T := by
  apply WithTop.coe_le_coe.mp
  rw [coe_cappedLevelHit]
  exact min_le_right _ _

theorem isStoppingTime_cappedLevelHit {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted ℱ X)
    (hc : ∀ ω, Continuous (fun t ↦ X t ω)) (a : ℝ) (T : ℝ≥0) :
    IsStoppingTime ℱ (fun ω ↦ (cappedLevelHit X a T ω : WithTop ℝ≥0)) := by
  simp only [coe_cappedLevelHit]
  exact (isStoppingTime_levelHit hX hc a).min_const T

omit mΩ in
theorem cappedLevelHit_contact {X : ℝ≥0 → Ω → ℝ} {ω : Ω} {a : ℝ} {T : ℝ≥0}
    (hc : Continuous (fun t ↦ X t ω)) (h0 : X 0 ω ≤ a)
    (hh : ∃ t ≤ T, a ≤ X t ω) : X (cappedLevelHit X a T ω) ω = a := by
  have he := coe_cappedLevelHit X a T ω
  rw [min_eq_left ((levelHit_le_iff hc a T).mpr hh)] at he
  exact levelHit_contact hc h0 he.symm

omit mΩ in
theorem cappedLevelHit_eq_of_no_hit {X : ℝ≥0 → Ω → ℝ} {ω : Ω} {a : ℝ} {T : ℝ≥0}
    (hc : Continuous (fun t ↦ X t ω)) (hh : ¬∃ t ≤ T, a ≤ X t ω) :
    cappedLevelHit X a T ω = T := by
  have he := coe_cappedLevelHit X a T ω
  rw [min_eq_right (le_of_not_ge (mt (levelHit_le_iff hc a T).mp hh))] at he
  exact WithTop.coe_injective he

end
end MindFormal
