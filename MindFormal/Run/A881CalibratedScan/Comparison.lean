import MindFormal.Run.A881CalibratedScan.PoolCalibration
import MindFormal.Run.A674GeneralNoise.Continuation

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A881CalibratedScan
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionBounds CompanionAttention
open CountableScopeRepair
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

namespace PoolReadCalibration
variable {E} {a : A} {i : Fin (N a)} {H : ℝ≥0} (C : PoolReadCalibration E a i H)

def price : ℝ := min 1 (C.failure + readBill a H C.allowance C.loading)

def Read (ω : Ω) : Prop :=
  (∀ c (t : ℝ≥0), t ≤ H →
    |CompleteProjection.coordinateInnovation E a c t ω| < C.allowance c) ∧
  AwarenessRead E a i H C.target (mindActivity C.star i) C.activityError ω ∧
  FocusRead E a i H C.target (mindActivity C.star i) (C.activityError + C.eY) ω

end PoolReadCalibration

/-- A joint finite-error comparison pays the two failure bills by a union
bound on their actual events. No independent resets or noise are used. -/
theorem native_pair_read (floor : A674GeneralNoise.FloorOnly E)
    (a₁ a₂ : A) (i₁ : Fin (N a₁)) (i₂ : Fin (N a₂)) (H : ℝ≥0)
    (C₁ : PoolReadCalibration E a₁ i₁ H) (C₂ : PoolReadCalibration E a₂ i₂ H) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ C₁.enclosure ∩ C₂.enclosure ∧
      1 - min 1 (C₁.price + C₂.price) ≤ μ.real good ∧
      ∀ ω ∈ good, C₁.Read ω ∧ C₂.Read ω := by
  obtain ⟨G₁, hm₁, hs₁, hp₁, hg₁⟩ := C₁.native_read (floor.activity _ _) (floor.upper _ _)
  obtain ⟨G₂, hm₂, hs₂, hp₂, hg₂⟩ := C₂.native_read (floor.activity _ _) (floor.upper _ _)
  refine ⟨G₁ ∩ G₂, hm₁.inter hm₂, fun _ h ↦ ⟨hs₁ h.1, hs₂ h.2⟩, ?_,
    fun ω hω ↦ ⟨hg₁ ω hω.1, hg₂ ω hω.2⟩⟩
  have hU : μ.real (G₁ ∪ G₂) ≤ 1 := measureReal_le_one
  have hsum := measureReal_union_add_inter (μ := μ) (s := G₁) hm₂
  change 1 - C₁.price ≤ μ.real G₁ at hp₁
  change 1 - C₂.price ≤ μ.real G₂ at hp₂
  by_cases hq : C₁.price + C₂.price ≤ 1
  · rw [min_eq_right hq]
    linarith
  · rw [min_eq_left (le_of_not_ge hq), sub_self]
    exact measureReal_nonneg

omit [Countable J] in
/-- Native focus comparisons are strict only when the paid root brackets
separate. Random latency is never identified with the nominal held root. -/
theorem focus_read_order (a₁ a₂ : A) (i₁ : Fin (N a₁)) (i₂ : Fin (N a₂))
    (H : ℝ≥0) (K₁ K₂ x₁ x₂ err₁ err₂ : ℝ) (ω : Ω)
    (r₁ : FocusRead E a₁ i₁ H K₁ x₁ err₁ ω)
    (r₂ : FocusRead E a₂ i₂ H K₂ x₂ err₂ ω)
    (hx₁ : x₁ < max (E.observed.member a₁).reads.awarenessBar
      (E.observed.member a₁).reads.attentionBar - err₁)
    (hx₂ : x₂ < max (E.observed.member a₂).reads.awarenessBar
      (E.observed.member a₂).reads.attentionBar - err₂)
    (ha₁ : max (E.observed.member a₁).reads.awarenessBar
      (E.observed.member a₁).reads.attentionBar + err₁ < K₁)
    (ha₂ : max (E.observed.member a₂).reads.awarenessBar
      (E.observed.member a₂).reads.attentionBar + err₂ < K₂)
    (hH₁ : referenceLatency (E.observed.member a₁).activity.ν K₁ x₁
      (max (E.observed.member a₁).reads.awarenessBar (E.observed.member a₁).reads.attentionBar + err₁) ≤ H)
    (hH₂ : referenceLatency (E.observed.member a₂).activity.ν K₂ x₂
      (max (E.observed.member a₂).reads.awarenessBar (E.observed.member a₂).reads.attentionBar + err₂) ≤ H)
    (hsep : referenceLatency (E.observed.member a₁).activity.ν K₁ x₁
      (max (E.observed.member a₁).reads.awarenessBar (E.observed.member a₁).reads.attentionBar + err₁) <
      referenceLatency (E.observed.member a₂).activity.ν K₂ x₂
      (max (E.observed.member a₂).reads.awarenessBar (E.observed.member a₂).reads.attentionBar - err₂)) :
    ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧
      ((nativeClock E a₁ H ω true).search 0).event = some (t₁, i₁) ∧
      ((nativeClock E a₂ H ω true).search 0).event = some (t₂, i₂) := by
  obtain ⟨t₁, ht₁, he₁⟩ := r₁ hx₁ ha₁ hH₁
  obtain ⟨t₂, ht₂, he₂⟩ := r₂ hx₂ ha₂ hH₂
  exact ⟨t₁, t₂, ht₁.2.trans_lt (hsep.trans_le ht₂.1), he₁, he₂⟩

omit [Countable J] in
theorem awareness_read_order (a₁ a₂ : A) (i₁ : Fin (N a₁)) (i₂ : Fin (N a₂))
    (H : ℝ≥0) (K₁ K₂ x₁ x₂ err₁ err₂ : ℝ) (ω : Ω)
    (r₁ : AwarenessRead E a₁ i₁ H K₁ x₁ err₁ ω)
    (r₂ : AwarenessRead E a₂ i₂ H K₂ x₂ err₂ ω)
    (hx₁ : x₁ < (E.observed.member a₁).reads.awarenessBar - err₁)
    (hx₂ : x₂ < (E.observed.member a₂).reads.awarenessBar - err₂)
    (ha₁ : (E.observed.member a₁).reads.awarenessBar + err₁ < K₁)
    (ha₂ : (E.observed.member a₂).reads.awarenessBar + err₂ < K₂)
    (hH₁ : referenceLatency (E.observed.member a₁).activity.ν K₁ x₁
      ((E.observed.member a₁).reads.awarenessBar + err₁) ≤ H)
    (hH₂ : referenceLatency (E.observed.member a₂).activity.ν K₂ x₂
      ((E.observed.member a₂).reads.awarenessBar + err₂) ≤ H)
    (hsep : referenceLatency (E.observed.member a₁).activity.ν K₁ x₁
      ((E.observed.member a₁).reads.awarenessBar + err₁) <
      referenceLatency (E.observed.member a₂).activity.ν K₂ x₂
      ((E.observed.member a₂).reads.awarenessBar - err₂)) :
    ∃ t₁ t₂ : HorizonTime (H : ℝ), t₁ < t₂ ∧
      (E.observed.member a₁).reads.awarenessBar ≤ activityPath E a₁ i₁ ω t₁ ∧
      (E.observed.member a₂).reads.awarenessBar ≤ activityPath E a₂ i₂ ω t₂ ∧
      (∀ s : HorizonTime (H : ℝ), s < t₁ → activityPath E a₁ i₁ ω s <
        (E.observed.member a₁).reads.awarenessBar) ∧
      (∀ s : HorizonTime (H : ℝ), s < t₂ → activityPath E a₂ i₂ ω s <
        (E.observed.member a₂).reads.awarenessBar) := by
  obtain ⟨t₁, ht₁, hh₁, he₁, _⟩ := r₁ hx₁ ha₁ hH₁
  obtain ⟨t₂, ht₂, hh₂, he₂, _⟩ := r₂ hx₂ ha₂ hH₂
  exact ⟨t₁, t₂, ht₁.2.trans_lt (hsep.trans_le ht₂.1), hh₁, hh₂, he₁, he₂⟩

end
end MindFormal.A881CalibratedScan
