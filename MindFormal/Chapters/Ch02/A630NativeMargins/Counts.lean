import MindFormal.Chapters.Ch02.A630NativeMargins.Margins
import MindFormal.Chapters.Ch02.NativeCountTransfer
import MindFormal.Run.A630NativeMargins.Corridor

set_option linter.style.header false

namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory GroupsWorld A678NativeEncounter
open scoped NNReal
attribute [local instance] Classical.propDecidable

def intervalCount {I T : Type*} (items : Finset I) (times : Set T)
    (x : T → I → ℝ) (level : ℝ) : ℕ :=
  (items.filter fun i ↦ ∀ t ∈ times, level ≤ x t i).card

theorem interval_count_sandwich {I T : Type*} (items : Finset I) (times : Set T)
    (x ref : T → I → ℝ) {level err : ℝ}
    (distance : ∀ t ∈ times, ∀ i ∈ items, |x t i - ref t i| ≤ err) :
    intervalCount items times ref (level + err) ≤ intervalCount items times x level ∧
      intervalCount items times x level ≤ intervalCount items times ref (level - err) := by
  constructor
  · apply Finset.card_le_card
    intro i hi
    obtain ⟨hi, hl⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨hi, fun t ht ↦ ?_⟩
    have he := (abs_le.mp (distance t ht i hi)).1
    have hh := hl t ht
    linarith
  · apply Finset.card_le_card
    intro i hi
    obtain ⟨hi, hl⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨hi, fun t ht ↦ ?_⟩
    have he := (abs_le.mp (distance t ht i hi)).2
    have hh := hl t ht
    linarith

/-- For a nonempty compact interval and a continuous read the infimum
formulation in RP13 is precisely the pointwise staying-above count. -/
theorem interval_inf_iff {T : Type*} (S : Set T) (f : T → ℝ) (level : ℝ)
    (nonempty : S.Nonempty) (bounded : BddBelow (f '' S)) :
    level ≤ sInf (f '' S) ↔ ∀ t ∈ S, level ≤ f t := by
  rw [le_csInf_iff bounded (nonempty.image f)]
  simp only [forall_mem_image]

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

omit [Finite J] in
/-- RP13's two interval counts and exact-count test on the actual full
native experiment, conditional on the common RP10 corridor. Singleton
time sets give read counts; an empty content set gives zero. Equality at
the threshold is retained in both directions. The probability bill is
the one corridor bill, including when both bounds certify an exact count. -/
theorem counts_on_corridor
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (H : ℝ≥0) (reference : Ω → MarginView (N := N) (n := n) (V := V) H)
    (good : Set Ω) {failure ex ev eo ey : ℝ} (mass : 1 - failure ≤ μ.real good)
    (corridor : ∀ ω ∈ good, ViewClose (stateView E (groupPath E H ω))
      (reference ω) ex ev eo ey)
    (items : Finset (Item (N := N))) (times : Set (HorizonTime H)) (level : ℝ) :
    1 - failure ≤ μ.real {ω |
      let lower := intervalCount items times (reference ω).activity (level + ex)
      let upper := intervalCount items times (reference ω).activity (level - ex)
      let count := intervalCount items times (stateView E (groupPath E H ω)).activity level
      lower ≤ count ∧ count ≤ upper ∧ (lower = upper → count = lower)} := by
  apply mass.trans
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  obtain ⟨hl, hu⟩ := interval_count_sandwich items times _ (reference ω).activity
    (fun t _ i _ ↦ (corridor ω hω).1 t i) (level := level)
  exact ⟨hl, hu, fun he ↦ le_antisymm (hu.trans_eq he.symm) hl⟩

omit [Finite J] in
/-- RP13's four-error net growth of a lead between two reads on the same
complete continuation. This is an endpoint comparison; it supplies no
monotonicity assertion about the continuously noisy intervening path. -/
theorem lead_on_corridor
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    {H : ℝ≥0} (reference : Ω → MarginView (N := N) (n := n) (V := V) H)
    (good : Set Ω) {failure ex ev eo ey : ℝ} (mass : 1 - failure ≤ μ.real good)
    (corridor : ∀ ω ∈ good, ViewClose (stateView E (groupPath E H ω))
      (reference ω) ex ev eo ey)
    (i j : Item (N := N)) (s t : HorizonTime H)
    (growth : ∀ ω ∈ good, 4 * ex <
      ((reference ω).activity t i - (reference ω).activity t j) -
        ((reference ω).activity s i - (reference ω).activity s j)) :
    1 - failure ≤ μ.real {ω |
      (stateView E (groupPath E H ω)).activity s i -
        (stateView E (groupPath E H ω)).activity s j <
      (stateView E (groupPath E H ω)).activity t i -
        (stateView E (groupPath E H ω)).activity t j} := by
  apply mass.trans
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  change (stateView E (groupPath E H ω)).activity s i -
    (stateView E (groupPath E H ω)).activity s j <
    (stateView E (groupPath E H ω)).activity t i -
    (stateView E (groupPath E H ω)).activity t j
  have hc := (corridor ω hω).1
  have hsi := (abs_le.mp (hc s i)).2
  have hsj := (abs_le.mp (hc s j)).1
  have hti := (abs_le.mp (hc t i)).1
  have htj := (abs_le.mp (hc t j)).2
  have hg := growth ω hω
  linarith

/-- The RP13 interval and exact read counts with the common event derived
from the complete local input, original-row and full-writer budget. -/
@[clause "02.20" 5]
theorem result_02_20_5_counts_L636
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    {H : ℝ≥0} (C : CorridorBudget E H)
    (items : Finset (Item (N := N))) (times : Set (HorizonTime H)) (level : ℝ) :
    1 - C.failure ≤ μ.real {ω |
      let lower := intervalCount items times (stateView E (C.reference.path ω)).activity
        (level + C.error)
      let upper := intervalCount items times (stateView E (C.reference.path ω)).activity
        (level - C.error)
      let count := intervalCount items times (stateView E (groupPath E H ω)).activity level
      lower ≤ count ∧ count ≤ upper ∧ (lower = upper → count = lower)} :=
  counts_on_corridor E H _ C.good C.good_mass (fun _ hω ↦ C.good_close hω) items times level

/-- RP13's endpoint lead growth is protected by four activity errors,
without asserting monotonicity between the two reads. The probability
event is constructed, rather than postulated, from the complete budget. -/
@[clause "02.20" 5]
theorem result_02_20_5_lead_L636
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    {H : ℝ≥0} (C : CorridorBudget E H) (i j : Item (N := N)) (s t : HorizonTime H)
    (growth : ∀ ω ∈ C.inputEnclosure, 4 * C.error <
      ((stateView E (C.reference.path ω)).activity t i -
        (stateView E (C.reference.path ω)).activity t j) -
      ((stateView E (C.reference.path ω)).activity s i -
        (stateView E (C.reference.path ω)).activity s j)) :
    1 - C.failure ≤ μ.real {ω |
      (stateView E (groupPath E H ω)).activity s i -
        (stateView E (groupPath E H ω)).activity s j <
      (stateView E (groupPath E H ω)).activity t i -
        (stateView E (groupPath E H ω)).activity t j} :=
  lead_on_corridor E _ C.good C.good_mass (fun _ hω ↦ C.good_close hω) i j s t
    (fun _ hω ↦ growth _ (C.good_subset hω))

end
end MindFormal.A630NativeMargins
