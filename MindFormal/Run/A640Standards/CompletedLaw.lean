import MindFormal.Run.A640Standards.MenuLaw
import MindFormal.Tools.A640Standards.HistoryRegret

set_option linter.style.header false

namespace MindFormal.A640Standards.NativeRows.EncounterProtocol
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (p : EncounterProtocol (Ω := Ω) (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (X := X))
  (π : Measure X) [IsProbabilityMeasure π]
  {C : A → Type*} [∀ i, Fintype (C i)]
  [∀ i, MeasurableSpace (C i)] [∀ i, MeasurableSingletonClass (C i)]
  (decode : (i : A) → Fin (N i) → Option (C i))

def completeRecords : Set (OfferRecord A N n V Λ Unit) :=
  p.actRead ⁻¹' {m | m.1=true ∧ ∀ i, menuRead decode m i≠none}

omit [Fintype A] [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] [∀ i, Fintype (C i)]
  [∀ i, MeasurableSingletonClass (C i)] [∀ i, MeasurableSpace (C i)] in
theorem completeRecords_measurable [Finite A] : MeasurableSet (p.completeRecords decode) := by
  let : Fintype A := Fintype.ofFinite A
  exact (Set.to_countable _).measurableSet.preimage p.actRead_measurable

def completedMeasure : Measure (OfferRecord A N n V Λ Unit) :=
  ProbabilityTheory.cond (p.kernel E ∘ₘ π) (p.completeRecords decode)

omit [∀ i, Fintype (C i)] [∀ i, MeasurableSingletonClass (C i)]
  [∀ i, MeasurableSpace (C i)] in
theorem completed_probability
    (positive : 0 < (p.kernel E ∘ₘ π).real (p.completeRecords decode)) :
    IsProbabilityMeasure (p.completedMeasure E π decode) := by
  apply cond_isProbabilityMeasure
  intro hz
  simp [measureReal_def,hz] at positive

def completeProfile (fallback : (i : A) → C i) :
    OfferRecord A N n V Λ Unit → ((i : A) → C i) :=
  fun r i ↦ (menuRead decode (p.actRead r) i).getD (fallback i)

omit [Fintype A] [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] [∀ i, Fintype (C i)]
  [∀ i, MeasurableSingletonClass (C i)] in
theorem completeProfile_measurable [Finite A] (fallback : (i : A) → C i) :
    Measurable (p.completeProfile decode fallback) := by
  let : Fintype A := Fintype.ofFinite A
  exact (measurable_of_countable (fun m : NativeMark A N Unit ↦
    fun i ↦ (menuRead decode m i).getD (fallback i))).comp p.actRead_measurable

def completedLaw (fallback : (i : A) → C i)
    (positive : 0 < (p.kernel E ∘ₘ π).real (p.completeRecords decode)) : MenuGames.Law A C where
  joint := choiceMass (p.completedMeasure E π decode) (p.completeProfile decode fallback)
  probability := by
    have := p.completed_probability E π decode positive
    exact choice_probability _ _ (p.completeProfile_measurable decode fallback)

end
end MindFormal.A640Standards.NativeRows.EncounterProtocol
