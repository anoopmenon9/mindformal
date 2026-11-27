import MindFormal.Chapters.Ch17.A654StandardsWhole.Sweep
import MindFormal.Run.A654StandardsWhole.Record
import MindFormal.Tools.A654StandardsWhole.RecordPrice

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A654StandardsWhole
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory CalibrationTransfer
open A640Standards A640Standards.NativeRows
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω A J X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] [Finite J] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (S : SweepData (N := N) (n := n) (V := V) (Λ := Λ) hB)

def sweepAfterSet (d : Bool) : Set (OfferRecord A N n V Λ Unit) :=
  {r | if d then recordActivity (S.player d) (S.after d).val.toNNReal (S.port d) r < S.bar
    else S.bar ≤ recordActivity (S.player d) (S.after d).val.toNNReal (S.port d) r}

omit [Finite J] in
theorem sweepAfterSet_measurable (d : Bool) : MeasurableSet (sweepAfterSet S d) := by
  cases d
  · exact measurableSet_le measurable_const (recordActivity_measurable _ _ _)
  · exact measurableSet_lt (recordActivity_measurable _ _ _) measurable_const

def sweepAfterObservable (d : Bool) : OfferRecord A N n V Λ Unit → ℝ :=
  (sweepAfterSet S d).indicator (fun _ ↦ 1)

omit [Finite J] in
theorem sweepAfterObservable_measurable (d : Bool) :
    Measurable (sweepAfterObservable S d) :=
  measurable_const.indicator (sweepAfterSet_measurable S d)

omit [Finite J] in
theorem sweepAfterObservable_bounds (d : Bool) (r : OfferRecord A N n V Λ Unit) :
    sweepAfterObservable S d r ∈ Icc (0 : ℝ) 1 := by
  by_cases hr : r ∈ sweepAfterSet S d <;> simp [sweepAfterObservable,hr]

variable (p : EncounterProtocol (Ω := Ω) (A := A) (N := N) (n := n)
  (V := V) (Λ := Λ) (X := X))

theorem sweep_record_failure {H : ℝ≥0}
    (entry_zero : p.entry = fun _ ↦ 0)
    (exit_H : p.exit = fun _ ↦ (H : WithTop ℝ≥0))
    (horizon : ∀ d, S.H d ≤ H) (d : Bool) :
    (p.kernel (S.E d) ∘ₘ μ.map p.enter).real (sweepAfterSet S d)ᶜ ≤ sweepBill S := by
  obtain ⟨good,hm,hp,_,hr,_⟩ := sweep_transfer S
  rw [actualRecord_law (S.E d) p,map_measureReal_apply
    (actualRecord_measurable (S.E d) p) (sweepAfterSet_measurable S d).compl]
  have hsub : actualRecord (S.E d) p ⁻¹' (sweepAfterSet S d)ᶜ ⊆ goodᶜ := by
    intro ω hbad hgood
    apply hbad
    unfold sweepAfterSet
    change if d then recordActivity (S.player d) (S.after d).val.toNNReal (S.port d)
        (actualRecord (S.E d) p ω) < S.bar else
      S.bar ≤ recordActivity (S.player d) (S.after d).val.toNNReal (S.port d)
        (actualRecord (S.E d) p ω)
    rw [recordActivity_actual (S.E d) p
      ((Real.toNNReal_le_iff_le_coe.mpr (S.after d).property.2).trans (horizon d))
        entry_zero exit_H]
    exact (hr ω hgood d).2.1
  have hh := measureReal_mono (μ := μ) hsub
  have hc := probReal_add_probReal_compl (μ := μ) hm
  linarith

/-- Both native sweep failures are retained after the same completion
conditioning. The test is a bounded function of that complete record. -/
theorem sweep_record_price {H : ℝ≥0}
    (entry_zero : p.entry = fun _ ↦ 0)
    (exit_H : p.exit = fun _ ↦ (H : WithTop ℝ≥0))
    (horizon : ∀ d, S.H d ≤ H) {D : A → Type*}
    [∀ a, MeasurableSpace (D a)] [∀ a, MeasurableSingletonClass (D a)]
    (decode : (a : A) → Fin (N a) → Option (D a)) (d : Bool)
    (positive : 0 < (p.kernel (S.E d) ∘ₘ μ.map p.enter).real (p.completeRecords decode)) :
    |(∫ r, sweepAfterObservable S d r ∂(p.completedMeasure (S.E d)
        (μ.map p.enter) decode))-1| ≤ sweepBill S /
      (p.kernel (S.E d) ∘ₘ μ.map p.enter).real (p.completeRecords decode) := by
  let ρ := p.kernel (S.E d) ∘ₘ μ.map p.enter
  have := p.completed_probability (S.E d) (μ.map p.enter) decode positive
  simpa only [zero_add] using expectation_from_event
    (p.completedMeasure (S.E d) (μ.map p.enter) decode)
    (sweepAfterObservable S d) (sweepAfterObservable_measurable S d)
    (sweepAfterObservable_bounds S d) (by norm_num : (1 : ℝ) ∈ Icc 0 1)
    (by norm_num : (0 : ℝ) ≤ 0) (sweepAfterSet S d) (sweepAfterSet_measurable S d)
    (conditional_failure ρ (p.completeRecords decode) (sweepAfterSet S d)ᶜ
      (p.completeRecords_measurable decode) positive
      (sweep_record_failure S p entry_zero exit_H horizon d))
    (fun r hr ↦ by simp [sweepAfterObservable,hr])

end
end MindFormal.A654StandardsWhole
