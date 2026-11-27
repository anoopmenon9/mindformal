import MindFormal.Example.A617PaperConsumers.BankCommandTargets
import MindFormal.Run.A595Carried.FirstReturn
import MindFormal.Run.A617PaperConsumers.FirstAction
import MindFormal.Run.ResidualSearchShift

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.AcquiredBank
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem no_return_before {g f : ℝ → Fin 32 → ℝ} {H p t : ℝ}
    (S : NativeSchedule g f H p) (occupants : Occupants)
    (hno : ∀ k s i, (S.search k).event = some (s, i) → (ready : ℝ) ≤ s → t ≤ s)
    (i : Fin 32) : ¬ returned occupants (actionPast t (nativeActionHistory S)) i := by
  rintro ⟨c, ⟨k, hwindow, hlabel⟩, _⟩
  change (if ((nativeActionHistory S).val k).1 < t then
    (nativeActionHistory S).val k else emptyActionSlot (Fin 32)).2 = Sum.inl (address c)
    at hlabel
  split_ifs at hlabel with hkt
  · cases he : (S.search k).event with
    | none => simp [nativeActionHistory, he, emptyActionSlot] at hlabel
    | some v =>
      have hv : v.1 < t := by simpa only [nativeActionHistory, he] using hkt
      have hv0 : (ready : ℝ) ≤ v.1 := by
        simpa only [actionPast, nativeActionHistory, he, hv, ite_eq_left] using hwindow.1
      exact (not_lt_of_ge (hno k v.1 v.2 he hv0)) hv
  · simp [emptyActionSlot] at hlabel

variable {Ω : Type*} [MeasurableSpace Ω]
  (noise : ℝ) (hs : 0 < noise) (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) (H : ℝ≥0)
  (reverse : Bool) (q : Fin 11) (f : Occupants) (hf : OccupantsAllowed f) (ω : Ω)

local notation "E" => experimentWorld noise hs B hB H (world noise B reverse q f hf)
local notation "G" => StateExperiment.supportHistory
  (experimentWorld noise hs B hB H (world noise B reverse q f hf)) ω

theorem input_from_record (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 25) :
    (G).input t = received reverse q f (t, actionPast t
      (nativeActionHistory ((G).native 25 false))) := by
  rw [physicalGlobal_input_eq (G) 25 t ht]
  unfold PhysicalWorld.input
  rw [max_eq_left ht.1]
  change (if (E).own.data.toPhysicalNoiseData.Good ω then
    (E).world.world t (actionPast t (((G).toFinite 25).coupledHistory false).val) ω
    else 0) = _
  rw [ite_eq_left hω, A595Carried.finite_history_native]
  rfl

theorem actual_input_bound (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 25) (i : Fin 32) :
    (G).input t i ≤ 1 + ε := by
  rw [input_from_record noise hs B hB H reverse q f hf ω hω t ht]
  exact (received_bounds reverse q f hf _ i).2

theorem actual_query_input (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    {t : ℝ} (ht : t ∈ Ioc (ready : ℝ) 25)
    (hno : ∀ k s i, (((G).native 25 false).search k).event = some (s, i) →
      (ready : ℝ) ≤ s → t ≤ s) (i : Fin 32) :
    |(G).input t i - queryVector q i| ≤ ε := by
  rw [input_from_record noise hs B hB H reverse q f hf ω hω t
    ⟨ready.coe_nonneg.trans ht.1.le, ht.2⟩]
  have hn := no_return_before ((G).native 25 false) f hno i
  have ht0 : 0 < t := lt_of_le_of_lt ready.coe_nonneg ht.1
  simp only [received, not_le.mpr ht.1, hn, and_false, ht0, ↓reduceIte, add_zero,
    add_sub_cancel_left, abs_of_nonneg (feedback_bounds _ _).1]
  exact (feedback_bounds _ _).2

end
end MindFormal.A617PaperConsumers.Moving.AcquiredBank
