import MindFormal.Run.A630NativeMargins.Records
import MindFormal.Tools.A630NativeMargins.Serial

set_option linter.style.header false

namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : ObservedContinuation μ ℱ A N n V Λ J)

/-- A serial task places its d required selections at increasing actual
focus slots. Other selections may intervene. Completion is read from IV's
actual record, rather than a supplied sequence satisfying a spacing axiom. -/
theorem native_serial_depth (H : ℝ≥0) (ω : Ω) (a : A) {d : ℕ}
    (hd : 0 < d) (slot : Fin d → ℕ) (ordered : StrictMono slot)
    (t : ℝ) (label : Fin (N a))
    (completed : (r.records H ω a true).val.val (slot ⟨d - 1, by omega⟩) =
      (t, Sum.inl label)) :
    ((d - 1 : ℕ) : ℝ) * (r.member a).pause true ≤ t := by
  have hlower : ∀ k (hk : k < d), k ≤ slot ⟨k,hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hi := ih (by omega)
      have hs := ordered (show (⟨k, by omega⟩ : Fin d) < ⟨k+1,hk⟩ from by simp)
      omega
  have he : (r.nativeSearch H ω a true (slot ⟨d - 1, by omega⟩)).event =
      some (t,label) := by
    rw [r.native_record_slot] at completed
    cases h : (r.nativeSearch H ω a true (slot ⟨d - 1, by omega⟩)).event with
    | none => simp [h,emptyActionSlot] at completed
    | some p => simpa [h,Prod.ext_iff] using completed
  have ht := native_event_time_lower (r.nativeSchedule H ω a true)
    (slot ⟨d - 1, by omega⟩) t label he
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hlower (d - 1) (by omega))
    (r.pause_positive a true).le).trans ht

end
end MindFormal.A630NativeMargins
