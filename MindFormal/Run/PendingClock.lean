import MindFormal.Run.NativePrompt
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- A time which is still pending in the finite native search precedes
the original global stopping clock. Censoring also covers a deferred slot. -/
theorem PhysicalGlobalData.pending_time_le (G : PhysicalGlobalData N n T Λ)
    (H : ℝ≥0) (c : Bool) (k : ℕ) (t : ℝ) (ht : t ≤ H)
    (hp : ∀ s i, ((G.native H c).search k).event = some (s,i) → t ≤ s) :
    (t.toNNReal : WithTop ℝ≥0) ≤ G.hitTime c k := by
  by_contra hn
  have hlt := lt_of_not_ge hn
  cases he : G.event c k with
  | none =>
    rw [PhysicalGlobalData.hitTime,he] at hlt
    change (⊤ : WithTop ℝ≥0) < t.toNNReal at hlt
    exact not_lt_of_ge le_top hlt
  | some q =>
    have hqt : q.1.toNNReal < t.toNNReal := by
      simpa only [PhysicalGlobalData.hitTime,he,Option.elim_some,WithTop.coe_lt_coe] using hlt
    have hqH : q.1 ≤ H :=
      (Real.le_coe_toNNReal q.1).trans
        (show (q.1.toNNReal : ℝ) ≤ H from
          NNReal.coe_le_coe.mpr (hqt.le.trans (Real.toNNReal_le_iff_le_coe.mpr ht)))
    have hs : ((G.native H c).search k).event = some q := by
      rw [physicalGlobal_native_event,physicalGlobal_event_eq,he]
      simp only [censorNativeEvent,ite_eq_left hqH]
    have hts := Real.toNNReal_mono (hp q.1 q.2 hs)
    exact (not_lt_of_ge hts) hqt

end
end MindFormal
