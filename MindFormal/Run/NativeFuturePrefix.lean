import MindFormal.Run.HomogeneousRestart
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory RetainedClock
open scoped NNReal

variable {A : Type*} [Fintype A] [Nonempty A] {N n : A → ℕ}
  {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]

/-- Every reindexed future event is the corresponding original finite
event shifted by the cut. The index is computed from the original closed
prefix, independently of the later horizon. -/
theorem physicalGroupGlobal_future_event (D : PhysicalGroupGlobalData A N n T Λ)
    (L : ℝ≥0) (c : HorizonTime (L : ℝ)) (d : A × Bool) (k : ℕ) :
    ((((D.toFinite L).futureSchedule c d).search k).event) =
      (D.finiteEvent L d (nextIndex ((D.toFinite ⟨c,c.property.1⟩).history d).val + k)).map
        (fun p ↦ (p.1 - (c : ℝ), p.2)) := by
  rw [physicalGroupGlobal_closed_history D L c d]
  exact future_events ((D.toFinite L).observe (D.toFinite L).path d) c
    c.property.1 c.property.2 (fun _ ↦ by fun_prop) ((D.toFinite L).futureSchedule c d) k

/-- Truncating a continued native history is the history independently
continued to that shorter horizon. Both clocks retain endpoint events and
exclude events already in the entering closed prefix. -/
theorem physicalGroupGlobal_future_censor (D : PhysicalGroupGlobalData A N n T Λ)
    (c t H : ℝ≥0) (ht : t ≤ H) (d : A × Bool) :
    (((D.toFinite (c+t)).futureHistories
      ⟨c, c.coe_nonneg, by change (c : ℝ) ≤ c+t; linarith [t.coe_nonneg]⟩) d).val =
      censorHistory (t : WithTop ℝ≥0)
        ((((D.toFinite (c+H)).futureHistories
          ⟨c, c.coe_nonneg, by change (c : ℝ) ≤ c+H; linarith [H.coe_nonneg]⟩) d).val) := by
  let cs : HorizonTime ((c+t : ℝ≥0) : ℝ) :=
    ⟨c, c.coe_nonneg, by change (c : ℝ) ≤ c+t; linarith [t.coe_nonneg]⟩
  let cl : HorizonTime ((c+H : ℝ≥0) : ℝ) :=
    ⟨c, c.coe_nonneg, by change (c : ℝ) ≤ c+H; linarith [H.coe_nonneg]⟩
  have hcs : (⟨cs, cs.property.1⟩ : ℝ≥0) = c := Subtype.ext rfl
  apply Subtype.ext
  funext k
  rw [censorHistory_val]
  change (nativeActionHistory ((D.toFinite (c+t)).futureSchedule cs d)).val k =
    if slotTime ((nativeActionHistory ((D.toFinite (c+H)).futureSchedule cl d)).val k) ≤
      (t : WithTop ℝ≥0)
      then (nativeActionHistory ((D.toFinite (c+H)).futureSchedule cl d)).val k
      else emptyActionSlot _
  simp only [nativeActionHistory]
  rw [physicalGroupGlobal_future_event D (c+t) cs d k,
    physicalGroupGlobal_future_event D (c+H) cl d k]
  rw [hcs]
  dsimp only [cs, cl]
  rw [physicalGroupGlobal_event_censor D (c+t) (c+H) (add_le_add le_rfl ht)]
  cases he : D.finiteEvent (c+H) d (nextIndex ((D.toFinite c).history d).val + k) with
  | none => simp only [censorNativeEvent, Option.map_none, ite_self]
  | some p =>
    simp only [censorNativeEvent, Option.map_some, slotTime, WithTop.coe_le_coe,
      Real.toNNReal_le_iff_le_coe, NNReal.coe_add]
    have hc : p.1 ≤ (c : ℝ) + t ↔ p.1 - (c : ℝ) ≤ t := by
      constructor <;> intro h <;> linarith
    simp only [hc]
    split_ifs <;> rfl

end
end MindFormal
