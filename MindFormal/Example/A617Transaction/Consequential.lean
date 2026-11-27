import MindFormal.Example.A617Transaction.Calendar
set_option linter.style.header false

namespace MindFormal.A617Transaction.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem nextIndex_eq {C : Type*} (h : FiniteActionHistory C) (k : ℕ)
    (hk : (h.val k).2 = Sum.inr ())
    (hb : ∀ j, j < k → (h.val j).2 ≠ Sum.inr ()) : RetainedClock.nextIndex h = k := by
  exact (Nat.find_eq_iff _).mpr ⟨hk, hb⟩

theorem calendar_history (R : PhysicalGlobalData 3 2 Unit (Fin 2))
    (hc : ∀ k : ℕ, R.event false k = some ((k:ℝ),1))
    (H : ℝ≥0) (k : ℕ) :
    ((R.toFinite H).coupledHistory false).val.val k =
      if (k:ℝ) ≤ H then ((k:ℝ),Sum.inl 1) else emptyActionSlot (Fin 3) := by
  rw [(physical_coupled_solution (R.toFinite H)).2 false]
  simp only [nativeActionHistory]
  have he := physicalGlobal_event_eq R H false k
  unfold PhysicalGlobalData.finiteEvent at he
  rw [he, hc k]
  by_cases hk : (k:ℝ) ≤ H <;> simp [censorNativeEvent, hk]

theorem calendar_past_count (R : PhysicalGlobalData 3 2 Unit (Fin 2))
    (hc : ∀ k : ℕ, R.event false k = some ((k:ℝ),1)) (k : ℕ) :
    RetainedClock.nextIndex (actionPast k ((R.toFinite k).coupledHistory false).val) = k := by
  apply nextIndex_eq
  · simp [actionPast, calendar_history R hc, emptyActionSlot]
  · intro j hj
    have hjR : (j:ℝ) < k := by exact_mod_cast hj
    simp [actionPast, calendar_history R hc, hj.le, hjR, emptyActionSlot]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Actual quote acts change the future primary input. At an integer
release the simultaneous act is excluded and precisely the k earlier
quotes are read. Both value-kind deliveries therefore change with parity. -/
theorem actual_input_parity {ε : ℝ} (hε : 0 < ε) (G : EquationGround Ω (Fin 5))
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ k : ℕ,
      (run hε G hG ω).input k 0 = 1+(k%2:ℕ) ∧
      (∀ i : Fin 3, i ≠ 0 → (run hε G hG ω).input k i = 1) := by
  let S := (data hε G hG).toPhysicalNoiseData
  filter_upwards [actual_calendar hε G hG, physicalBrownian_global_identification S]
    with ω hc hi k
  let R := run hε G hG ω
  have hcount := calendar_past_count R (fun j ↦ (hc j).2) k
  have hinput : R.input k = menu (⟨k%2, Nat.mod_lt _ (by decide)⟩ : Fin 2) := by
    change R.read (max (k:ℝ) 0)
      (actionPast (max (k:ℝ) 0) ((R.toFinite (k:ℝ).toNNReal).coupledHistory false).val) = _
    change (S.globalData ω).read (max (k:ℝ) 0)
      (actionPast (max (k:ℝ) 0) ((R.toFinite (k:ℝ).toNNReal).coupledHistory false).val) = _
    rw [hi.2.1]
    have hw (t : ℝ) (h : FiniteActionHistory (Fin 3)) : S.world t h ω = rawWorld t h ω := rfl
    rw [hw]
    have hk : (k:ℝ).toNNReal = (k:ℝ≥0) := Real.toNNReal_natCast k
    simp only [max_eq_left (Nat.cast_nonneg k)]
    unfold rawWorld PageFamily.inputRead
    congr 1
    apply Fin.ext
    change RetainedClock.nextIndex _ % 2 = k%2
    rw [hk]
    rw [hcount]
  rw [hinput]
  exact ⟨by simp [menu], fun i hi ↦ by simp [menu, hi]⟩

end
end MindFormal.A617Transaction.Symmetric
