import MindFormal.Run.GroupRetainedState
import MindFormal.Tools.IntegralShift
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {A : Type*} [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]

/-- The actual heterogeneous group equation restarts at every time from
each member's actual state, with its source increments and translated full
forcing. The forcing here still reads the actual continuing world and native
records; this is the integral identity, not a fresh-source construction of them. -/
theorem physicalGroup_equation_shift {H : ℝ} (D : PhysicalGroupData A H N n T Λ)
    (a : A) (s : HorizonTime H) :
    let x := physicalPathValue (D.path a)
    let P := D.single D.history a
    let f := fun t ↦ assembledDrift P.data
      (P.world.input (D.history (a, false)).val t)
      (historyPulse (P.pause true) (D.history (a, true)).val t)
      (x.IccExtend D.horizon_nonneg t)
    ∃ hf : IntervalIntegrable f volume 0 H,
      reflectedForcing (sub_nonneg.mpr s.property.2) mindFloor (fun t ↦ f (s + t))
        (forcing_shift_integrable D.horizon_nonneg s f hf)
        (x s) (shiftDriver s P.driver) = shiftPath s x := by
  dsimp only
  obtain ⟨_, _, hi, he⟩ := (physical_group_solution D a).1
  refine ⟨hi, ?_⟩
  have h := reflectedForcing_shift D.horizon_nonneg s mindFloor _ hi
    (D.member a).start.val (D.member a).driver
  erw [he] at h
  exact h

/-- Every event retained at s remains the identical marked event on any
longer horizon. In particular its native successor release is still event
time plus that member's own pause, for both focus and action clocks. -/
theorem physicalGroup_retained_release (G : PhysicalGroupGlobalData A N n T Λ)
    {s H : ℝ≥0} (hs : s ≤ H) (c : A × Bool) (j : ℕ)
    {u : ℝ} {i : Fin (N c.1)} (he : G.finiteEvent s c j = some (u, i)) :
    G.finiteEvent H c j = some (u, i) ∧
      ((G.toFinite H).observe (G.toFinite H).path c).release (j + 1) = u + G.pause c.1 c.2 := by
  have hc := physicalGroupGlobal_event_censor G s H hs c j
  rw [he] at hc
  have hH := ((censorNativeEvent_some _ _ _).mp hc.symm).1
  exact ⟨hH, ((G.toFinite H).observe (G.toFinite H).path c).next_release j u i hH⟩

/-- A retained focus continues to act until its original expiration,
even after the encounter time. No reset to an empty entering pulse is valid.
The inequalities select the live part of this actual retained event. -/
theorem physicalGroup_pending_focus (G : PhysicalGroupGlobalData A N n T Λ)
    {s t : ℝ≥0} (hst : s ≤ t) (a : A) (j : ℕ)
    {u : ℝ} {i : Fin (N a)} (he : G.finiteEvent s (a, true) j = some (u, i))
    (ht : (t : ℝ) < u + G.pause a true) :
    historyPulse (G.pause a true) ((G.toFinite t).history (a, true)).val t i = 1 := by
  have hlong := (physicalGroup_retained_release G hst (a, true) j he).1
  have hu := (((G.toFinite s).observe (G.toFinite s).path (a, true)).search j).attained
    u i he |>.2.1
  rw [(physical_group_solution (G.toFinite t) a).2 true]
  erw [historyPulse_native]
  unfold nativeFocusPulse
  apply ite_eq_left
  exact ⟨j, u, hlong, hu.trans hst, ht⟩

end
end MindFormal
