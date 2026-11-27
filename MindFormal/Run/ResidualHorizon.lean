import MindFormal.Run.ResidualGroupUniqueness
import MindFormal.Run.PhysicalGroupHorizon
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory

variable {A : Type*} {H : ℝ} {N n : A → ℕ} {T Λ : A → Type*}
  [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]

/-- Restriction preserves the entering physical arrays, unfinished
pulses and both release clocks; only the horizon and driver are restricted. -/
def ResidualGroupData.prefix (D : ResidualGroupData A H N n T Λ) (s : HorizonTime H) :
    ResidualGroupData A (s : ℝ) N n T Λ where
  equations := D.equations.prefix s
  pulseRemaining := D.pulseRemaining
  releaseRemaining := D.releaseRemaining

/-- The native observations of a restricted candidate are exactly its
closed censored observations, including a hit at the smaller endpoint. -/
theorem residual_observe_prefix (D : ResidualGroupData A H N n T Λ)
    (s : HorizonTime H)
    (x : (a : A) → C(HorizonTime H, PhysicalState (N a) (n a) (T a) (Λ a)))
    (c : A × Bool) (k : ℕ) :
    (((D.prefix s).observe (fun a ↦ prefixPath s (x a)) c).search k).event =
      censorNativeEvent s ((D.observe x c).search k).event := by
  apply native_schedule_local_censor _ _ s.property.2
  · intro t ht
    change min ((D.equations.member c.1).guard c.2
      ((prefixPath s (x c.1)).IccExtend s.property.1 t))
        (fun _ ↦ t - (D.releaseRemaining c : ℝ)) = _
    rw [prefixPath_extend D.equations.horizon_nonneg s (x c.1) t ht]
    rfl
  · intro t ht
    exact congrArg ((D.equations.member c.1).score c.2)
      (prefixPath_extend D.equations.horizon_nonneg s (x c.1) t ht)

/-- Construct the shorter native histories by observing the restricted
physical candidate; no agreement between coupled solutions is supplied. -/
def ResidualGroupData.prefixHistories (D : ResidualGroupData A H N n T Λ)
    (s : HorizonTime H)
    (x : (a : A) → C(HorizonTime H, PhysicalState (N a) (n a) (T a) (Λ a))) :
    FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) :=
  fun c ↦ ⟨nativeActionHistory ((D.prefix s).observe (fun a ↦ prefixPath s (x a)) c),
    nativeActionHistory_chronological _⟩

/-- Censoring the candidate's native records preserves every strict
past needed by the world and the unfinished pulse before the cut. -/
theorem residual_prefix_history_past (D : ResidualGroupData A H N n T Λ)
    (s : HorizonTime H)
    (x : (a : A) → C(HorizonTime H, PhysicalState (N a) (n a) (T a) (Λ a)))
    (h : FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1))
    (hr : ∀ c, (h c).val = nativeActionHistory (D.observe x c)) :
    ∀ c, actionPast s (h c).val = actionPast s (D.prefixHistories s x c).val := by
  intro c
  rw [hr c]
  apply native_history_past_congr
  · intro j t i he ht
    rw [residual_observe_prefix D s x c j]
    exact (censorNativeEvent_some _ _ _).mpr ⟨he, ht.le⟩
  · intro j t i he _
    rw [residual_observe_prefix D s x c j] at he
    exact ((censorNativeEvent_some _ _ _).mp he).1

/-- Restricting a residual solution gives the full reflected residual
equation and its own native clocks on the shorter horizon. -/
theorem residual_group_prefix_solution (D : ResidualGroupData A H N n T Λ)
    (s : HorizonTime H)
    (x : (a : A) → C(HorizonTime H, PhysicalState (N a) (n a) (T a) (Λ a)))
    (h : FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1))
    (hx : ResidualGroupSolution D x h) :
    ResidualGroupSolution (D.prefix s) (fun a ↦ prefixPath s (x a))
      (D.prefixHistories s x) := by
  have hp := residual_prefix_history_past D s x h hx.2
  refine ⟨fun a ↦ ?_, fun _ ↦ rfl⟩
  have hs := physicalSolution_prefix D.equations.horizon_nonneg
    (D.equations.member a).data _ _ (D.equations.member a).start.val
    (D.equations.member a).driver (physicalPathValue (x a)) (hx.1 a) s
  apply physicalSolution_data_before_transfer s.property.1
    (D.equations.member a).data _ _ _ _ ?_ ?_
    (D.equations.member a).start.val (prefixPath s (D.equations.member a).driver)
    (prefixPath s (physicalPathValue (x a))) hs
  · intro t ht
    rw [ResidualGroupData.input, ResidualGroupData.input,
      physical_group_input, physical_group_input]
    simp only [max_eq_left ht.1]
    change D.equations.world.read t _ a = D.equations.world.read t _ a
    congr 1
    funext b
    have he := congrArg (actionPast t) (hp (b,false))
    simpa only [actionPast_comp, min_eq_left ht.2.le] using he
  · intro t ht
    exact residualPulse_before _ _ _ _ (hp (a,true)) ht.2

variable [Fintype A] [Nonempty A]

/-- Residual uniqueness proves horizon consistency of physical paths
and timed native records, with retained pulses and releases unchanged. -/
theorem residual_group_horizon (D : ResidualGroupData A H N n T Λ)
    (s : HorizonTime H) :
    (fun a ↦ prefixPath s (D.path a)) = (D.prefix s).path ∧
      D.prefixHistories s D.path = (D.prefix s).history := by
  have he := residual_group_unique (D.prefix s) _ _
    (residual_group_prefix_solution D s D.path D.history (residual_group_full_solution D))
  exact ⟨he.2, he.1⟩

/-- Every shorter native event is the closed censoring of the longer
event. This is the causality needed for a bounded completion time. -/
theorem residual_group_horizon_records (D : ResidualGroupData A H N n T Λ)
    (s : HorizonTime H) (c : A × Bool) (k : ℕ) :
    (((D.prefix s).observe (D.prefix s).path c).search k).event =
      censorNativeEvent s ((D.observe D.path c).search k).event := by
  rw [← (residual_group_horizon D s).1]
  exact residual_observe_prefix D s D.path c k

end
end MindFormal
