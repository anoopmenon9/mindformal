import MindFormal.Run.PhysicalGroup
import MindFormal.Run.CoupledHorizon
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory

variable {A : Type*} {H : ℝ} {N n : A → ℕ} {T Λ : A → Type*}
  [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]

/-- Restrict the joint world while retaining its full strict-past rule. -/
def PhysicalGroupWorld.prefix (W : PhysicalGroupWorld A H N) (s : HorizonTime H) :
    PhysicalGroupWorld A (s : ℝ) N where
  read := W.read
  measurable := W.measurable
  nonnegative := fun h hh a t ht ↦ W.nonnegative h hh a t ⟨ht.1, ht.2.trans s.property.2⟩
  bounded := by
    intro h hh a
    obtain ⟨U, hU, hb⟩ := W.bounded h hh a
    exact ⟨U, hU, fun t ht ↦ hb t ⟨ht.1, ht.2.trans s.property.2⟩⟩

/-- Restrict only the time domain of each primitive member and world. -/
def PhysicalGroupData.prefix (D : PhysicalGroupData A H N n T Λ) (s : HorizonTime H) :
    PhysicalGroupData A (s : ℝ) N n T Λ where
  horizon_nonneg := s.property.1
  member := fun a ↦ {
    data := (D.member a).data
    regular := (D.member a).regular
    rate_nonneg := (D.member a).rate_nonneg
    start := (D.member a).start
    driver := prefixPath s (D.member a).driver
    driver_zero := (D.member a).driver_zero
    driver_trace := fun t ↦ (D.member a).driver_trace (prefixTime s t)
    pause := (D.member a).pause
    pause_pos := (D.member a).pause_pos
    guard := (D.member a).guard
    score := (D.member a).score }
  world := D.world.prefix s

/-- Read a native clock on an arbitrary joint physical path. No equation
or native consistency is required to observe the candidate. -/
def PhysicalGroupData.observe (D : PhysicalGroupData A H N n T Λ)
    (x : (a : A) → C(HorizonTime H, PhysicalState (N a) (n a) (T a) (Λ a)))
    (c : A × Bool) :=
  nativeScheduleOfPaths
    (fun t ↦ (D.member c.1).guard c.2 ((x c.1).IccExtend D.horizon_nonneg t))
    (fun t ↦ (D.member c.1).score c.2 ((x c.1).IccExtend D.horizon_nonneg t))
    H ((D.member c.1).pause c.2) ((D.member c.1).pause_pos c.2) (fun _ ↦ by fun_prop)

/-- The native histories observed on the restricted candidate. -/
def PhysicalGroupData.prefixHistories (D : PhysicalGroupData A H N n T Λ)
    (s : HorizonTime H)
    (x : (a : A) → C(HorizonTime H, PhysicalState (N a) (n a) (T a) (Λ a))) :
    FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) :=
  fun c ↦ ⟨nativeActionHistory ((D.prefix s).observe (fun a ↦ prefixPath s (x a)) c),
    nativeActionHistory_chronological _⟩

variable [Fintype A] [Nonempty A]

omit [Fintype A] [Nonempty A] in
/-- Every arbitrary group solution restricts to a solution on each smaller
closed horizon. World and unfinished pulse agreement before the endpoint
are derived from censoring every member's native records. -/
theorem physical_group_prefix_solution (D : PhysicalGroupData A H N n T Λ)
    (s : HorizonTime H)
    (x : (a : A) → C(HorizonTime H, PhysicalState (N a) (n a) (T a) (Λ a)))
    (h : FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1))
    (hx : PhysicalGroupSolution D x h) :
    PhysicalGroupSolution (D.prefix s) (fun a ↦ prefixPath s (x a))
      (D.prefixHistories s x) := by
  have hp (c : A × Bool) :
      actionPast s (h c).val = actionPast s (D.prefixHistories s x c).val :=
    physical_prefix_history_past (D.single h c.1) s (x c.1)
      (fun d ↦ h (c.1, d)) (hx c.1).2 c.2
  intro a
  have hs := physicalSolution_prefix D.horizon_nonneg (D.member a).data _ _
    (D.member a).start.val (D.member a).driver (physicalPathValue (x a)) (hx a).1 s
  refine ⟨?_, fun _ ↦ rfl⟩
  apply physicalSolution_data_before_transfer s.property.1 (D.member a).data _ _ _ _
    ?_ (fun t ht ↦ historyPulse_before _ _ _ (hp (a, true)) ht.2)
    (D.member a).start.val (prefixPath s (D.member a).driver)
    (prefixPath s (physicalPathValue (x a))) hs
  intro t ht
  rw [physical_group_input, physical_group_input]
  simp only [max_eq_left ht.1]
  change D.world.read t _ a = D.world.read t _ a
  congr 1
  funext b
  have he := congrArg (actionPast t) (hp (b, false))
  simpa only [actionPast_comp, min_eq_left ht.2.le] using he

/-- Independently assembled group solutions agree on every smaller
horizon, in all physical coordinates and all observed native histories.
Only primitive group data are supplied. -/
theorem physical_group_horizon (D : PhysicalGroupData A H N n T Λ)
    (s : HorizonTime H) :
    (fun a ↦ prefixPath s (D.path a)) = (D.prefix s).path ∧
      D.prefixHistories s D.path = (D.prefix s).history := by
  have he := physical_group_unique (D.prefix s) _ _
    (physical_group_prefix_solution D s D.path D.history (physical_group_solution D))
  exact ⟨he.2, he.1⟩

/-- Every slot, including its mark and an endpoint hit, of the shorter
constructed group is the censored corresponding slot of the longer group. -/
theorem physical_group_horizon_records (D : PhysicalGroupData A H N n T Λ)
    (s : HorizonTime H) (c : A × Bool) (j : ℕ) :
    (((D.prefix s).observe (D.prefix s).path c).search j).event =
      censorNativeEvent s ((D.observe D.path c).search j).event := by
  rw [← (physical_group_horizon D s).1]
  apply native_schedule_local_censor _ _ s.property.2
  · intro t ht
    exact congrArg ((D.member c.1).guard c.2)
      (prefixPath_extend D.horizon_nonneg s (D.path c.1) t ht)
  · intro t ht
    exact congrArg ((D.member c.1).score c.2)
      (prefixPath_extend D.horizon_nonneg s (D.path c.1) t ht)

end
end MindFormal
