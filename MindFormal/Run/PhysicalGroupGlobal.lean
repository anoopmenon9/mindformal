import MindFormal.Run.PhysicalGroupHorizon
import MindFormal.Tools.HorizonGluing
import MindFormal.Equations.NativeReads
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology
attribute [local instance] Classical.propDecidable

/-- Primitive all-time data for the same heterogeneous group. Each finite
restriction is the existing PhysicalGroupData construction. The joint world
reads strict-past actions; coefficients and both native clocks are per member.
The additive driver slot can carry any continuous innovation, so the pathwise
construction does not specialize its source law. -/
structure PhysicalGroupGlobalData (A : Type*) (N n : A → ℕ) (T Λ : A → Type*)
    [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)] where
  data : (a : A) → MindDriftData (Fin (N a)) (n a) (T a) (Λ a)
  regular : ∀ a, PhysicalCoefficientRegularity (data a)
  rate_nonneg : ∀ a l, 0 ≤ (data a).rate l
  start : (a : A) → PhysicalState (N a) (n a) (T a) (Λ a)
  driver : (a : A) → C(ℝ≥0, MindState (Fin (N a)) (n a) (T a) (Λ a))
  driver_zero : ∀ a, driver a 0 = 0
  driver_trace : ∀ a t i l, mindTrace (driver a t) i l = 0
  read : ℝ → ((a : A) → FiniteActionHistory (Fin (N a))) → (a : A) → Fin (N a) → ℝ
  measurable : ∀ h : (a : A) → FiniteActionHistory (Fin (N a)),
    (∀ a, ChronologicalHistory (h a)) → ∀ a,
    Measurable (fun t : ℝ ↦ read (max t 0) (fun b ↦ actionPast (max t 0) (h b)) a)
  nonnegative : ∀ h : (a : A) → FiniteActionHistory (Fin (N a)),
    (∀ a, ChronologicalHistory (h a)) → ∀ a t, 0 ≤ t →
    0 ≤ read t (fun b ↦ actionPast t (h b)) a
  bounded : ∀ h : (a : A) → FiniteActionHistory (Fin (N a)),
    (∀ a, ChronologicalHistory (h a)) → ∀ a H, 0 ≤ H →
    ∃ U : ℝ, 0 ≤ U ∧ ∀ t ∈ Icc 0 H, ‖read t (fun b ↦ actionPast t (h b)) a‖ ≤ U
  pause : A → Bool → ℝ
  pause_pos : ∀ a c, 0 < pause a c
  reads : (a : A) → PhysicalNativeReads (N a) (n a) (T a)

variable {A : Type*} {N n : A → ℕ} {T Λ : A → Type*}
  [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]

/-- Install the primitive data on a finite horizon in the single group
constructor. No horizon compatibility or native consistency is supplied. -/
def PhysicalGroupGlobalData.toFinite (G : PhysicalGroupGlobalData A N n T Λ) (H : ℝ≥0) :
    PhysicalGroupData A (H : ℝ) N n T Λ where
  horizon_nonneg := H.property
  member := fun a ↦ {
    data := G.data a
    regular := G.regular a
    rate_nonneg := G.rate_nonneg a
    start := G.start a
    driver := ⟨fun t ↦ G.driver a ⟨t, t.property.1⟩, by fun_prop⟩
    driver_zero := G.driver_zero a
    driver_trace := fun t ↦ G.driver_trace a ⟨t, t.property.1⟩
    pause := G.pause a
    pause_pos := G.pause_pos a
    guard := (G.reads a).guards
    score := fun c ↦ (G.reads a).scores c }
  world := {
    read := G.read
    measurable := G.measurable
    nonnegative := fun h hh a t ht ↦ G.nonnegative h hh a t ht.1
    bounded := fun h hh a ↦ G.bounded h hh a H H.property }

variable [Fintype A] [Nonempty A]

/-- Independently solved finite group paths agree on every common prefix.
All differing dimensions, worlds, drivers and native clocks are retained. -/
theorem physicalGroupGlobal_finite_path_compatible (G : PhysicalGroupGlobalData A N n T Λ)
    (H K : ℝ≥0) (h : H ≤ K) (a : A) :
    prefixPath ⟨H, H.property, h⟩ ((G.toFinite K).path a) = (G.toFinite H).path a := by
  exact congrFun (physical_group_horizon (G.toFinite K) ⟨H, H.property, h⟩).1 a

/-- The actual global member path glued from the group's unique finite
solutions. It is not a separately supplied single-mind path. -/
def PhysicalGroupGlobalData.path (G : PhysicalGroupGlobalData A N n T Λ) (a : A) :
    C(ℝ≥0, PhysicalState (N a) (n a) (T a) (Λ a)) :=
  horizonGluedPath (fun H ↦ (G.toFinite H).path a)
    (fun H K h ↦ physicalGroupGlobal_finite_path_compatible G H K h a)

/-- Every finite restriction of the constructed global group is its
independently constructed native finite run, with endpoint hits retained. -/
theorem physicalGroupGlobal_path_eq (G : PhysicalGroupGlobalData A N n T Λ)
    (H t : ℝ≥0) (ht : t ≤ H) (a : A) :
    G.path a t = (G.toFinite H).path a ⟨t, t.property, ht⟩ := by
  exact horizonGluedValue_eq _
    (fun H K h ↦ physicalGroupGlobal_finite_path_compatible G H K h a) H t ht

/-- The actual native optional timed event on a finite group horizon. -/
def PhysicalGroupGlobalData.finiteEvent (G : PhysicalGroupGlobalData A N n T Λ)
    (H : ℝ≥0) (c : A × Bool) (j : ℕ) : Option (ℝ × Fin (N c.1)) :=
  (((G.toFinite H).observe (G.toFinite H).path c).search j).event

/-- Closed-horizon censoring for every member and both native clocks. -/
theorem physicalGroupGlobal_event_censor (G : PhysicalGroupGlobalData A N n T Λ)
    (H K : ℝ≥0) (h : H ≤ K) (c : A × Bool) (j : ℕ) :
    G.finiteEvent H c j = censorNativeEvent H (G.finiteEvent K c j) := by
  exact physical_group_horizon_records (G.toFinite K) ⟨H, H.property, h⟩ c j

/-- Group: the optional global event in a clock's j-th slot. An event is
present precisely when some finite horizon contains it. Censoring proves the
chosen event is independent of the witnessing horizon. -/
def PhysicalGroupGlobalData.event (G : PhysicalGroupGlobalData A N n T Λ)
    (c : A × Bool) (j : ℕ) : Option (ℝ × Fin (N c.1)) :=
  if h : ∃ p, ∃ H : ℝ≥0, G.finiteEvent H c j = some p then some h.choose else none

/-- Group, additive global record identification: each finite
native record is exactly the global record censored at its horizon. All
assumptions are primitive PhysicalGlobalData; the optional global event's
choice is eliminated by the proved compatibility of finite native records. -/
theorem physicalGroupGlobal_event_eq (G : PhysicalGroupGlobalData A N n T Λ)
    (H : ℝ≥0) (c : A × Bool) (j : ℕ) :
    G.finiteEvent H c j = censorNativeEvent H (G.event c j) := by
  unfold PhysicalGroupGlobalData.event
  split_ifs with he
  · obtain ⟨K, hK⟩ := he.choose_spec
    rcases le_total H K with h | h
    · rw [physicalGroupGlobal_event_censor G H K h c j, hK]
    · have hp : he.choose.1 ≤ (K : ℝ) :=
        (((G.toFinite K).observe (G.toFinite K).path c).search j).attained
          _ _ hK |>.2.1
      have hc := physicalGroupGlobal_event_censor G K H h c j
      rw [hK] at hc
      cases hf : G.finiteEvent H c j with
      | none => simp [hf, censorNativeEvent] at hc
      | some q =>
        rw [hf] at hc
        by_cases hq : q.1 ≤ (K : ℝ)
        · have heq : he.choose = q := by simpa [censorNativeEvent, hq] using hc
          rw [← heq]
          change some he.choose =
            if he.choose.1 ≤ (H : ℝ) then some he.choose else none
          split_ifs with ht
          · rfl
          · exact False.elim (ht (hp.trans h))
        · simp [censorNativeEvent, hq] at hc
  · cases hf : G.finiteEvent H c j with
    | none => rfl
    | some p => exact False.elim (he ⟨p, H, hf⟩)

/-- Group, additive global refractory counts: for each primitive
global realization, every nonnegative finite horizon and either native clock,
the set of its global events at or before H is finite with count at most
1+floor(H/pause). These are the actual native records, with endpoint hits
included, not a supplied sequence satisfying a separate spacing assumption. -/
theorem physicalGroupGlobal_event_count (G : PhysicalGroupGlobalData A N n T Λ)
    (H : ℝ≥0) (c : A × Bool) :
    Set.Finite {j | censorNativeEvent H (G.event c j) ≠ none} ∧
      Set.ncard {j | censorNativeEvent H (G.event c j) ≠ none} ≤
        1 + ⌊(H : ℝ) / G.pause c.1 c.2⌋₊ := by
  simp only [← physicalGroupGlobal_event_eq]
  exact native_schedule_finite_count ((G.toFinite H).observe (G.toFinite H).path c)

/-- Group, additive global event domain: every recorded global
event has a nonnegative real time. The statement follows from attainment in
one native finite horizon under primitive PhysicalGroupGlobalData. -/
theorem physicalGroupGlobal_event_nonneg (G : PhysicalGroupGlobalData A N n T Λ)
    (c : A × Bool) (j : ℕ) (p : ℝ × Fin (N c.1)) (he : G.event c j = some p) : 0 ≤ p.1 := by
  unfold PhysicalGroupGlobalData.event at he
  split_ifs at he with hx
  · have hp : hx.choose = p := Option.some.inj he
    obtain ⟨H, hH⟩ := hx.choose_spec
    rw [hp] at hH
    have h := native_event_time_lower
      ((G.toFinite H).observe (G.toFinite H).path c) j p.1 p.2 hH
    exact (mul_nonneg (Nat.cast_nonneg j) (G.pause_pos c.1 c.2).le).trans h

end
end MindFormal
