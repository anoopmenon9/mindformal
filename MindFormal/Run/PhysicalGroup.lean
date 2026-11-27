import MindFormal.Run.FiniteClockUniqueness
import MindFormal.Run.PhysicalCoupledUniqueness
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set
attribute [local instance] Classical.propDecidable

/-- A joint strict-past world. Every member has a separate input vector;
only the other members' actual records, not their continuous states, enter
this declared response. Uniformity over all prescribed histories is not assumed. -/
structure PhysicalGroupWorld (A : Type*) (H : ℝ) (N : A → ℕ) where
  read : ℝ → ((a : A) → FiniteActionHistory (Fin (N a))) → (a : A) → Fin (N a) → ℝ
  measurable : ∀ h : (a : A) → FiniteActionHistory (Fin (N a)),
    (∀ a, ChronologicalHistory (h a)) → ∀ a,
    Measurable (fun t : ℝ ↦ read (max t 0) (fun b ↦ actionPast (max t 0) (h b)) a)
  nonnegative : ∀ h : (a : A) → FiniteActionHistory (Fin (N a)),
    (∀ a, ChronologicalHistory (h a)) →
    ∀ a t, t ∈ Icc 0 H →
    0 ≤ read t (fun b ↦ actionPast t (h b)) a
  bounded : ∀ h : (a : A) → FiniteActionHistory (Fin (N a)),
    (∀ a, ChronologicalHistory (h a)) → ∀ a,
    ∃ U : ℝ, 0 ≤ U ∧ ∀ t ∈ Icc 0 H, ‖read t (fun b ↦ actionPast t (h b)) a‖ ≤ U

/-- The original single-mind physical data, with the world supplied jointly
below. This corner has continuous additive innovations and ordinary activity
reflection. Signed writers, local pools, and both native clocks are retained. -/
structure PhysicalGroupMember (H : ℝ) (hH : 0 ≤ H) (N n : ℕ) (T Λ : Type*)
    [Fintype T] [Fintype Λ] where
  data : MindDriftData (Fin N) n T Λ
  regular : PhysicalCoefficientRegularity data
  rate_nonneg : ∀ l, 0 ≤ data.rate l
  start : PhysicalState N n T Λ
  driver : C(HorizonTime H, MindState (Fin N) n T Λ)
  driver_zero : driver ⟨0, le_rfl, hH⟩ = 0
  driver_trace : ∀ t i l, mindTrace (driver t) i l = 0
  pause : Bool → ℝ
  pause_pos : ∀ c, 0 < pause c
  guard : Bool → C(PhysicalState N n T Λ, Fin N → ℝ)
  score : Bool → PhysicalState N n T Λ → Fin N → ℝ

/-- Install the original IV/V reads, including the awareness condition,
output mask and separate bars, in the general native-clock interface. -/
def PhysicalGroupMember.withNativeReads {H : ℝ} {hH : 0 ≤ H} {N n : ℕ} {T Λ : Type*}
    [Fintype T] [Fintype Λ] (M : PhysicalGroupMember H hH N n T Λ)
    (reads : PhysicalNativeReads N n T) : PhysicalGroupMember H hH N n T Λ :=
  { M with guard := reads.guards, score := fun c s ↦ reads.scores c s }

/-- A finite group uses each member's own concept count, value dimension,
horizon set and trace set. Its separate equations, pools, innovations and
clocks are coupled only through the declared joint strict-past world. -/
structure PhysicalGroupData (A : Type*) (H : ℝ) (N n : A → ℕ) (T Λ : A → Type*)
    [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)] where
  horizon_nonneg : 0 ≤ H
  member : (a : A) → PhysicalGroupMember H horizon_nonneg (N a) (n a) (T a) (Λ a)
  world : PhysicalGroupWorld A H N

variable {A : Type*} {H : ℝ} {N n : A → ℕ} {T Λ : A → Type*}
  [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]

/-- Freeze the other members' prescribed histories, retaining their strict
past at the read time and leaving this member's history argument free. -/
def PhysicalGroupWorld.freeze (W : PhysicalGroupWorld A H N)
    (h : (a : A) → {h : FiniteActionHistory (Fin (N a)) // ChronologicalHistory h}) (a : A) :
    PhysicalWorld H (N a) where
  read := fun t k ↦ W.read t (Function.update (fun b ↦ actionPast t (h b).val) a k) a
  measurable := by
    intro k hk
    convert W.measurable (Function.update (fun b ↦ (h b).val) a k)
      (fun b ↦ by
        by_cases hb : b = a
        · subst b; simpa only [Function.update_self] using hk
        · simpa only [Function.update_of_ne hb] using (h b).property) a using 1
    funext t
    congr 1
    funext b
    by_cases hb : b = a
    · subst b; simp only [Function.update_self]
    · simp only [Function.update_of_ne hb]
  nonnegative := by
    intro k hk t ht
    convert W.nonnegative (Function.update (fun b ↦ (h b).val) a k)
      (fun b ↦ by
        by_cases hb : b = a
        · subst b; simpa only [Function.update_self] using hk
        · simpa only [Function.update_of_ne hb] using (h b).property) a t ht using 1
    congr 1
    funext b
    by_cases hb : b = a
    · subst b; simp only [Function.update_self]
    · simp only [Function.update_of_ne hb]
  bounded := by
    intro k hk
    obtain ⟨U, hU, hb⟩ := W.bounded (Function.update (fun b ↦ (h b).val) a k)
      (fun b ↦ by
        by_cases hb : b = a
        · subst b; simpa only [Function.update_self] using hk
        · simpa only [Function.update_of_ne hb] using (h b).property) a
    refine ⟨U, hU, fun t ht ↦ ?_⟩
    convert hb t ht using 1
    congr 2
    funext b
    by_cases hb : b = a
    · subst b; simp only [Function.update_self]
    · simp only [Function.update_of_ne hb]

/-- The single-mind data obtained by freezing the other actual records. -/
def PhysicalGroupData.single (D : PhysicalGroupData A H N n T Λ)
    (h : FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) (a : A) :
    PhysicalCouplingData H (N a) (n a) (T a) (Λ a) where
  horizon_nonneg := D.horizon_nonneg
  data := (D.member a).data
  regular := (D.member a).regular
  rate_nonneg := (D.member a).rate_nonneg
  start := (D.member a).start
  driver := (D.member a).driver
  driver_zero := (D.member a).driver_zero
  driver_trace := (D.member a).driver_trace
  world := D.world.freeze (fun b ↦ h (b, false)) a
  pause := (D.member a).pause
  pause_pos := (D.member a).pause_pos
  guard := (D.member a).guard
  score := (D.member a).score

/-- Freezing the supplied joint record then inserting its own component
recovers exactly the declared joint-world input. -/
theorem physical_group_input (D : PhysicalGroupData A H N n T Λ)
    (h : FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) (a : A) (t : ℝ) :
    (D.single h a).world.input (h (a, false)).val t =
      D.world.read (max t 0) (fun b ↦ actionPast (max t 0) (h (b, false)).val) a := by
  simp only [PhysicalGroupData.single, PhysicalWorld.input, PhysicalGroupWorld.freeze]
  congr 1
  funext b
  by_cases hb : b = a
  · subst b; simp only [Function.update_self]
  · simp only [Function.update_of_ne hb]

/-- Joint given-record response, formed by solving the original separate
equations. This is not a supplied endogenous group solution. -/
def PhysicalGroupData.response (D : PhysicalGroupData A H N n T Λ)
    (h : FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) :
    C(HorizonTime H, (a : A) → PhysicalState (N a) (n a) (T a) (Λ a)) :=
  ⟨fun t a ↦ (D.single h a).physicalPath (fun c ↦ h (a, c)) t,
    continuous_pi (fun a ↦ ((D.single h a).physicalPath _).continuous)⟩

/-- Strict-past agreement across all minds gives agreement of every
original-equation response through the read time. The coupling is resolved
only after this causal property has been proved. -/
theorem physical_group_causal (D : PhysicalGroupData A H N n T Λ)
    (h k : FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) (a : HorizonTime H)
    (he : ∀ c, actionPast a (h c).val = actionPast a (k c).val) :
    ∀ t : HorizonTime H, t ≤ a → D.response h t = D.response k t := by
  intro t ht
  funext b
  obtain ⟨U, hU, hb⟩ := (D.single k b).world.bounded _ (k (b, false)).property
  have hi : EqOn ((D.single h b).world.input (h (b, false)).val)
      ((D.single k b).world.input (k (b, false)).val) (Ico 0 (a : ℝ)) := by
    intro s hs
    rw [physical_group_input, physical_group_input]
    congr 1
    funext c
    have hp := congrArg (actionPast s) (he (c, false))
    simpa only [actionPast_comp, max_eq_left hs.1, min_eq_left hs.2.le] using hp
  have eq := physicalSolution_prefix_causal (D.member b).data (D.member b).regular
    (D.member b).rate_nonneg D.horizon_nonneg hU a
    ((D.single h b).world.input (h (b, false)).val)
    (historyPulse ((D.member b).pause true) (h (b, true)).val)
    ((D.single k b).world.input (k (b, false)).val)
    (historyPulse ((D.member b).pause true) (k (b, true)).val)
    ((D.single k b).world.measurable _ (k (b, false)).property)
    (historyPulse_measurable _ _)
    (fun s hs ↦ by simpa only [PhysicalWorld.input, max_eq_left hs.1] using
      (hb s ⟨hs.1, hs.2.trans a.property.2⟩))
    (fun s hs ↦ by simpa only [PhysicalWorld.input, max_eq_left hs.1] using
      ((D.single k b).world.nonnegative _ (k (b, false)).property s
        ⟨hs.1, hs.2.trans a.property.2⟩))
    (fun s _ i ↦ historyPulse_binary _ _ s i) hi
    (fun s hs ↦ historyPulse_before _ _ _ (he (b, true)) hs.2)
    (D.member b).start.val (D.member b).start.property (D.member b).driver
    ((D.single h b).response (fun c ↦ h (b, c)))
    ((D.single k b).response (fun c ↦ k (b, c)))
    (D.member b).driver_zero (D.member b).driver_trace
    (physical_response_spec (D.single h b) _) (physical_response_spec (D.single k b) _)
  apply Subtype.ext
  exact congrArg (fun f : C(HorizonTime (a : ℝ), MindState (Fin (N b)) (n b) (T b) (Λ b)) ↦
    f ⟨t, t.property.1, ht⟩) eq

/-- All native clocks on the product of the separate physical states. -/
def PhysicalGroupData.flow (D : PhysicalGroupData A H N n T Λ) :
    FiniteClocks.Flow (A × Bool) H (fun c ↦ N c.1)
      ((a : A) → PhysicalState (N a) (n a) (T a) (Λ a)) where
  horizon_nonneg := D.horizon_nonneg
  pause := fun c ↦ (D.member c.1).pause c.2
  pause_pos := fun c ↦ (D.member c.1).pause_pos c.2
  guard := fun c ↦ ((D.member c.1).guard c.2).comp ⟨fun s ↦ s c.1, continuous_apply c.1⟩
  score := fun c s ↦ (D.member c.1).score c.2 (s c.1)
  path := D.response
  causal := physical_group_causal D

variable [Fintype A] [Nonempty A]

/-- The constructed joint action and focus histories. -/
def PhysicalGroupData.history (D : PhysicalGroupData A H N n T Λ) :
    FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) := D.flow.history

/-- The constructed physical path of a member in the joint run. -/
def PhysicalGroupData.path (D : PhysicalGroupData A H N n T Λ) (a : A) :
    C(HorizonTime H, PhysicalState (N a) (n a) (T a) (Λ a)) :=
  (D.single D.history a).physicalPath (fun c ↦ D.history (a, c))

/-- An arbitrary group candidate obeys each original reflected equation and
both native record rules, with its joint action past supplied to the world.
This predicate contains no comparison with the constructed group. -/
def PhysicalGroupSolution (D : PhysicalGroupData A H N n T Λ)
    (x : (a : A) → C(HorizonTime H, PhysicalState (N a) (n a) (T a) (Λ a)))
    (h : FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) : Prop :=
  ∀ a, PhysicalCoupledSolution (D.single h a) (x a) (fun c ↦ h (a, c))

/-- The assembled group solves every member's original reflected equation
and both native record rules. Only primitive group data are supplied. -/
theorem physical_group_solution (D : PhysicalGroupData A H N n T Λ) :
    PhysicalGroupSolution D D.path D.history := by
  intro a
  constructor
  · exact physical_response_spec (D.single D.history a) (fun c ↦ D.history (a, c))
  · intro c
    exact FiniteClocks.finite_history_spec D.flow (a, c)

/-- Every group candidate with its own endogenous records equals the
assembled group, in all member paths and all timed records. The finite
causal clock argument proves agreement without a shared-history premise. -/
theorem physical_group_unique (D : PhysicalGroupData A H N n T Λ)
    (x : (a : A) → C(HorizonTime H, PhysicalState (N a) (n a) (T a) (Λ a)))
    (h : FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1))
    (hx : PhysicalGroupSolution D x h) : h = D.history ∧ x = D.path := by
  have hr (a : A) := physical_candidate_response (D.single h a) (x a)
    (fun c ↦ h (a, c)) (hx a).1
  have hs : ∀ c, (h c).val = nativeActionHistory (D.flow.schedule h c) := by
    rintro ⟨a, c⟩
    have hs := (hx a).2 c
    rw [hr a] at hs
    exact hs
  have hh := FiniteClocks.finite_history_unique D.flow h D.history hs
    (FiniteClocks.finite_history_spec D.flow)
  refine ⟨hh, ?_⟩
  subst h
  exact funext hr

omit [Fintype A] in
/-- Inhabitation at arbitrary differing sizes: any finite nonempty family
of primitive physical member data and any declared joint strict-past world
has exactly one group solution. No group path, history or consistency
certificate is supplied. Positive pauses make the clock construction finite. -/
theorem physical_group_exists_unique [Finite A] (hH : 0 ≤ H)
    (M : (a : A) → PhysicalGroupMember H hH (N a) (n a) (T a) (Λ a))
    (W : PhysicalGroupWorld A H N) :
    ∃! p : ((a : A) → C(HorizonTime H, PhysicalState (N a) (n a) (T a) (Λ a))) ×
      FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1),
      PhysicalGroupSolution ⟨hH, M, W⟩ p.1 p.2 := by
  let : Fintype A := Fintype.ofFinite A
  let D : PhysicalGroupData A H N n T Λ := ⟨hH, M, W⟩
  refine ⟨⟨D.path, D.history⟩, physical_group_solution D, ?_⟩
  intro p hp
  obtain ⟨hh, hx⟩ := physical_group_unique D p.1 p.2 hp
  exact Prod.ext hx hh

/-- Each member of the constructed additive, activity-floor group is its
own native single-mind solution with the actual other histories frozen.
Both paths and both complete timed records are identified; no supplied
joint history or cross-run identification premise enters. -/
theorem physical_group_member_additive_floor_corner
    (D : PhysicalGroupData A H N n T Λ) (a : A) :
    (fun c ↦ D.history (a, c)) = (D.single D.history a).coupledHistory ∧
      D.path a = (D.single D.history a).coupledPath := by
  apply physical_coupled_unique (D.single D.history a) (D.path a)
    (fun c ↦ D.history (a, c))
  constructor
  · exact physical_response_spec (D.single D.history a) (fun c ↦ D.history (a, c))
  · intro c
    exact FiniteClocks.finite_history_spec D.flow (a, c)

end
end MindFormal
