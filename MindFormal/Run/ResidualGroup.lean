import MindFormal.Run.ResidualNative
import MindFormal.Run.PhysicalGroup
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

/-- Primitive continuation data. The start in `equations` is the current
physical array; the two extra arrays contain durations, never absolute times.
The world here is a prescribed future strict-past input program. Identifying
that program with a homogeneous world's current-memory evolution is separate. -/
structure ResidualGroupData (A : Type*) (H : ℝ) (N n : A → ℕ) (T Λ : A → Type*)
    [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)] where
  equations : PhysicalGroupData A H N n T Λ
  pulseRemaining : (a : A) → Fin (N a) → ℝ≥0
  releaseRemaining : A × Bool → ℝ≥0

variable {A : Type*} {H : ℝ} {N n : A → ℕ} {T Λ : A → Type*}
  [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]

abbrev ResidualGroupData.input (D : ResidualGroupData A H N n T Λ)
    (h : FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) (a : A) :=
  (D.equations.single h a).world.input (h (a, false)).val

def ResidualGroupData.pulse (D : ResidualGroupData A H N n T Λ)
    (h : FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) (a : A) :=
  residualPulse (D.pulseRemaining a) ((D.equations.member a).pause true) (h (a, true)).val

theorem residual_group_pulse_measurable (D : ResidualGroupData A H N n T Λ)
    (h : FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) (a : A) :
    Measurable (D.pulse h a) := by
  exact (residualPulse_joint_measurable ((D.equations.member a).pause true)).comp
    ((measurable_const (a := (D.pulseRemaining a, (h (a,true)).val))).prodMk measurable_id)

/-- The original reflected I--III/D4 equation, with the unfinished pulse
included, has a unique response for every prescribed future history. -/
theorem residual_group_response_exists (D : ResidualGroupData A H N n T Λ)
    (h : FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) (a : A) :
    ∃! x : C(HorizonTime H, MindState (Fin (N a)) (n a) (T a) (Λ a)),
      PhysicalFixedSolution D.equations.horizon_nonneg (D.equations.member a).data
        (D.input h a) (D.pulse h a) (D.equations.member a).start.val
        (D.equations.member a).driver x := by
  obtain ⟨U, hU, hb⟩ := (D.equations.single h a).world.bounded _ (h (a,false)).property
  exact physicalDrift_nonexplosion (D.equations.member a).data
    (D.equations.member a).regular (D.equations.member a).rate_nonneg
    D.equations.horizon_nonneg hU _ _
    ((D.equations.single h a).world.measurable _ (h (a,false)).property)
    (residual_group_pulse_measurable D h a)
    (fun t ht ↦ by simpa only [PhysicalWorld.input, max_eq_left ht.1] using hb t ht)
    (fun t ht ↦ by simpa only [PhysicalWorld.input, max_eq_left ht.1] using
      (D.equations.single h a).world.nonnegative _ (h (a,false)).property t ht)
    (fun t _ i ↦ residualPulse_binary _ _ _ t i)
    (D.equations.member a).start.val (D.equations.member a).start.property
    (D.equations.member a).driver (D.equations.member a).driver_zero
    (D.equations.member a).driver_trace

def ResidualGroupData.memberResponse (D : ResidualGroupData A H N n T Λ)
    (h : FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) (a : A) :
    C(HorizonTime H, MindState (Fin (N a)) (n a) (T a) (Λ a)) :=
  Classical.choose (residual_group_response_exists D h a)

theorem residual_group_response_spec (D : ResidualGroupData A H N n T Λ)
    (h : FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) (a : A) :
    PhysicalFixedSolution D.equations.horizon_nonneg (D.equations.member a).data
      (D.input h a) (D.pulse h a) (D.equations.member a).start.val
      (D.equations.member a).driver (D.memberResponse h a) :=
  (Classical.choose_spec (residual_group_response_exists D h a)).1

def ResidualGroupData.response (D : ResidualGroupData A H N n T Λ)
    (h : FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) :
    C(HorizonTime H, (a : A) → PhysicalState (N a) (n a) (T a) (Λ a)) :=
  ⟨fun t a ↦ ⟨D.memberResponse h a t, (residual_group_response_spec D h a).2.1 t⟩,
    continuous_pi (fun a ↦ (D.memberResponse h a).continuous.subtype_mk _)⟩

/-- The residual response is causal in future records. The retained pulse
is held fixed, and the physical prefix uniqueness theorem supplies the proof. -/
theorem residual_group_causal (D : ResidualGroupData A H N n T Λ)
    (h k : FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) (a : HorizonTime H)
    (he : ∀ c, actionPast a (h c).val = actionPast a (k c).val) :
    ∀ t : HorizonTime H, t ≤ a → D.response h t = D.response k t := by
  intro t ht
  funext b
  obtain ⟨U, hU, hb⟩ := (D.equations.single k b).world.bounded _ (k (b,false)).property
  have hi : EqOn (D.input h b) (D.input k b) (Ico 0 (a : ℝ)) := by
    intro s hs
    change (D.equations.single h b).world.input _ s =
      (D.equations.single k b).world.input _ s
    rw [physical_group_input, physical_group_input]
    congr 1
    funext c
    have hp := congrArg (actionPast s) (he (c,false))
    simpa only [actionPast_comp, max_eq_left hs.1, min_eq_left hs.2.le] using hp
  have eq := physicalSolution_prefix_causal (D.equations.member b).data
    (D.equations.member b).regular (D.equations.member b).rate_nonneg
    D.equations.horizon_nonneg hU a
    (D.input h b) (D.pulse h b) (D.input k b) (D.pulse k b)
    ((D.equations.single k b).world.measurable _ (k (b,false)).property)
    (residual_group_pulse_measurable D k b)
    (fun s hs ↦ by
      simpa only [PhysicalWorld.input, max_eq_left hs.1] using
        (hb s ⟨hs.1, hs.2.trans a.property.2⟩))
    (fun s hs ↦ by
      simpa only [PhysicalWorld.input, max_eq_left hs.1] using
        ((D.equations.single k b).world.nonnegative _ (k (b,false)).property s
          ⟨hs.1, hs.2.trans a.property.2⟩))
    (fun s _ i ↦ residualPulse_binary _ _ _ s i) hi
    (fun s hs ↦ residualPulse_before _ _ _ _ (he (b,true)) hs.2)
    (D.equations.member b).start.val (D.equations.member b).start.property
    (D.equations.member b).driver (D.memberResponse h b) (D.memberResponse k b)
    (D.equations.member b).driver_zero (D.equations.member b).driver_trace
    (residual_group_response_spec D h b) (residual_group_response_spec D k b)
  apply Subtype.ext
  exact congrArg
    (fun f : C(HorizonTime (a : ℝ), MindState (Fin (N b)) (n b) (T b) (Λ b)) ↦
      f ⟨t, t.property.1, ht⟩) eq

/-- The time coordinate below is the integration variable on a single
future segment, used to evaluate remaining durations. It is not part of the
restart state and is reset to zero on every segment. -/
def ResidualGroupData.observed (D : ResidualGroupData A H N n T Λ)
    (h : FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) :
    C(HorizonTime H, ((a : A) → PhysicalState (N a) (n a) (T a) (Λ a)) × ℝ) :=
  ⟨fun t ↦ (D.response h t, t), (D.response h).continuous.prodMk continuous_subtype_val⟩

def ResidualGroupData.flow (D : ResidualGroupData A H N n T Λ) :
    FiniteClocks.Flow (A × Bool) H (fun c ↦ N c.1)
      (((a : A) → PhysicalState (N a) (n a) (T a) (Λ a)) × ℝ) where
  horizon_nonneg := D.equations.horizon_nonneg
  pause := fun c ↦ (D.equations.member c.1).pause c.2
  pause_pos := fun c ↦ (D.equations.member c.1).pause_pos c.2
  guard := fun c ↦ ⟨fun s i ↦ min ((D.equations.member c.1).guard c.2 (s.1 c.1) i)
      (s.2 - D.releaseRemaining c), by fun_prop⟩
  score := fun c s ↦ (D.equations.member c.1).score c.2 (s.1 c.1)
  path := D.observed
  causal := by
    intro h k a he t ht
    exact Prod.ext (residual_group_causal D h k a he t ht) rfl

variable [Fintype A] [Nonempty A]

def ResidualGroupData.history (D : ResidualGroupData A H N n T Λ) := D.flow.history

def ResidualGroupData.path (D : ResidualGroupData A H N n T Λ)
    (a : A) : C(HorizonTime H, PhysicalState (N a) (n a) (T a) (Λ a)) :=
  ⟨fun t ↦ D.response D.history t a,
    (continuous_apply a).comp (D.response D.history).continuous⟩

/-- All equations and all gated native records hold in the constructed
continuation. The first release has exactly the original rule by
`NativeSearch.fromResidual`; subsequent native pauses are unchanged. -/
theorem residual_group_solution (D : ResidualGroupData A H N n T Λ) :
    (∀ a, PhysicalFixedSolution D.equations.horizon_nonneg (D.equations.member a).data
      (D.input D.history a) (D.pulse D.history a) (D.equations.member a).start.val
      (D.equations.member a).driver (D.memberResponse D.history a)) ∧
    ∀ c, (D.history c).val = nativeActionHistory (D.flow.schedule D.history c) :=
  ⟨residual_group_response_spec D D.history, FiniteClocks.finite_history_spec D.flow⟩

/-- Endogenous records are unique, without supplying a coupled history or
assuming that another future has the same selected events. -/
theorem residual_group_history_unique (D : ResidualGroupData A H N n T Λ)
    (h : FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1))
    (hs : ∀ c, (h c).val = nativeActionHistory (D.flow.schedule h c)) :
    h = D.history :=
  FiniteClocks.finite_history_unique D.flow h D.history hs
    (FiniteClocks.finite_history_spec D.flow)

end
end MindFormal
