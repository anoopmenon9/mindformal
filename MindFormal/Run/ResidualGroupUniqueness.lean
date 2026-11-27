import MindFormal.Run.ResidualGroup
import MindFormal.Run.CoupledHorizon
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set

/-- Equal observations on the whole closed horizon give identical native
records. Values outside that horizon and unused releases need not agree. -/
theorem native_history_eq_of_observations {N : ℕ} {g f v w : ℝ → Fin N → ℝ}
    {H ρ : ℝ} (S : NativeSchedule g v H ρ) (F : NativeSchedule f w H ρ)
    (hg : EqOn g f (Icc 0 H)) (hv : EqOn v w (Icc 0 H)) :
    nativeActionHistory S = nativeActionHistory F := by
  apply Subtype.ext
  funext k
  have he := native_schedule_local_censor S F le_rfl hg hv k
  have hc : censorNativeEvent H (F.search k).event = (F.search k).event := by
    cases hf : (F.search k).event with
    | none => rfl
    | some p => simp only [censorNativeEvent,
        ite_eq_left ((F.search k).attained p.1 p.2 hf).2.1]
  change (match (S.search k).event with
    | none => emptyActionSlot (Fin N) | some p => (p.1, Sum.inl p.2)) = _
  rw [he, hc]
  rfl

variable {A : Type*} {H : ℝ} {N n : A → ℕ} {T Λ : A → Type*}
  [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]

/-- Observe the two original native clocks on an arbitrary physical
candidate, delaying qualification by the retained release duration. No
equation, future event, or agreement with the constructed response is data. -/
def ResidualGroupData.observe (D : ResidualGroupData A H N n T Λ)
    (x : (a : A) → C(HorizonTime H, PhysicalState (N a) (n a) (T a) (Λ a)))
    (c : A × Bool) :=
  nativeScheduleOfPaths
    (residualGuard (D.releaseRemaining c)
      (fun t ↦ (D.equations.member c.1).guard c.2
        ((x c.1).IccExtend D.equations.horizon_nonneg t)))
    (fun t ↦ (D.equations.member c.1).score c.2
      ((x c.1).IccExtend D.equations.horizon_nonneg t))
    H ((D.equations.member c.1).pause c.2)
    ((D.equations.member c.1).pause_pos c.2)
    (fun _ ↦ by unfold residualGuard; fun_prop)

/-- A residual candidate satisfies the full reflected equation with its
own future histories and unfinished pulse, and those histories are its own
release-gated native records. This predicate assumes no cross-run equality. -/
def ResidualGroupSolution (D : ResidualGroupData A H N n T Λ)
    (x : (a : A) → C(HorizonTime H, PhysicalState (N a) (n a) (T a) (Λ a)))
    (h : FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) : Prop :=
  (∀ a, PhysicalFixedSolution D.equations.horizon_nonneg (D.equations.member a).data
    (D.input h a) (D.pulse h a) (D.equations.member a).start.val
    (D.equations.member a).driver (physicalPathValue (x a))) ∧
  ∀ c, (h c).val = nativeActionHistory (D.observe x c)

/-- Fixed-history uniqueness identifies every residual physical candidate
with the existing response. The premise is only its defining equation. -/
theorem residual_group_candidate_response (D : ResidualGroupData A H N n T Λ)
    (x : (a : A) → C(HorizonTime H, PhysicalState (N a) (n a) (T a) (Λ a)))
    (h : FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1))
    (hx : ∀ a, PhysicalFixedSolution D.equations.horizon_nonneg (D.equations.member a).data
      (D.input h a) (D.pulse h a) (D.equations.member a).start.val
      (D.equations.member a).driver (physicalPathValue (x a))) :
    ∀ a t, x a t = D.response h t a := by
  intro a t
  apply Subtype.ext
  exact congrArg (fun f : C(HorizonTime H, MindState (Fin (N a)) (n a) (T a) (Λ a)) ↦ f t)
    ((Classical.choose_spec (residual_group_response_exists D h a)).2 _ (hx a))

/-- Observing a physical response directly or through the existing clock
flow gives the same records; interval extension cannot add endpoint events. -/
theorem residual_group_observe_response (D : ResidualGroupData A H N n T Λ)
    (x : (a : A) → C(HorizonTime H, PhysicalState (N a) (n a) (T a) (Λ a)))
    (h : FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1))
    (hx : ∀ a t, x a t = D.response h t a) (c : A × Bool) :
    nativeActionHistory (D.observe x c) = nativeActionHistory (D.flow.schedule h c) := by
  have hxval (t : ℝ) (ht : t ∈ Icc 0 H) :
      (x c.1).IccExtend D.equations.horizon_nonneg t = x c.1 ⟨t, ht⟩ :=
    Set.IccExtend_val D.equations.horizon_nonneg (x c.1) ⟨t, ht⟩
  have hoval (t : ℝ) (ht : t ∈ Icc 0 H) :
      (D.observed h).IccExtend D.equations.horizon_nonneg t = D.observed h ⟨t, ht⟩ :=
    Set.IccExtend_val D.equations.horizon_nonneg (D.observed h) ⟨t, ht⟩
  apply native_history_eq_of_observations
  · intro t ht
    change residualGuard _ _ t =
      (fun i ↦ min ((D.equations.member c.1).guard c.2
        (((D.observed h).IccExtend D.equations.horizon_nonneg t).1 c.1) i)
        (((D.observed h).IccExtend D.equations.horizon_nonneg t).2 - D.releaseRemaining c))
    rw [hoval t ht]
    unfold residualGuard
    dsimp only
    rw [hxval t ht, hx]
    rfl
  · intro t ht
    change (D.equations.member c.1).score c.2
      ((x c.1).IccExtend D.equations.horizon_nonneg t) =
      (D.equations.member c.1).score c.2
        (((D.observed h).IccExtend D.equations.horizon_nonneg t).1 c.1)
    rw [hxval t ht, hoval t ht, hx]
    rfl

variable [Fintype A] [Nonempty A]

/-- The existing residual constructor supplies a full coupled solution,
including all original physical coordinates and both native clocks. -/
theorem residual_group_full_solution (D : ResidualGroupData A H N n T Λ) :
    ResidualGroupSolution D D.path D.history := by
  refine ⟨residual_group_response_spec D D.history, fun c ↦ ?_⟩
  exact (residual_group_solution D).2 c |>.trans
    (residual_group_observe_response D D.path D.history (fun _ _ ↦ rfl) c).symm

/-- Every coupled residual candidate equals the existing constructed
continuation in all paths and timed records. Primitive data plus the
candidate's own equations and native rules suffice; shared histories and
continuation agreement are conclusions, never premises. -/
theorem residual_group_unique (D : ResidualGroupData A H N n T Λ)
    (x : (a : A) → C(HorizonTime H, PhysicalState (N a) (n a) (T a) (Λ a)))
    (h : FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1))
    (hx : ResidualGroupSolution D x h) : h = D.history ∧ x = D.path := by
  have hr := residual_group_candidate_response D x h hx.1
  have hh := residual_group_history_unique D h (fun c ↦
    (hx.2 c).trans (residual_group_observe_response D x h hr c))
  refine ⟨hh, ?_⟩
  subst h
  funext a
  exact ContinuousMap.ext (hr a)

end
end MindFormal
