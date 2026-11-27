import MindFormal.Chapters.Ch06.ResponsiveConsequences.NativeRecursion
set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.ResponsiveConsequences
noncomputable section
open Set
open scoped NNReal

/-- SR13's withheld-future comparison uses the existing fixed-history
solver with zero additive driver. It retains the original world, both reads,
pauses and complete drift; only completed reference slots enter Q. This is
a local constructor for LearningReference, not a new run or certificate. -/
def prefix_reference {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0) (Q : ClockHistories N) :
    LearningReference G.data H := by
  let D : PhysicalCouplingData (H:ℝ) N n T Λ :=
    { (G.toFinite H) with
      driver := 0
      driver_zero := rfl
      driver_trace := fun _ _ _ ↦ rfl }
  refine { start := D.start
           input := D.world.input (Q false).val
           mode := historyPulse (D.pause true) (Q true).val
           input_measurable := D.world.measurable _ (Q false).property
           mode_measurable := historyPulse_measurable _ _
           input_nonnegative := ?_
           mode_binary := fun t _ i ↦ historyPulse_binary _ _ t i
           path := D.response Q
           physical := (physical_response_spec D Q).2.1
           integrable := (physical_response_spec D Q).2.2.choose
           equation := (physical_response_spec D Q).2.2.choose_spec }
  intro t ht
  simpa only [PhysicalWorld.input,max_eq_left ht.1] using
    D.world.nonnegative _ (Q false).property t ht

/-- SR13: reference inequalities determine each native search, including
its release inherited from the preceding event. Strict score separation is
required only against eligible rivals; no event or winning label is assumed. -/
theorem reference_searches {N : ℕ} {g f : ℝ → Fin N → ℝ} {H p : ℝ}
    (S : NativeSchedule g f H p) (n : ℕ) (τ : ℕ → ℝ) (w : ℕ → Fin N)
    (margins : ∀ k, k < n →
      let r := if k=0 then 0 else τ (k-1)+p
      r ≤ τ k ∧ τ k ≤ H ∧ 0 ≤ g (τ k) (w k) ∧
      (∀ t, r ≤ t → t < τ k → ∀ i, g t i < 0) ∧
      (∀ i, i ≠ w k → 0 ≤ g (τ k) i → f (τ k) i < f (τ k) (w k)))
    (absent : ∀ t ∈ Icc (if n=0 then 0 else τ (n-1)+p) H, ∀ i, g t i < 0) :
    (∀ k, k < n → (S.search k).event=some (τ k,w k)) ∧
      (S.search n).event=none := by
  have releases : ∀ k, k ≤ n →
      S.release k=(if k=0 then 0 else τ (k-1)+p) := by
    intro k hk
    induction k with
    | zero => simpa using S.initial_release
    | succ k ih =>
      have hk' : k < n := by omega
      have hr := ih (by omega)
      obtain ⟨hlo,hhi,hg,hearly,hscore⟩ := margins k hk'
      have hit : (S.search k).event=some (τ k,w k) := by
        apply (native_event_iff (S.search k) (w k)).2
        refine ⟨by simpa only [hr] using hlo,hhi,hg,?_,?_,?_⟩
        · simpa only [hr] using hearly
        · intro i hi
          by_cases he : i=w k
          · simpa only [he] using (le_rfl : f (τ k) (w k) ≤ f (τ k) (w k))
          · exact (hscore i he hi).le
        · intro i hi he
          by_cases heq : i=w k
          · simpa only [heq] using (le_rfl : w k ≤ w k)
          · exact False.elim ((ne_of_lt (hscore i heq hi)) he)
      simpa using S.next_release k (τ k) (w k) hit
  constructor
  · intro k hk
    obtain ⟨hlo,hhi,hg,hearly,hscore⟩ := margins k hk
    have hr := releases k hk.le
    apply (native_event_iff (S.search k) (w k)).2
    refine ⟨by simpa only [hr] using hlo,hhi,hg,?_,?_,?_⟩
    · simpa only [hr] using hearly
    · intro i hi
      by_cases he : i=w k
      · simpa only [he] using (le_rfl : f (τ k) (w k) ≤ f (τ k) (w k))
      · exact (hscore i he hi).le
    · intro i hi he
      by_cases heq : i=w k
      · simpa only [heq] using (le_rfl : w k ≤ w k)
      · exact False.elim ((ne_of_lt (hscore i heq hi)) he)
  · apply (native_none_iff (S.search n)).2
    simpa only [releases n le_rfl] using absent

/-- SR13: a completed prescribed comparison is the original native
coupled solution. Its past-event qualification, earlier exclusion, strict
eligible-rival separation and final absence are numerical reference tests.
The two histories and their full reflected response are identified by
uniqueness after native consistency has been proved from those tests. -/
theorem reference_completion {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    {H : ℝ} (D : PhysicalCouplingData H N n T Λ)
    (Q : ClockHistories N) (count : Bool → ℕ)
    (τ : Bool → ℕ → ℝ) (w : Bool → ℕ → Fin N)
    (slots : ∀ c k, k < count c → (Q c).val.val k=(τ c k,Sum.inl (w c k)))
    (tail : ∀ c k, count c ≤ k → (Q c).val.val k=emptyActionSlot (Fin N))
    (margins : ∀ c k, k < count c →
      let r := if k=0 then 0 else τ c (k-1)+D.pause c
      let g := fun t ↦ D.guard c ((D.physicalPath Q).IccExtend D.horizon_nonneg t)
      let f := fun t ↦ D.score c ((D.physicalPath Q).IccExtend D.horizon_nonneg t)
      r ≤ τ c k ∧ τ c k ≤ H ∧ 0 ≤ g (τ c k) (w c k) ∧
      (∀ t, r ≤ t → t < τ c k → ∀ i, g t i < 0) ∧
      (∀ i, i ≠ w c k → 0 ≤ g (τ c k) i → f (τ c k) i < f (τ c k) (w c k)))
    (absent : ∀ c, ∀ t ∈ Icc
      (if count c=0 then 0 else τ c (count c-1)+D.pause c) H, ∀ i,
      D.guard c ((D.physicalPath Q).IccExtend D.horizon_nonneg t) i < 0) :
    Q=D.coupledHistory ∧ D.response Q=D.response D.coupledHistory := by
  have records : ∀ c, (Q c).val=nativeActionHistory (D.flow.schedule Q c) := by
    intro c
    have hs := reference_searches (D.flow.schedule Q c) (count c) (τ c) (w c)
      (margins c) (absent c)
    apply Subtype.ext
    funext k
    by_cases hk : k < count c
    · simp only [nativeActionHistory,hs.1 k hk]
      exact slots c k hk
    · have hn := native_terminal_after (D.flow.schedule Q c) (count c) k
        (Nat.le_of_not_gt hk) hs.2
      simp only [nativeActionHistory,hn]
      exact tail c k (Nat.le_of_not_gt hk)
  have hq := coupled_history_unique D.flow Q D.coupledHistory records
    (physical_coupled_history_spec D)
  exact ⟨hq,congrArg D.response hq⟩

/-- SR13: once the reference prefix is complete, its withheld-future
comparison is exactly the original zero-driver native reference. This is
the final identification used by the responsive estimate; it is derived
from the reference inequalities and physical coupled uniqueness. -/
theorem prefix_reference_native {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0) (Q : ClockHistories N)
    (count : Bool → ℕ) (τ : Bool → ℕ → ℝ) (w : Bool → ℕ → Fin N)
    (slots : ∀ c k, k < count c → (Q c).val.val k=(τ c k,Sum.inl (w c k)))
    (tail : ∀ c k, count c ≤ k → (Q c).val.val k=emptyActionSlot (Fin N))
    (margins : ∀ c k, k < count c →
      let r := if k=0 then 0 else τ c (k-1)+G.pause c
      let R := prefix_reference G H Q
      let g := fun t ↦ G.reads.guards c (R.realPath t)
      let f := fun t ↦ G.reads.scores c (R.realPath t)
      r ≤ τ c k ∧ τ c k ≤ H ∧ 0 ≤ g (τ c k) (w c k) ∧
      (∀ t, r ≤ t → t < τ c k → ∀ i, g t i < 0) ∧
      (∀ i, i ≠ w c k → 0 ≤ g (τ c k) i → f (τ c k) i < f (τ c k) (w c k)))
    (absent : ∀ c, ∀ t ∈ Icc
      (if count c=0 then 0 else τ c (count c-1)+G.pause c) H, ∀ i,
      G.reads.guards c ((prefix_reference G H Q).realPath t) i < 0) :
    let Z : PhysicalGlobalData N n T Λ :=
      {G with driver := 0,driver_zero := rfl,driver_trace := fun _ _ _ ↦ rfl}
    Q=(Z.toFinite H).coupledHistory ∧
    (∀ t ∈ Icc (0:ℝ) H,
      (prefix_reference G H Q).path.IccExtend H.property t=Z.state t) := by
  intro Z
  let D := Z.toFinite H
  have complete := reference_completion D Q count τ w slots tail margins absent
  refine ⟨complete.1,?_⟩
  intro t ht
  rw [physicalGlobal_state_eq Z H t ht]
  exact congrArg (fun f : C(HorizonTime (H:ℝ),MindState (Fin N) n T Λ) ↦
    f.IccExtend H.property t) complete.2

end
end MindFormal.ResponsiveConsequences
