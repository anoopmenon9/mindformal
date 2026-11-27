import MindFormal.Run.GroupSourceState
import MindFormal.Run.GroupRestartEquation
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

namespace RetainedClock

theorem exists_empty {C : Type*} (h : FiniteActionHistory C) :
    ∃ j, (h.val j).2 = Sum.inr () := by
  obtain ⟨j, hj⟩ := h.property
  exact ⟨j, congrArg Prod.snd (hj j le_rfl)⟩

/-- The next native slot is the first absent slot of the retained prefix. -/
def nextIndex {C : Type*} (h : FiniteActionHistory C) : ℕ := Nat.find (exists_empty h)

theorem nextIndex_measurable {N : ℕ} :
    Measurable (nextIndex (C := Fin N)) := by
  let : DecidableEq (Fin N) := fun a b ↦ Classical.propDecidable (a = b)
  unfold nextIndex
  exact measurable_find (fun h : FiniteActionHistory (Fin N) ↦ exists_empty h)
    (fun k ↦ measurableSet_eq_fun
      (((measurable_pi_apply k).comp measurable_subtype_coe).snd) measurable_const)

/-- The last retained hit fixes the next release; an empty clock starts
at zero. The original pause is retained, including an unfinished refractory period. -/
def release {C : Type*} (ρ : ℝ) (h : FiniteActionHistory C) : ℝ :=
  if nextIndex h = 0 then 0 else (h.val (nextIndex h - 1)).1 + ρ

theorem release_measurable {N : ℕ} (ρ : ℝ) :
    Measurable (release (C := Fin N) ρ) := by
  have hi := nextIndex_measurable (N := N)
  have hs : Measurable (fun h : FiniteActionHistory (Fin N) ↦ h.val (nextIndex h - 1)) :=
    history_slot_measurable.comp (measurable_id.prodMk (hi.sub measurable_const))
  exact measurable_const.ite (measurableSet_eq_fun hi measurable_const) (hs.fst.add_const ρ)

/-- Decoding the retained prefix yields the native schedule's actual
next release, including its initial and terminal cases. -/
theorem release_native {N : ℕ} {g v : ℝ → Fin N → ℝ} {H ρ : ℝ}
    (s : NativeSchedule g v H ρ) :
    release ρ (nativeActionHistory s) = s.release (nextIndex (nativeActionHistory s)) := by
  let : DecidableEq (Fin N) := fun a b ↦ Classical.propDecidable (a = b)
  cases hn : nextIndex (nativeActionHistory s) with
  | zero => simp [release, hn, s.initial_release]
  | succ k =>
    have hk : (nativeActionHistory s |>.val k).2 ≠ Sum.inr () := by
      exact Nat.find_min (exists_empty (nativeActionHistory s))
        (by change k < nextIndex (nativeActionHistory s); rw [hn]; exact Nat.lt_succ_self k)
    cases he : (s.search k).event with
    | none => simp [nativeActionHistory, he, emptyActionSlot] at hk
    | some p =>
      unfold release
      rw [hn]
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      change (match (s.search k).event with
        | none => emptyActionSlot (Fin N) | some q => (q.1, Sum.inl q.2)).1 + ρ = _
      rw [he]
      exact (s.next_release k p.1 p.2 he).symm

end RetainedClock

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]

def AdmittedGroup.retainedRelease (E : AdmittedGroup Ω A N n T Λ J)
    (r : E.ReplayState) (c : A × Bool) : ℝ :=
  RetainedClock.release ((E.mind c.1).pause c.2) (r.2.2 c).val

def AdmittedGroup.retainedPulse (E : AdmittedGroup Ω A N n T Λ J)
    (r : E.ReplayState) (a : A) : Fin (N a) → ℝ :=
  historyPulse ((E.mind a).pause true) (r.2.2 (a, true)).val r.1.1

omit [Fintype A] [Nonempty A] in
theorem admittedGroup_retainedRelease_measurable (E : AdmittedGroup Ω A N n T Λ J) :
    Measurable E.retainedRelease := by
  apply Measurable.of_eval
  intro c
  exact (RetainedClock.release_measurable _).comp
    (measurable_subtype_coe.comp ((measurable_pi_apply c).comp measurable_snd.snd))

omit [Fintype A] [Nonempty A] in
theorem admittedGroup_retainedPulse_measurable (E : AdmittedGroup Ω A N n T Λ J) :
    Measurable E.retainedPulse := by
  apply Measurable.of_eval
  intro a
  exact (measurable_historyPulse_joint _).comp
    ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
      (measurable_subtype_coe.comp ((measurable_pi_apply (a, true)).comp measurable_snd.snd)))

/-- The computed retained state contains both actual release clocks,
not newly initialized clocks. Equality is pathwise, including null-path fallbacks. -/
theorem admittedGroup_retainedRelease_native (E : AdmittedGroup Ω A N n T Λ J)
    (τ : Ω → ℝ≥0) (ω : Ω) (c : A × Bool) :
    E.retainedRelease (E.sourceState τ ω) c =
      (((E.data.globalData ω).toFinite (τ ω)).observe
        ((E.data.globalData ω).toFinite (τ ω)).path c).release
          (RetainedClock.nextIndex ((E.sourceState τ ω).2.2 c).val) := by
  let D := (E.data.globalData ω).toFinite (τ ω)
  have hh : (D.history c).val = nativeActionHistory (D.observe D.path c) :=
    (physical_group_solution D c.1).2 c.2
  change RetainedClock.release _ (D.history c).val = _
  change RetainedClock.release _ (D.history c).val =
    (D.observe D.path c).release (RetainedClock.nextIndex (D.history c).val)
  rw [hh]
  exact RetainedClock.release_native _

/-- Pulses decoded from retained state and both clocks are known at the
encounter. Their measurability is derived, never supplied as a state premise. -/
theorem admittedGroup_retainedClocks_measurable (E : AdmittedGroup Ω A N n T Λ J)
    {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    Measurable[hτ.measurableSpace] (fun ω ↦ E.retainedRelease (E.sourceState τ ω)) ∧
      Measurable[hτ.measurableSpace] (fun ω ↦ E.retainedPulse (E.sourceState τ ω)) :=
  ⟨(admittedGroup_retainedRelease_measurable E).comp
      (admittedGroup_sourceState_measurable E hτ),
    (admittedGroup_retainedPulse_measurable E).comp
      (admittedGroup_sourceState_measurable E hτ)⟩

end
end MindFormal
