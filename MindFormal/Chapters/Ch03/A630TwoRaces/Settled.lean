import MindFormal.Run.A630TwoRaces.Settled
import MindTag
set_option linter.style.header false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set GroupsWorld
open scoped BigOperators

/-- 03.20.28. P: the entire admitted deterministic drift and the literal
IV/V schedules of a constant physical state. H: a fixed received stream and
either quiet attention or one persistent unit mode; innovations are omitted
only to define drift balance. C: the complete fixed point, D4, both II writers,
and every III element/horizon, together with IV's aware maximum and priority
and the world's actual strict-past return compatibility, are necessary and
sufficient. The native schedules retain their separate positive pauses;
qualified outputs continue acting. This asserts neither a noisy settled
state, uniqueness, convergence, nor a stationary mean. -/
@[clause "03.20" 28]
theorem result_03_20_28_L633 {N n : ℕ} {T Λ J Ω : Type*}
    [Fintype T] [Fintype Λ] {I : EquationInstance N n T Λ J}
    (A : DeterministicAdmission I) (u : Fin N → ℝ) (s : PhysicalState N n T Λ)
    (e : Option (Fin N)) (H : ℝ) (hH : 0 ≤ H)
    (focus : NativeSchedule (fun _ ↦ I.reads.guards true s)
      (fun _ ↦ I.reads.scores true s) H (I.pause true))
    (action : NativeSchedule (fun _ ↦ I.reads.guards false s)
      (fun _ ↦ I.reads.scores false s) H (I.pause false))
    (world : ℝ → FiniteActionHistory (Fin N) → Ω → Fin N → ℝ) (ω : Ω) :
    (assembledDrift I.drift u (heldMode e) s.val = 0 ∧
      persistentSelection focus e ∧
      (∀ t ∈ Icc 0 H, strictPastInput world t (nativeActionHistory action) ω = u)) ↔
      (∀ i, mindActivity s.val i = normalizedTarget I.activity.σ I.activity.g
        (assembledInputs I.drift u (heldMode e) s.val) i) ∧
      (∀ i l, mindTrace s.val i l = mindActivity s.val i) ∧
      (∀ i j, rowBracket I.drift u (heldMode e) s.val i j = 0) ∧
      (∀ i b a, I.presence (mindTrace s.val i) * I.response
        (fun b' ↦ I.drift.reward u b' -
          (∑ j, I.presence (mindTrace s.val j) * mindValue s.val j b' a) / I.τ a) b = 0) ∧
      modeBalance I.reads s e ∧
      (∀ t ∈ Icc 0 H, strictPastInput world t (nativeActionHistory action) ω = u) := by
  rw [full_drift_balance A, constant_schedule_selection focus hH, modeBalance_iff]
  tauto

end
end MindFormal.A630TwoRaces
