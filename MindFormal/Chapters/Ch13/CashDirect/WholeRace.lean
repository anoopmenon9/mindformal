import MindFormal.Example.CashDirect.Algebra
import MindFormal.Example.ChoicePreparations.PoolNative

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CashDirect
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- FF1.5's strict raised/lowered test on the actual original native search.
The premise encloses the whole eligible window and both commands; no event,
first-hit time, priority choice or response distribution is supplied. -/
theorem ff15_first_record (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (port : Fin 2 ↪ Fin N) (changed : Bool) (ν err : ℝ)
    (hν : 0 < ν) (hH : (H:ℝ) = 3/ν) (herr : 0 ≤ err) (hsmall : err < 1/100)
    (hports : ∀ i, E.mind.reads.outputs i = true ↔ ∃ j, port j = i)
    (ω : Ω)
    (henclose : ∀ t ∈ Icc (0:ℝ) H, ∀ j,
      |E.mind.reads.scores false ((E.supportHistory ω).realPath t) (port j) -
        (referenceActivity ν (target changed j) 0 t + E.mind.reads.actionBar-need j)| ≤ err) :
    ∃ t ∈ Icc (0:ℝ) H,
      E.supportRecord H false 0 ω = (t, Sum.inl (port (winner changed))) := by
  let nt : Fin N → ℝ := fun i ↦ if i = port 0 then need 0 else need 1
  let tt : Fin N → ℝ := fun i ↦ if i = port 0 then target changed 0 else target changed 1
  have hnt (j : Fin 2) : nt (port j) = need j := by
    fin_cases j <;> simp [nt, port.injective.eq_iff]
  have htt (j : Fin 2) : tt (port j) = target changed j := by
    fin_cases j <;> simp [tt, port.injective.eq_iff]
  let D := E.supportHistory ω
  let S := D.native H false
  have hguard : (fun t i ↦ D.reads.guards false (D.realPath t) i) =
      fun t i ↦ if E.mind.reads.outputs i then
        D.reads.scores false (D.realPath t) i-E.mind.reads.actionBar else -1 := rfl
  let search := (S.search 0).reindex hguard rfl S.initial_release
  have hn : ∀ i, E.mind.reads.outputs i = true → err < nt i := by
    intro i hi
    obtain ⟨j,rfl⟩ := (hports i).mp hi
    rw [hnt]
    exact (pair_margins hsmall changed).1 j
  have henc : ∀ t ∈ Icc (0:ℝ) H, ∀ i, E.mind.reads.outputs i = true →
      |D.reads.scores false (D.realPath t) i-
        (referenceActivity ν (tt i) 0 t+E.mind.reads.actionBar-nt i)| ≤ err := by
    intro t ht i hi
    obtain ⟨j,rfl⟩ := (hports i).mp hi
    rw [htt, hnt]
    exact henclose t ht j
  have hw : E.mind.reads.outputs (port (winner changed)) = true :=
    (hports _).mpr ⟨winner changed,rfl⟩
  have hdeadline : nt (port (winner changed))+err ≤
      referenceActivity ν (tt (port (winner changed))) 0 H := by
    rw [hnt, htt, hH]
    exact (deadlines hsmall hν changed).le
  have hpairs : ∀ i, i ≠ port (winner changed) → E.mind.reads.outputs i = true →
      0 < tt i → (nt (port (winner changed))+err)*tt i <
        (nt i-err)*tt (port (winner changed)) := by
    intro i hne hi _
    obtain ⟨j,rfl⟩ := (hports i).mp hi
    rw [hnt, htt, hnt, htt]
    exact (pair_margins hsmall changed).2 j (fun h ↦ hne (congrArg port h))
  obtain ⟨t,ht,hit⟩ := ChoicePreparations.Pool.first_from_scores
    E.mind.reads.outputs E.mind.reads.actionBar ν H err tt nt
    (fun t i ↦ D.reads.scores false (D.realPath t) i) search rfl hν herr hn henc
    (port (winner changed)) hw H.coe_nonneg hdeadline hpairs
  have hevent : (S.search 0).event = some (t,port (winner changed)) := by
    rwa [NativeSearch.reindex_event] at hit
  exact ⟨t,ht,(E.support_record_event_iff H false 0 ω t _).mpr hevent⟩

end
end MindFormal.CashDirect
