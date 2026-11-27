import MindFormal.Chapters.Ch19.SilentExampleData
import MindFormal.Chapters.Ch19.SilentTwin
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.SilentExample
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

/-- Every emitted native label is the receiver, for either clock. This is
proved from eligibility, the equal scores and the native priority rule. -/
theorem native_label (G : PhysicalGlobalData 3 1 Unit Unit) (hr : G.reads = mind.reads)
    (H : ℝ) (c : Bool) (m : ℕ) {t : ℝ} {i : Fin 3}
    (hi : ((G.native H c).search m).event = some (t, i)) : i = 0 := by
  have h := ((G.native H c).search m).priority t i hi 0
    (by rw [hr,guards]; cases c <;> norm_num)
    (by rw [hr,scores,scores])
  exact le_antisymm h (Fin.zero_le i)

/-- Both clocks fire at every available integer release, always on the
receiver. Neither focus nor action is silenced to obtain symmetry. -/
theorem releases (G : PhysicalGlobalData 3 1 Unit Unit) (hr : G.reads = mind.reads)
    (hp : G.pause = fun _ ↦ 1) (H : ℝ) (c : Bool) (m : ℕ) (hm : (m : ℝ) ≤ H) :
    ((G.native H c).search m).event = some ((m : ℝ), 0) := by
  have hg (s : PhysicalState 3 1 Unit Unit) : 0 ≤ G.reads.guards c s 0 := by
    rw [hr, guards]; cases c <;> norm_num
  have hsc (s : PhysicalState 3 1 Unit Unit) (i : Fin 3) : G.reads.scores c s i = 0 := by
    rw [hr, scores]
  induction m with
  | zero =>
    have hrel := (G.native H c).initial_release
    have h := (native_release_iff ((G.native H c).search 0)
      (by rw [hrel]; simpa using hm) 0).mpr
      ⟨hg _, fun j _ ↦ by rw [hsc, hsc], fun j _ _ ↦ Fin.zero_le j⟩
    simpa only [hrel,Nat.cast_zero] using h
  | succ m ih =>
    have hprev := ih (by exact (Nat.cast_le.mpr (Nat.le_succ m)).trans hm)
    have hrel : (G.native H c).release (m+1) = (m : ℝ)+1 :=
      ((G.native H c).next_release m _ _ hprev).trans (by rw [hp])
    have h := (native_release_iff ((G.native H c).search (m+1))
      (by rw [hrel]; simpa using hm) 0).mpr
      ⟨hg _, fun j _ ↦ by rw [hsc, hsc], fun j _ _ ↦ Fin.zero_le j⟩
    simpa only [hrel,Nat.cast_add,Nat.cast_one] using h

theorem pulse_senders (G : PhysicalGlobalData 3 1 Unit Unit) (hr : G.reads = mind.reads)
    (t : ℝ) (i : Fin 3) (hi : i ≠ 0) : G.pulse t i = 0 := by
  unfold PhysicalGlobalData.pulse nativeFocusPulse
  have hn : ¬ ∃ k s, ((G.native t true).search k).event = some (s,i) ∧
      s ≤ t ∧ t < s+G.pause true := by
    rintro ⟨k,s,hs,_,_⟩
    exact hi (native_label G hr t true k hs)
  simp only [hn,ite_false]

private theorem history_congr {g g' s s' : ℝ → Fin 3 → ℝ}
    (hg : g = g') (hs : s = s') (H p : ℝ) (hp : 0 < p)
    (hc : ∀ i, ContinuousOn (fun t ↦ g t i) (Ici 0))
    (hc' : ∀ i, ContinuousOn (fun t ↦ g' t i) (Ici 0)) :
    nativeActionHistory (nativeScheduleOfPaths g s H p hp hc) =
      nativeActionHistory (nativeScheduleOfPaths g' s' H p hp hc') := by
  subst g'
  subst s'
  rfl

/-- The explicit exchanged candidate is a coupled solution with the same
native records. Coupled uniqueness, not a symmetry premise on the run,
identifies it with the original path. -/
theorem exchanged_run (G : PhysicalGlobalData 3 1 Unit Unit) (hr : G.reads = mind.reads)
    (hs : ContentPermutation.state exchange G.start.val = G.start.val)
    (hw : ∀ t, ContentPermutation.state exchange (G.driver t) = G.driver t)
    (hu : ∀ t h i, G.read t h (exchange i) = G.read t h i) (H : ℝ≥0) :
    ContentPermutation.candidate (G.toFinite H) (G.toFinite H).coupledHistory exchange =
      (G.toFinite H).coupledPath := by
  let D := G.toFinite H
  apply (physical_coupled_unique D _ D.coupledHistory ?_).2
  constructor
  · apply ContentPermutation.candidate_fixed D D.coupledHistory exchange hs
      (fun t ↦ hw ⟨t,t.property.1⟩)
    · intro t _ i
      exact hu _ _ i
    · intro t ht i
      change historyPulse (G.pause true) ((G.toFinite H).coupledHistory true).val t (exchange i) =
        historyPulse (G.pause true) ((G.toFinite H).coupledHistory true).val t i
      rw [← physicalGlobal_pulse_eq G H t ht (exchange i),← physicalGlobal_pulse_eq G H t ht i]
      fin_cases i
      · change G.pulse t (exchange 0) = G.pulse t 0
        rw [show exchange 0 = 0 by decide]
      · norm_num [exchange,pulse_senders G hr t 1 (by decide),
          pulse_senders G hr t 2 (by decide)]
      · norm_num [exchange,pulse_senders G hr t 1 (by decide),
          pulse_senders G hr t 2 (by decide)]
  · intro c
    have ho : nativeActionHistory (D.observe (ContentPermutation.candidate D D.coupledHistory
      exchange) c) =
        nativeActionHistory (D.observe D.coupledPath c) := by
      have hg : (fun t ↦ D.guard c
          ((ContentPermutation.candidate D D.coupledHistory exchange).IccExtend
            D.horizon_nonneg t)) =
          (fun t ↦ D.guard c (D.coupledPath.IccExtend D.horizon_nonneg t)) := by
        funext t i
        change G.reads.guards c _ i = G.reads.guards c _ i
        rw [hr,guards,guards]
      have hsc : (fun t ↦ D.score c
          ((ContentPermutation.candidate D D.coupledHistory exchange).IccExtend
            D.horizon_nonneg t)) =
          (fun t ↦ D.score c (D.coupledPath.IccExtend D.horizon_nonneg t)) := by
        funext t i
        change G.reads.scores c _ i = G.reads.scores c _ i
        rw [hr,scores,scores]
      unfold PhysicalCouplingData.observe
      exact history_congr hg hsc _ _ _ _ _
    rw [ho]
    exact (physical_coupled_solution D).2 c

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The own driver is exchange invariant because its actual loading rows
are equal. Equality is obtained from the own stochastic integral theorem. -/
theorem own_driver_exchange (c : ℝ) (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ t,
      ContentPermutation.state exchange (((experiment c G hG).supportHistory ω).driver t) =
        ((experiment c G hG).supportHistory ω).driver t := by
  let E := experiment c G hG
  have hb (k : CoordinateIndex (Fin 3) 1 Unit Unit) : ∀ z ∈ instanceArgumentDomain,
      ∑ j, (E.mind.amplitude z k j)^2 ≤ (1:ℝ)^2 := by
    intro z _
    rcases k with k | (k | (k | k)) <;> norm_num [E,experiment,mind,RationalMind.toInstance,data]
  have hmatch (k : CoordinateIndex (Fin 3) 1 Unit Unit) :
      ∀ᵐ ω ∂G.μ, ∀ t,
        E.ownPath t ω (ContentPermutation.coord exchange k) = E.ownPath t ω k := by
    have he := E.ownPath_eq_integral_of_loading (ContentPermutation.coord exchange k)
      (E.ownRow k (hb k)) (fun j ↦ ?_)
    · filter_upwards [he,E.ownPath_eq_integral k (hb k)] with ω h₁ h₀ t
      exact (h₁ t).trans (h₀ t).symm
    · filter_upwards [E.ownRow_native k (hb k) j] with ω hn
      filter_upwards [hn] with s hs
      rw [hs]
      change E.mind.amplitude _ (ContentPermutation.coord exchange k) j = E.mind.amplitude _ k j
      rcases k with k | (k | (k | k)) <;> rfl
  filter_upwards [ae_all_iff.mpr hmatch,physicalBrownian_good_ae E.own.data.toPhysicalNoiseData]
    with ω he hgood t
  funext k
  change (E.supportHistory ω).driver t (ContentPermutation.coord exchange k) =
    (E.supportHistory ω).driver t k
  rw [E.own_driver_eq hgood,E.own_driver_eq hgood]
  exact he k t

/-- Symmetry on the actual own-noise run, simultaneously for all times.
The constructed exchange is identified by coupled uniqueness. -/
theorem own_symmetry (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ t, 0 ≤ t →
      let R := (experiment 0 G hG).supportHistory ω
      ContentPermutation.state exchange (R.state t) = R.state t ∧
      R.x t 1 = R.x t 2 ∧ R.p t 1 = R.p t 2 := by
  classical
  filter_upwards [own_driver_exchange 0 G hG] with ω hw t ht
  let R := (experiment 0 G hG).supportHistory ω
  have hs : ContentPermutation.state exchange R.start.val = R.start.val := by
    change ContentPermutation.state exchange (start 0).val = (start 0).val
    funext k
    rcases k with ⟨i,j⟩ | (i | (iba | il)) <;>
      simp [start,preparation,ContentPermutation.state,ContentPermutation.coord,
        ProjectedWriter.shift,data]
  have hu (t : ℝ) (h : FiniteActionHistory (Fin 3)) (i : Fin 3) :
      R.read t h (exchange i) = R.read t h i := by
    change (if (experiment 0 G hG).own.data.toPhysicalNoiseData.Good ω then returnRead h else 0)
      (exchange i) = (if (experiment 0 G hG).own.data.toPhysicalNoiseData.Good ω then
        returnRead h else 0) i
    split_ifs <;> rfl
  have hpath := exchanged_run R rfl hs hw hu (⟨t,ht⟩ : ℝ≥0)
  have he := congrArg (fun p : C(HorizonTime t, PhysicalState 3 1 Unit Unit) ↦
    (p ⟨t,ht,le_rfl⟩).val) hpath
  change ContentPermutation.state exchange ((R.toFinite (⟨t,ht⟩ : ℝ≥0)).coupledPath
    ⟨t,ht,le_rfl⟩).val =
    ((R.toFinite (⟨t,ht⟩ : ℝ≥0)).coupledPath ⟨t,ht,le_rfl⟩).val at he
  rw [SilentTwin.finite_state] at he
  refine ⟨he,?_,?_⟩
  · have hx := congrArg (fun s ↦ mindActivity s 1) he
    simpa [ContentPermutation.activity,exchange,PhysicalGlobalData.x] using hx.symm
  · have hp := congrArg (fun s ↦ R.data.presence (mindTrace s 1)) he
    simpa [ContentPermutation.trace,exchange,PhysicalGlobalData.p,PhysicalGlobalData.r] using
      hp.symm

end
end MindFormal.SilentExample
