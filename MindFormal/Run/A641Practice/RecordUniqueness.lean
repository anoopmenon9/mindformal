import MindFormal.Run.A641Practice.CompleteRecord

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {H : ℝ} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Replay the actual complete received stream as a fixed world. This is
only a uniqueness device: it does not prescribe the native focus or acts. -/
def replayReceivedStream (D : PhysicalCouplingData H N n T Λ) :
    PhysicalCouplingData H N n T Λ :=
  {D with world := {
    read := fun t _ ↦ D.world.input (D.coupledHistory false).val t
    measurable := fun _ _ ↦ by
      have hh := D.world.measurable (D.coupledHistory false).val (D.coupledHistory false).property
      simpa only [PhysicalWorld.input,max_eq_left (le_max_right _ _)] using hh
    nonnegative := fun _ _ t ht ↦ by
      simpa only [PhysicalWorld.input,max_eq_left ht.1] using
        D.world.nonnegative (D.coupledHistory false).val (D.coupledHistory false).property t ht
    bounded := fun _ _ ↦ by
      obtain ⟨U,hU,hu⟩ := D.world.bounded (D.coupledHistory false).val (D.coupledHistory false).property
      exact ⟨U,hU,fun t ht ↦ by simpa only [PhysicalWorld.input,max_eq_left ht.1] using hu t ht⟩}}

theorem replay_input (D : PhysicalCouplingData H N n T Λ)
    (h : FiniteActionHistory (Fin N)) (t : ℝ) :
    (replayReceivedStream D).world.input h t=D.world.input (D.coupledHistory false).val t := by
  simp only [replayReceivedStream,PhysicalWorld.input,max_eq_left (le_max_right _ _)]

/-- Transfer just an encountered received input on the finite interval.
The reflected equation, every writer and its original driver are retained. -/
theorem fixed_input_transfer {d : MindDriftData (Fin N) n T Λ}
    {u v q : ℝ → Fin N → ℝ} {start : MindState (Fin N) n T Λ}
    {w x : C(HorizonTime H, MindState (Fin N) n T Λ)} {hH : 0 ≤ H}
    (hx : PhysicalFixedSolution hH d u q start w x) (he : EqOn u v (Icc 0 H)) :
    PhysicalFixedSolution hH d v q start w x := by
  obtain ⟨h0,hp,hi,heq⟩ := hx
  let f := fun t ↦ assembledDrift d (u t) (q t) (x.IccExtend hH t)
  let g := fun t ↦ assembledDrift d (v t) (q t) (x.IccExtend hH t)
  have hfg : EqOn f g (Icc 0 H) := fun t ht ↦ by dsimp only [f,g]; rw [he ht]
  have hg : IntervalIntegrable g volume 0 H := hi.congr (fun t ht ↦
    hfg (by rw [uIoc_of_le hH] at ht; exact ⟨ht.1.le,ht.2⟩))
  refine ⟨h0,hp,hg,?_⟩
  rw [← reflectedForcing_congr_on hH mindFloor f g hi hg start w hfg]
  exact heq

/-- Equality of the actual received streams and actual cumulative
innovations, with the same entering acquired mind, determines the full
state and both native calendars. No equality of focus or acts is a premise. -/
theorem finite_records_of_received_stream (D E : PhysicalCouplingData H N n T Λ)
    (hd : E.data=D.data) (hs : E.start=D.start) (hw : E.driver=D.driver)
    (hp : E.pause=D.pause) (hg : E.guard=D.guard) (ho : E.score=D.score)
    (hu : EqOn (D.world.input (D.coupledHistory false).val)
      (E.world.input (E.coupledHistory false).val) (Icc 0 H)) :
    D.coupledPath=E.coupledPath ∧ D.coupledHistory=E.coupledHistory := by
  let R := replayReceivedStream D
  have hD : PhysicalCoupledSolution R D.coupledPath D.coupledHistory := by
    refine ⟨fixed_input_transfer (physical_coupled_solution D).1 ?_,?_⟩
    · intro t _
      exact (replay_input D _ t).symm
    · exact (physical_coupled_solution D).2
  have hE : PhysicalCoupledSolution R E.coupledPath E.coupledHistory := by
    have he := (physical_coupled_solution E).1
    rw [hd,hs,hw,hp] at he
    refine ⟨fixed_input_transfer he ?_,?_⟩
    · intro t ht
      rw [replay_input]
      exact (hu ht).symm
    · intro c
      have hn := (physical_coupled_solution E).2 c
      change (E.coupledHistory c).val=nativeActionHistory (E.observe E.coupledPath c) at hn
      have hobs : nativeActionHistory (E.observe E.coupledPath c)=
          nativeActionHistory (R.observe E.coupledPath c) := by
        cases E
        cases D
        dsimp only at hp hg ho
        subst_vars
        rfl
      exact hn.trans hobs
  have hh := physical_coupled_pair_unique R _ _ _ _ hD hE
  exact ⟨hh.1,hh.2.1⟩

theorem complete_record_of_received_stream (G G' : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (hd : G'.data=G.data) (hs : G'.start=G.start) (hp : G'.pause=G.pause)
    (hr : G'.reads=G.reads)
    (hw : ∀ t : ℝ≥0, t ≤ H → G'.driver t=G.driver t)
    (hu : ∀ t ∈ Icc (0:ℝ) H, G.input t=G'.input t) :
    completeFiniteRecord G H=completeFiniteRecord G' H := by
  have hw' : (G'.toFinite H).driver=(G.toFinite H).driver := by
    apply ContinuousMap.ext
    intro t
    exact hw ⟨t,t.property.1⟩ t.property.2
  have hh := finite_records_of_received_stream (G.toFinite H) (G'.toFinite H)
    hd hs hw' hp (by simp only [PhysicalGlobalData.toFinite,hr])
    (by simp only [PhysicalGlobalData.toFinite,hr]) (fun t ht ↦ by
      rw [← physicalGlobal_input_eq G H t ht,← physicalGlobal_input_eq G' H t ht]
      exact hu t ht)
  have hstate (t : Icc (0:ℝ) (H:ℝ)) : G.state t=G'.state t := by
    have hs0 : G.state t=(G.toFinite H).response (G.toFinite H).coupledHistory t :=
      (physicalGlobal_state_eq G H t t.property).trans (Set.IccExtend_val H.property _ t)
    have hs1 : G'.state t=(G'.toFinite H).response (G'.toFinite H).coupledHistory t :=
      (physicalGlobal_state_eq G' H t t.property).trans (Set.IccExtend_val H.property _ t)
    rw [hs0,hs1]
    have he := congrArg (fun x : C(HorizonTime (H:ℝ),PhysicalState N n T Λ) ↦ (x t).val) hh.1
    exact he
  have hq (t : Icc (0:ℝ) (H:ℝ)) : G.pulse t=G'.pulse t := by
    funext i
    rw [physicalGlobal_pulse_eq G H t t.property,physicalGlobal_pulse_eq G' H t t.property,hp,hh.2]
  apply Prod.ext
  · funext t
    exact Prod.ext (hstate t) (Prod.ext (hu t t.property) (hq t))
  · funext c
    exact congrArg (fun h : ClockHistories N ↦ (h c).val) hh.2

end
end MindFormal.A641Practice
