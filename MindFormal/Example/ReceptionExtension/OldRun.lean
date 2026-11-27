import MindFormal.Example.ReceptionExtension.Experiment

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceptionExtension
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Primitive agreement is sufficient for complete native agreement on
an old input range. This lemma keeps the existing experiments abstract so
the kernel checks each construction conversion only once. -/
private theorem primitive_old (E F : StateExperiment Ω 2 2 Unit Unit Coord)
    (H : ℝ≥0) (ω : Ω)
    (hg : E.own.data.toPhysicalNoiseData.Good ω)
    (hf : F.own.data.toPhysicalNoiseData.Good ω)
    (hs : E.start.state ω=F.start.state ω)
    (hw : E.world.world=F.world.world)
    (hp : E.mind.pause=F.mind.pause)
    (hguard : E.mind.reads.guards (Λ := Unit)=F.mind.reads.guards (Λ := Unit))
    (hscore : E.mind.reads.scores (Λ := Unit)=F.mind.reads.scores (Λ := Unit))
    (hd : ∀ t ≤ H, E.ownPath t ω=F.ownPath t ω)
    (he : ∀ u q z, (∀ i, u i ≤ 2) →
      assembledDrift E.mind.drift u q z=assembledDrift F.mind.drift u q z)
    (old : ∀ hist, ChronologicalHistory hist → ∀ t ∈ Icc (0:ℝ) H, ∀ i,
      strictPastInput F.world.world t hist ω i ≤ 2) :
    ((E.supportHistory ω).toFinite H).coupledHistory=
      ((F.supportHistory ω).toFinite H).coupledHistory ∧
    ((E.supportHistory ω).toFinite H).coupledPath=
      ((F.supportHistory ω).toFinite H).coupledPath := by
  let D := (E.supportHistory ω).toFinite H
  let D0 := (F.supportHistory ω).toFinite H
  have hiE (hist : FiniteActionHistory (Fin 2)) (t : ℝ) :
      D.world.input hist t=E.world.world (max t 0) (actionPast (max t 0) hist) ω := by
    change (if E.own.data.toPhysicalNoiseData.Good ω then _ else _) = _
    rw [ite_eq_left hg]
    rfl
  have hiF (hist : FiniteActionHistory (Fin 2)) (t : ℝ) :
      D0.world.input hist t=F.world.world (max t 0) (actionPast (max t 0) hist) ω := by
    change (if F.own.data.toPhysicalNoiseData.Good ω then _ else _) = _
    rw [ite_eq_left hf]
    rfl
  refine coupled_eq D D0 hs ?_ hp hguard ?_ ?_
  · apply ContinuousMap.ext
    intro t
    funext c
    exact (E.own_driver_eq hg _ c).trans
      ((congrFun (hd ⟨t.val,t.property.1⟩ t.property.2) c).trans
        (F.own_driver_eq hf _ c).symm)
  · funext c s
    exact congrArg (fun f ↦ f c s) hscore
  · intro hist t ht z
    rw [hiE,hiF,hw]
    change assembledDrift E.mind.drift _ (historyPulse (E.mind.pause true) _ _) z=
      assembledDrift F.mind.drift _ (historyPulse (F.mind.pause true) _ _) z
    rw [hp]
    apply he
    intro i
    rw [max_eq_left ht.1]
    exact old (hist false).val (hist false).property t ht i

set_option maxHeartbeats 500000 in
-- The concrete own-run construction needs additional reduction during conversion.
/-- Every old-range protocol has exactly the same native coupled path
and both complete timed histories at every extension strength. Each run
uses its own constructed innovations and its own endogenous histories. -/
theorem old_finite (γ ε h : ℝ) (hγ : 0 ≤ γ) (hε : 0 < ε) (hh : 0 < h)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (W : ConstructedWorld (mind 0 ε h) G) (X : EquationStart G 2 2 Unit Unit)
    (hX : MemLp (fun ω ↦ (X.state ω).val) 2 G.μ) (H : ℝ≥0)
    (old : ∀ ω hist, ChronologicalHistory hist → ∀ t ∈ Icc (0:ℝ) H, ∀ i,
      strictPastInput W.world t hist ω i ≤ 2) :
    let E := experiment γ ε h hγ hε hh G hG W X hX H
    let E0 := experiment 0 ε h (by norm_num) hε hh G hG W X hX H
    ∀ᵐ ω ∂G.μ,
      ((E.supportHistory ω).toFinite H).coupledHistory=
        ((E0.supportHistory ω).toFinite H).coupledHistory ∧
      ((E.supportHistory ω).toFinite H).coupledPath=
        ((E0.supportHistory ω).toFinite H).coupledPath := by
  dsimp only
  let E := experiment γ ε h hγ hε hh G hG W X hX H
  let E0 := experiment 0 ε h (by norm_num) hε hh G hG W X hX H
  filter_upwards [E.ownPath_constant (constant γ ε h),
    E0.ownPath_constant (constant 0 ε h),
    physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,
    physicalBrownian_good_ae E0.own.data.toPhysicalNoiseData] with ω hγd h0d hg hg0
  refine primitive_old E E0 H ω hg hg0 rfl rfl rfl rfl rfl ?_ ?_ ?_
  · intro t ht
    funext c
    exact (hγd t ht c).trans (h0d t ht c).symm
  · exact drift_old γ ε h
  · exact old ω

/-- The actual full physical states agree through the old deadline. -/
theorem old_state (γ ε h : ℝ) (hγ : 0 ≤ γ) (hε : 0 < ε) (hh : 0 < h)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (W : ConstructedWorld (mind 0 ε h) G) (X : EquationStart G 2 2 Unit Unit)
    (hX : MemLp (fun ω ↦ (X.state ω).val) 2 G.μ) (H : ℝ≥0)
    (old : ∀ ω hist, ChronologicalHistory hist → ∀ t ∈ Icc (0:ℝ) H, ∀ i,
      strictPastInput W.world t hist ω i ≤ 2) :
    let E := experiment γ ε h hγ hε hh G hG W X hX H
    let E0 := experiment 0 ε h (by norm_num) hε hh G hG W X hX H
    ∀ᵐ ω ∂G.μ, ∀ t : ℝ≥0, t ≤ H →
      (E.supportHistory ω).path t=(E0.supportHistory ω).path t := by
  filter_upwards [old_finite γ ε h hγ hε hh G hG W X hX H old] with ω hω t ht
  rw [physicalGlobal_path_eq _ H t ht,physicalGlobal_path_eq _ H t ht,hω.2]

/-- Every slot of both actual clocks agrees, including deferrals. -/
theorem old_records (γ ε h : ℝ) (hγ : 0 ≤ γ) (hε : 0 < ε) (hh : 0 < h)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (W : ConstructedWorld (mind 0 ε h) G) (X : EquationStart G 2 2 Unit Unit)
    (hX : MemLp (fun ω ↦ (X.state ω).val) 2 G.μ) (H : ℝ≥0)
    (old : ∀ ω hist, ChronologicalHistory hist → ∀ t ∈ Icc (0:ℝ) H, ∀ i,
      strictPastInput W.world t hist ω i ≤ 2) :
    let E := experiment γ ε h hγ hε hh G hG W X hX H
    let E0 := experiment 0 ε h (by norm_num) hε hh G hG W X hX H
    ∀ᵐ ω ∂G.μ, ∀ c k, E.supportRecord H c k ω=E0.supportRecord H c k ω := by
  filter_upwards [old_finite γ ε h hγ hε hh G hG W X hX H old] with ω hω c k
  exact congrArg (fun hist : ClockHistories 2 ↦ (hist c).val.val k) hω.1

end
end MindFormal.ReceptionExtension
