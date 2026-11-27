import MindFormal.Example.A630GameLearning.ReturnedInput

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630GameLearning.Source
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem endpoint_read (G : SharpPath 4 2 Unit Unit) {epsilon : ℝ}
    (he : epsilon∈Ioc (0:ℝ) (1/10000000)) (arm : Bool)
    (hd : G.data=nativeData epsilon) (hs : G.state 0=start (armZ arm))
    (hξ : ∀ t∈Icc (0:ℝ) 1,∀ c,|G.driver t.toNNReal c|≤epsilon)
    (hu : ∀ t∈Icc (0:ℝ) 1,∀ i,G.input t i≤13/40)
    (hheld : ∀ t∈Ioo (0:ℝ) 1,G.input t=heldInput (armZ arm)) (a : Fin 2) :
    0≤(mind a epsilon).reads.guards false (physicalRetract (G.state 1)) (nextLabel arm) ∧
    ∀ j : Fin 4,j≠nextLabel arm →
      0≤(mind a epsilon).reads.guards false (physicalRetract (G.state 1)) j →
      (mind a epsilon).reads.scores false (physicalRetract (G.state 1)) j <
        (mind a epsilon).reads.scores false (physicalRetract (G.state 1)) (nextLabel arm) := by
  have herr (i : Fin 4) := abs_le.mp (output_enclosure G he (armZ_bounds arm)
    hd hs hξ hu hheld (by norm_num : (1:ℝ)∈Icc 0 1) a i)
  have hc := comparison_winner arm
  have hout : nextLabel arm=0 ∨ nextLabel arm=1 := by cases arm <;> simp [nextLabel]
  have hg (i : Fin 4) : (mind a epsilon).reads.guards false (physicalRetract (G.state 1)) i =
      if i=0 ∨ i=1 then
        (mind a epsilon).reads.scores false (physicalRetract (G.state 1)) i-1/25 else -1 := by
    rw [action_guard _ _ _ (G.physical 1),action_score _ _ _ (G.physical 1)]
  constructor
  · rw [hg,ite_eq_left hout]
    linarith [he.2,(herr (nextLabel arm)).1,hc.1]
  · intro j hj hq
    have hjout : j=0 ∨ j=1 := by
      by_contra hn
      rw [hg,ite_eq_right hn] at hq
      norm_num at hq
    have hgap := hc.2 j hjout hj
    linarith [he.2,(herr (nextLabel arm)).1,(herr j).2]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
    {epsilon : ℝ} (he : epsilon∈Ioc (0:ℝ) (1/10000000)) (arm : Bool)
    {B : GroupSources→ℝ≥0→Ω→ℝ} {hB : BrownianFiltration μ ℱ B}
    {r : PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) he.1 (armZ_bounds arm)) hB}
    (L : r.Regulator)

theorem next_mark_of_path (ω : Ω) (a : Fin 2) (G : SharpPath 4 2 Unit Unit)
    (hd : G.data=nativeData epsilon)
    (hstate : ∀ t,G.state t=(complete L).observed.path a t.toNNReal ω)
    (hs : G.state 0=start (armZ arm))
    (hinput : ∀ t,G.input t=(complete L).observed.input t.toNNReal ω a)
    (hξ : ∀ t∈Icc (0:ℝ) 1,∀ c,|G.driver t.toNNReal c|≤epsilon)
    (h0 : ∀ b,(r.records 1 ω b false).val.val 0=(0,Sum.inl 0)) :
    (r.records 1 ω a false).val.val 1=(1,Sum.inl (nextLabel arm)) := by
  let E := complete L
  have hu (t : ℝ) (_ht : t∈Icc (0:ℝ) 1) (i : Fin 4) : G.input t i≤13/40 := by
    rw [hinput]
    exact input_bound t.toNNReal ω a i
  have hheld (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : G.input t=heldInput (armZ arm) := by
    rw [hinput]
    exact received_held L ω h0 ht a
  have hr := endpoint_read G he arm hd hs hξ hu hheld a
  have hguard : E.observed.nativeGuard 1 ω a false 1 =
      (mind a epsilon).reads.guards false (physicalRetract (G.state 1)) := by
    rw [A678NativeEncounter.guard_at E 1 ω a false (by norm_num : (1:ℝ)∈Icc 0 (1:ℝ))]
    rw [← hstate 1]
    rfl
  have hscore : E.observed.nativeScore 1 ω a false 1 =
      (mind a epsilon).reads.scores false (physicalRetract (G.state 1)) := by
    rw [A678NativeEncounter.score_at E 1 ω a false (by norm_num : (1:ℝ)∈Icc 0 (1:ℝ))]
    rw [← hstate 1]
    rfl
  have hrelease : E.observed.nativeRelease 1 ω a false 1=1 := by
    have hh := A678NativeEncounter.release_next E 1 ω a false 0 0 0 (h0 a)
    norm_num [E,complete,A678NativeEncounter.Prepared.complete,
      PrimitiveGroup.NativeContinuation.Regulator.observed,group,mind,withFunctions,
      RationalMind.toInstance,groupData,data] at hh ⊢
    exact hh
  have hm : E.observed.RaceMargin 1 ω a false 1 (nextLabel arm) 1 1 := {
    released := hrelease.le
    deadline := le_rfl
    before := by intro t ht hlt;rw [hrelease] at ht;exact False.elim (by linarith)
    qualifies := by rw [hguard];exact hr.1
    dominates := by
      intro t ht j hj hq
      have ht1 : t=1 := le_antisymm ht.2 ht.1
      subst t
      rw [hguard] at hq ⊢
      rw [hscore]
      exact ⟨hr.1,hr.2 j hj hq⟩ }
  obtain ⟨t,ht,hm⟩ := hm.native_mark
  have ht1 : t=1 := le_antisymm ht.2 ht.1
  rw [ht1] at hm
  exact hm

end
end MindFormal.A630GameLearning.Source
