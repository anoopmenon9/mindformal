import MindFormal.Run.HomogeneousEndpoint
import MindFormal.Run.NativeFuturePrefix
import MindFormal.Run.CurrentOccupation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory RetainedClock
open scoped NNReal

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]
  {I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J}
  {G : EquationGround Ω J}

namespace HomogeneousGroupWorld
variable (W : HomogeneousGroupWorld I G) (admission : ∀ a, InstanceAdmission (I a))
  (constant : ∀ a, ConstantInstanceNoise (I a)) (complete : CompletedEquationGround G)
  (start : (a : A) → EquationStart G (N a) (n a) (T a) (Λ a))

local notation "E" => W.group admission constant complete start
local notation "X" => W.currentState admission constant complete start
local notation "P" => W.program admission constant complete start
local notation "fresh" => BrownianFiltration.continuousFuture
  (Sum.elim G.brownian W.world.privateSource)

/-- Full homogeneous current state at any time inside the existing
segment. Memory is advanced using its actual closed native action prefix. -/
def stateAt (H : ℝ≥0) (p : (P H).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ)))
    (t : HorizonTime (H : ℝ)) : (P H).State :=
  ((P H).mindsAt p t, W.advance p.1.2 p.2 ⟨t,t.property.1⟩
    (fun a ↦ (P H).cutHistory p t (a,false)))

/-- Joint measurability includes world memory and both native clocks. -/
theorem stateAt_measurable (H : ℝ≥0) :
    Measurable (fun p : ((P H).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ))) ×
      HorizonTime (H : ℝ) ↦ W.stateAt admission constant complete start H p.1 p.2) := by
  apply Measurable.prodMk (P H).mindsAt_measurable
  let records (p : ((P H).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ))) ×
      HorizonTime (H : ℝ)) : FiniteClocks.Histories A N :=
    fun a ↦ ⟨(P H).cutHistory p.1 p.2 (a,false),
      censorHistory_chronological _ (((P H).residual p.1).history (a,false)).property⟩
  have hr : Measurable records := Measurable.of_eval fun a ↦
    ((P H).cutHistory_measurable (a,false)).subtype_mk
  exact W.advance_joint.comp
    (((measurable_fst.fst.snd.prodMk measurable_fst.snd).prodMk hr).prodMk
      ((measurable_subtype_coe.comp measurable_snd).subtype_mk))

/-- The full in-segment read at the horizon is the existing update. -/
theorem stateAt_endpoint (H : ℝ≥0)
    (p : (P H).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ))) :
    W.stateAt admission constant complete start H p ⟨H,H.coe_nonneg,le_rfl⟩ =
      (P H).update p := by
  apply Prod.ext
  · exact (P H).mindsAt_endpoint p
  · change W.advance _ _ H _ = W.advance _ _ H _
    congr 1
    funext a
    exact (P H).cutHistory_endpoint p (a,false)

/-- The proved original continuation identity holds for arbitrary finite
sample-dependent elapsed horizons on one almost-sure event. -/
theorem continuation_variable (τ H : Ω → ℝ≥0) :
    ∀ᵐ ω ∂G.μ,
      let c : HorizonTime ((τ ω + H ω : ℝ≥0) : ℝ) :=
        ⟨τ ω, (τ ω).coe_nonneg, by
          change (τ ω : ℝ) ≤ τ ω + H ω; linarith [(H ω).coe_nonneg]⟩
      let D := ((E).data.globalData ω).toFinite (τ ω + H ω)
      D.futureHistories c = ((P (H ω)).residual (X τ ω, fresh τ ω)).history ∧
        ∀ a (t : HorizonTime (H ω : ℝ)),
          ((P (H ω)).residual (X τ ω, fresh τ ω)).path a t =
            ((E).data.globalData ω).path a (τ ω + ⟨t,t.property.1⟩) := by
  filter_upwards [admittedGroup_replay_data E,
    W.cutState_actual admission constant complete start τ (fun ω ↦ τ ω + H ω)
      (fun _ ↦ le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ _ from bot_le))] with ω hd hs
  let p : (E).ReplayInput := (fun a ↦ (start a).state ω, W.world.initial ω, W.world.sources ω)
  let c : HorizonTime ((τ ω + H ω : ℝ≥0) : ℝ) :=
    ⟨τ ω, (τ ω).coe_nonneg, by
      change (τ ω : ℝ) ≤ τ ω + H ω; linarith [(H ω).coe_nonneg]⟩
  have he := W.cut_continuation admission constant complete start p (τ ω + H ω) c
  have hsize : (⟨((τ ω + H ω : ℝ≥0) : ℝ) - c,
      sub_nonneg.mpr c.property.2⟩ : ℝ≥0) = H ω := by
    apply NNReal.eq
    change (τ ω : ℝ) + H ω - τ ω = H ω
    ring
  have hh := he.1
  rw [hsize, hs] at hh
  change (((E).replayData p).toFinite (τ ω + H ω)).futureHistories c = _ at hh
  rw [hd] at hh
  refine ⟨hh, ?_⟩
  intro a t
  let K : ℝ≥0 := ⟨((τ ω + H ω : ℝ≥0) : ℝ) - c, sub_nonneg.mpr c.property.2⟩
  have ht : (t : ℝ) ∈ Icc 0 (((τ ω + H ω : ℝ≥0) : ℝ) - c) := by
    refine ⟨t.property.1, ?_⟩
    change (t : ℝ) ≤ (K : ℝ)
    rw [show K = H ω from hsize]
    exact t.property.2
  have hv : (((P K).residual
      (W.cutState admission constant complete start p (τ ω + H ω) c,
        fun j ↦ SourceReplay.shifted ⟨c,c.property.1⟩ (p.2.2 j))).path a).IccExtend
          K.coe_nonneg t =
      ((((E).replayData p).toFinite (τ ω + H ω)).path a).IccExtend
        (τ ω + H ω).coe_nonneg (c+t) := by
    rw [← he.2]
    exact shiftPath_extend (τ ω + H ω).coe_nonneg c _ t ht
  rw [show K = H ω from hsize, hs, hd] at hv
  refine (Set.IccExtend_val (H ω).coe_nonneg
    (((P (H ω)).residual (X τ ω, fresh τ ω)).path a) t).symm.trans (hv.trans ?_)
  let u : HorizonTime ((τ ω + H ω : ℝ≥0) : ℝ) :=
    ⟨(c : ℝ)+t, add_nonneg c.property.1 t.property.1, by linarith [ht.2]⟩
  let v : ℝ≥0 := ⟨t,t.property.1⟩
  have hvle : v ≤ H ω := t.property.2
  have hpath := physicalGroupGlobal_path_eq ((E).data.globalData ω) (τ ω + H ω)
    (τ ω + v) (add_le_add le_rfl hvle) a
  exact (Set.IccExtend_val (τ ω + H ω).coe_nonneg
    ((((E).data.globalData ω).toFinite (τ ω + H ω)).path a) u).trans hpath.symm

/-- Every coordinate of the original endpoint is identified even when
the elapsed horizon depends on the realized sources. No stopping premise
or supplied restart certificate is used in this pathwise identity. -/
theorem update_variable (τ H : Ω → ℝ≥0) :
    X (fun ω ↦ τ ω + H ω) =ᵐ[G.μ]
      fun ω ↦ (P (H ω)).update (X τ ω, fresh τ ω) := by
  filter_upwards [W.cutState_actual admission constant complete start τ (fun ω ↦ τ ω + H ω)
    (fun _ ↦ le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ _ from bot_le)),
    W.endpoint_actual admission constant complete start (fun ω ↦ τ ω + H ω)] with ω hs he
  let p : (E).ReplayInput := (fun a ↦ (start a).state ω, W.world.initial ω, W.world.sources ω)
  let c : HorizonTime ((τ ω + H ω : ℝ≥0) : ℝ) :=
    ⟨τ ω, (τ ω).coe_nonneg, by
      change (τ ω : ℝ) ≤ τ ω + H ω; linarith [(H ω).coe_nonneg]⟩
  have hu := W.cut_update admission constant complete start p (τ ω + H ω) c
  have hsize : (⟨((τ ω + H ω : ℝ≥0) : ℝ) - c,
      sub_nonneg.mpr c.property.2⟩ : ℝ≥0) = H ω := by
    apply NNReal.eq
    change (τ ω : ℝ) + H ω - τ ω = H ω
    ring
  dsimp only at hu
  rw [hsize, hs, he] at hu
  exact hu.symm

/-- The measurable full-state read at any bounded random elapsed time
equals the original current state, on the minds' own sources. -/
theorem stateAt_actual (τ δ : Ω → ℝ≥0) (H : ℝ≥0) (hδ : ∀ ω, δ ω ≤ H) :
    X (fun ω ↦ τ ω + δ ω) =ᵐ[G.μ] fun ω ↦
      W.stateAt admission constant complete start H (X τ ω, fresh τ ω)
        ⟨δ ω, (δ ω).coe_nonneg, hδ ω⟩ := by
  filter_upwards [W.continuation_variable admission constant complete start τ (fun _ ↦ H),
    W.continuation_variable admission constant complete start τ δ,
    W.update_variable admission constant complete start τ δ] with ω hH ht hu
  rw [hu]
  let q := (X τ ω, fresh τ ω)
  let t : HorizonTime (H : ℝ) := ⟨δ ω, (δ ω).coe_nonneg, hδ ω⟩
  have hh (d : A × Bool) :
      (((P (δ ω)).residual q).history d).val = (P H).cutHistory q t d := by
    rw [CurrentSegmentProgram.cutHistory, ← hH.1, ← ht.1]
    simpa only [t, Real.toNNReal_coe] using
      physicalGroupGlobal_future_censor ((E).data.globalData ω) (τ ω) (δ ω) H (hδ ω) d
  have hx (a : A) : ((P (δ ω)).residual q).path a ⟨δ ω,(δ ω).coe_nonneg,le_rfl⟩ =
      ((P H).residual q).path a t := by
    exact (ht.2 a ⟨δ ω,(δ ω).coe_nonneg,le_rfl⟩).trans (hH.2 a t).symm
  apply Prod.ext
  · funext a
    apply Prod.ext (hx a)
    apply Prod.ext
    · change remainingPulse _ _ _ _ = remainingPulse _ _ _ _
      rw [hh (a,true)]
      rfl
    · funext b
      change remainingRelease _ _ _ _ = remainingRelease _ _ _ _
      rw [hh (a,b)]
      rfl
  · change W.advance _ _ (δ ω) _ = W.advance _ _ (δ ω) _
    congr 1
    funext a
    exact hh (a,false)

/-- A current state read depends on the cut's value at that realization. -/
theorem currentState_time_congr (τ σ : Ω → ℝ≥0) (ω : Ω) (h : τ ω = σ ω) :
    X τ ω = X σ ω := by
  unfold currentState currentMemory AdmittedGroup.currentMinds
  rw [h]

/-- One almost-sure event identifies the full current-state path inside
the segment. Arbitrary sample-dependent cuts in `stateAt_actual` allow a
choice of a failing time, so no uncountable intersection is presumed. -/
theorem stateAt_actual_path (τ : Ω → ℝ≥0) (H : ℝ≥0) :
    ∀ᵐ ω ∂G.μ, ∀ t : HorizonTime (H : ℝ),
      X (fun η ↦ τ η + ⟨t,t.property.1⟩) ω =
        W.stateAt admission constant complete start H (X τ ω, fresh τ ω) t := by
  classical
  let F (ω : Ω) (t : HorizonTime (H : ℝ)) : Prop :=
    X (fun η ↦ τ η + ⟨t,t.property.1⟩) ω =
      W.stateAt admission constant complete start H (X τ ω, fresh τ ω) t
  let pick (ω : Ω) : HorizonTime (H : ℝ) :=
    if h : ∃ t, ¬ F ω t then h.choose else ⟨0,le_rfl,H.coe_nonneg⟩
  let δ (ω : Ω) : ℝ≥0 := ⟨pick ω,(pick ω).property.1⟩
  have hd : ∀ ω, δ ω ≤ H := fun ω ↦ (pick ω).property.2
  filter_upwards [W.stateAt_actual admission constant complete start τ δ H hd] with ω he
  intro t
  by_contra hn
  have hb : ∃ t, ¬ F ω t := ⟨t,hn⟩
  have hbad : ¬ F ω (pick ω) := by
    dsimp only [pick]
    rw [dite_eq_left hb]
    exact hb.choose_spec
  apply hbad
  exact (W.currentState_time_congr admission constant complete start
    (fun η ↦ τ η + ⟨pick ω,(pick ω).property.1⟩) (fun η ↦ τ η + δ η) ω rfl).trans he

end HomogeneousGroupWorld
end
end MindFormal
