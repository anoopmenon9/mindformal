import MindFormal.Run.HomogeneousOccupation
import MindFormal.Run.CompletionMenu
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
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
local instance : IsProbabilityMeasure (E).freshLaw := AdmittedGroup.freshLaw_probability E

/-- The state-selected listed completion or idle end as a point of the declared
segment. Its bound follows from the deadline and the menu's idle bound. -/
def completionCut (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (p : (P H).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ))) : HorizonTime (H : ℝ) :=
  ⟨(P H).stepDuration participants p, NNReal.coe_nonneg _, by
    exact_mod_cast (show (P H).stepDuration participants p ≤ H from by
      simpa only [Real.toNNReal_coe] using (P H).stepDuration_le participants p)⟩

theorem completionCut_measurable (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ)) :
    Measurable (W.completionCut admission constant complete start H participants) :=
  (measurable_coe_nnreal_real.comp ((P H).stepDuration_measurable participants)).subtype_mk

/-- The complete homogeneous state at its computed native completion. -/
def completedUpdate (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (p : (P H).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ))) : (P H).State :=
  W.stateAt admission constant complete start H p
    (W.completionCut admission constant complete start H participants p)

theorem completedUpdate_measurable (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ)) :
    Measurable (W.completedUpdate admission constant complete start H participants) := by
  apply (W.stateAt_measurable admission constant complete start H).comp
    (f := fun p : (P H).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ)) ↦
      (p, W.completionCut admission constant complete start H participants p))
  exact measurable_id.prodMk
    (W.completionCut_measurable admission constant complete start H participants)

/-- Entering and departing complete states, both native histories through
completion, and elapsed duration. No forced or absent act is removed. -/
def completedRecord (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (p : (P H).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ))) : (P H).Record × ℝ≥0 :=
  (((p.1, W.completedUpdate admission constant complete start H participants p),
    fun d ↦ ⟨(P H).cutHistory p
      (W.completionCut admission constant complete start H participants p) d,
      censorHistory_chronological _ (((P H).residual p).history d).property⟩),
    (P H).stepDuration participants p)

theorem completedRecord_measurable (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ)) :
    Measurable (W.completedRecord admission constant complete start H participants) := by
  refine ((measurable_fst.prodMk
    (W.completedUpdate_measurable admission constant complete start H participants)).prodMk
      (Measurable.of_eval fun d ↦ ?_)).prodMk ((P H).stepDuration_measurable participants)
  exact (((P H).cutHistory_measurable d).comp
    (measurable_id.prodMk (W.completionCut_measurable admission constant complete start H
      participants))).subtype_mk

/-- The original complete record at the declared completion. Its states,
times and future schedules are all read from the original own-noise run. -/
def actualCompletedRecord (τ : Ω → ℝ≥0) (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (ω : Ω) :
    (P H).Record × ℝ≥0 :=
  let σ := W.completionTime admission constant complete start τ H participants
  (((X τ ω, X σ ω), W.actualHistories admission constant complete start τ (σ ω - τ ω) ω),
    σ ω - τ ω)

/-- The entire completed record equals its measurable segment read on
the original fresh sources. In particular, all endpoint coordinates and
both truncated native histories are identified, not supplied as premises. -/
theorem completedRecord_actual (τ : Ω → ℝ≥0) (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ)) :
    W.actualCompletedRecord admission constant complete start τ H participants =ᵐ[G.μ]
      fun ω ↦ W.completedRecord admission constant complete start H participants
        (X τ ω, fresh τ ω) := by
  let σ := W.completionTime admission constant complete start τ H participants
  let δ := fun ω ↦ σ ω - τ ω
  have hd : ∀ ω, δ ω ≤ H := fun ω ↦ tsub_le_iff_right.mpr (by
    simpa only [add_comm] using
      (W.completionTime_bounds admission constant complete start τ H participants ω).2)
  have hsum : (fun ω ↦ τ ω + δ ω) = σ := by
    funext ω
    exact add_tsub_cancel_of_le
      (W.completionTime_bounds admission constant complete start τ H participants ω).1
  have hs := W.stateAt_actual admission constant complete start τ δ H hd
  rw [hsum] at hs
  filter_upwards [hs,
    W.stepDuration_actual admission constant complete start τ H participants,
    W.continuation_variable admission constant complete start τ (fun _ ↦ H)] with ω hx hc hH
  let q := (X τ ω, fresh τ ω)
  have hdur : δ ω = (P H).stepDuration participants q := by
    change W.completionTime admission constant complete start τ H participants ω - τ ω = _
    rw [hc, add_tsub_cancel_left]
  have hcut : (⟨δ ω, (δ ω).coe_nonneg, hd ω⟩ : HorizonTime (H : ℝ)) =
      W.completionCut admission constant complete start H participants q :=
    Subtype.ext (congrArg (fun t : ℝ≥0 ↦ (t : ℝ)) hdur)
  apply Prod.ext
  · apply Prod.ext
    · apply Prod.ext
      · rfl
      · exact hx.trans (congrArg (W.stateAt admission constant complete start H q) hcut)
    · funext d
      apply Subtype.ext
      change (((((E).data.globalData ω).toFinite (τ ω + δ ω)).futureHistories _ d).val) = _
      rw [physicalGroupGlobal_future_censor ((E).data.globalData ω) (τ ω) (δ ω) H (hd ω),
        hH.1]
      have hh := congrArg (fun t ↦ (P H).cutHistory q t d) hcut
      simpa only [completedRecord, CurrentSegmentProgram.cutHistory, Real.toNNReal_coe, q]
        using hh
  · exact hdur

/-- The original full current state at declared completion is the
computed random-duration update, on the minds' own probability space. -/
theorem completedUpdate_actual (τ : Ω → ℝ≥0) (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ)) :
    X (W.completionTime admission constant complete start τ H participants) =ᵐ[G.μ] fun ω ↦
      W.completedUpdate admission constant complete start H participants (X τ ω, fresh τ ω) :=
  (W.completedRecord_actual admission constant complete start τ H participants).fun_comp
    (fun r ↦ r.1.1.2)

/-- Every integrable measurable read of the complete random-duration
record has its computed fresh-source conditional law given the entire
stopped past. This includes arbitrary joint marks of both native clocks. -/
theorem completedRecord_condExp {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (f : (P H).Record × ℝ≥0 → ℝ) (hf : Measurable f)
    (hi : Integrable (fun ω ↦ f
      (W.actualCompletedRecord admission constant complete start τ H participants ω)) G.μ) :
    G.μ[fun ω ↦ f (W.actualCompletedRecord admission constant complete start τ H participants ω)
      | hτ.measurableSpace] =ᵐ[G.μ] fun ω ↦ ∫ w, f
        (W.completedRecord admission constant complete start H participants (X τ ω,w))
          ∂(E).freshLaw := by
  have := G.probability
  have he :=
    (W.completedRecord_actual admission constant complete start τ H participants).fun_comp f
  exact (condExp_congr_ae he).trans
    (W.world.sourceLaw.condExp_continuousFuture complete hτ
      (W.currentState_measurable admission constant complete start hτ)
      (hf.comp (W.completedRecord_measurable admission constant complete start H participants))
      (hi.congr he))

end HomogeneousGroupWorld
end
end MindFormal
