import MindFormal.Run.A876FoundationsRepair.NativeEvents
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

namespace MindFormal.A876FoundationsRepair
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter ItoFiltration GroupsWorld GroupsWorld.PrimitiveGroup
open scoped NNReal Topology

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {G : PrimitiveGroup μ ℱ A N n V Λ J} {H : ℝ≥0}

theorem accepted_match (r r' : FiniteNativeContinuation G hB H)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) (k : ℕ) :
    ∀ᵐ ω ∂μ, (acceptedStage r k).time ω = (acceptedStage r' k).time ω ∧
      (acceptedStage r k).hist ω = (acceptedStage r' k).hist ω := by
  induction k with
  | zero => exact .of_forall fun _ ↦ ⟨rfl, rfl⟩
  | succ k ih =>
    have hp := accepted_paths r r' k hnull (ih.mono fun _ h ↦ h.2)
    filter_upwards [ih, hp] with ω hi hp
    have ht := stage_nextTime_eq (acceptedStage r k) (acceptedStage r' k) hi.1 hi.2 hp
    refine ⟨ht, ?_⟩
    funext a c
    apply Subtype.ext
    change censorHistory ((acceptedStage r k).nextTime H ω)
        ((acceptedStage r k).records H ω a c).val =
      censorHistory ((acceptedStage r' k).nextTime H ω)
        ((acceptedStage r' k).records H ω a c).val
    rw [← ht]
    exact stage_censor_eq (acceptedStage r k) (acceptedStage r' k)
      (fun a t h ↦ hp a t (le_min h (ht ▸ h))) a c

/-- Native own-feedback uniqueness with arbitrary finite entering state,
both releases, live pulses, fixed reads/tie order and causal world. The
finite event induction proves the record identification; it is not a field. -/
theorem finite_native_unique (r r' : FiniteNativeContinuation G hB H)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∀ᵐ ω ∂μ, ∀ a t, r.carrier.state a t ω = r'.carrier.state a t ω := by
  have hp := accepted_paths r r' (G.stageBound H) hnull
    ((accepted_match r r' hnull (G.stageBound H)).mono fun _ h ↦ h.2)
  filter_upwards [hp] with ω hp a t
  apply hp a t
  have ht := (acceptedStage r (G.stageBound H)).le_nextTime H ω
  have ht' := (acceptedStage r' (G.stageBound H)).le_nextTime H ω
  rw [accepted_final_time r hnull ω] at ht
  rw [accepted_final_time r' hnull ω] at ht'
  rw [top_le_iff.mp ht, top_le_iff.mp ht']
  exact le_top

/-- The finite native comparisons glue on the original Brownian ground
to indistinguishability of maximal continuations, without moment bounds. -/
theorem native_unique (r r' : NativeContinuation G hB)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∀ᵐ ω ∂μ, ∀ a t, r.path a t ω = r'.path a t ω := by
  filter_upwards [r.identifies, r'.identifies,
    ae_all_iff.mpr fun k ↦ finite_native_unique (r.finite k) (r'.finite k) hnull]
      with ω hi hi' he a t
  obtain ⟨k, hk⟩ := exists_nat_ge t
  rw [hi k a t hk, hi' k a t hk]
  exact he k a t

/-- Complete native equality includes both endogenous records on every
finite horizon and every coordinate write over every subinterval. The
original loading and all II/III/D4 coordinates are retained in the paths. -/
theorem native_complete_equality (r r' : NativeContinuation G hB)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∀ᵐ ω ∂μ,
      (∀ a t, r.path a t ω = r'.path a t ω) ∧
      (∀ H a, r.records H ω a = r'.records H ω a) ∧
      ∀ a s t c, r.path a t ω c - r.path a s ω c = r'.path a t ω c - r'.path a s ω c := by
  filter_upwards [native_unique r r' hnull] with ω hp
  refine ⟨hp, ?_, fun a s t c ↦ by rw [hp a t, hp a s]⟩
  intro H a
  have he := carriedProcRecords_prefix (G.member a).reads (G.member a).pause
    (G.admission a).pause_positive (G.release a) (r.continuous a) (r'.continuous a)
    (S := H) (T := H) le_rfl ω (fun t _ ↦ hp a t)
  have hs := carriedProcRecords_prefix (G.member a).reads (G.member a).pause
    (G.admission a).pause_positive (G.release a) (r'.continuous a) (r'.continuous a)
    (S := H) (T := H) le_rfl ω (fun _ _ ↦ rfl)
  exact he.trans hs.symm

/-- Existence is the installed native constructor; uniqueness of all its
qualified own-feedback continuations is the event proof above. -/
theorem exists_unique_native_continuation
    (G : PrimitiveGroup μ ℱ A N n V Λ J) (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∃ r : NativeContinuation G hB, ∀ r' : NativeContinuation G hB,
      ∀ᵐ ω ∂μ,
        (∀ a t, r.path a t ω = r'.path a t ω) ∧
        (∀ H a, r.records H ω a = r'.records H ω a) ∧
        ∀ a s t c, r.path a t ω c - r.path a s ω c =
          r'.path a t ω c - r'.path a s ω c := by
  obtain ⟨r⟩ := PrimitiveGroup.exists_native_continuation G hB hnull
  exact ⟨r, fun r' ↦ native_complete_equality r r' hnull⟩

end
end MindFormal.A876FoundationsRepair
