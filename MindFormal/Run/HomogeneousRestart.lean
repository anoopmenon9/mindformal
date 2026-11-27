import MindFormal.Run.HomogeneousCurrent
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory RetainedClock
open scoped NNReal

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]

set_option backward.isDefEq.respectTransparency false in
/-- The independently solved shorter run contains exactly the closed
native prefix of the longer run, including a hit at the cut itself. -/
theorem physicalGroupGlobal_closed_history (D : PhysicalGroupGlobalData A N n T Λ)
    (L : ℝ≥0) (c : HorizonTime (L : ℝ)) (d : A × Bool) :
    ((D.toFinite ⟨c, c.property.1⟩).history d).val =
      nativeActionHistory (((D.toFinite L).observe (D.toFinite L).path d).closedPrefix
        c c.property.2) := by
  have hh : ((D.toFinite ⟨c, c.property.1⟩).history d).val =
      nativeActionHistory ((D.toFinite ⟨c, c.property.1⟩).observe
        (D.toFinite ⟨c, c.property.1⟩).path d) :=
    (physical_group_solution (D.toFinite ⟨c, c.property.1⟩) d.1).2 d.2
  rw [hh]
  apply Subtype.ext
  funext k
  have he := physicalGroupGlobal_event_censor D ⟨c, c.property.1⟩ L c.property.2 d k
  change D.finiteEvent ⟨c, c.property.1⟩ d k =
    censorNativeEvent (c : ℝ) (D.finiteEvent L d k) at he
  dsimp only [nativeActionHistory, NativeSchedule.closedPrefix, restrictNativeSearch]
  unfold PhysicalGroupGlobalData.finiteEvent at he
  rw [he]

namespace HomogeneousGroupWorld
variable {I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J}
  {G : EquationGround Ω J}
  (W : HomogeneousGroupWorld I G) (admission : ∀ a, InstanceAdmission (I a))
  (constant : ∀ a, ConstantInstanceNoise (I a)) (complete : CompletedEquationGround G)
  (start : (a : A) → EquationStart G (N a) (n a) (T a) (Λ a))

local notation "E" => W.group admission constant complete start

/-- The finite solver's cut state equals the actual `currentMinds` and
computed world memory, almost surely, at every sample-dependent finite cut
and horizon. No stopping assumption is needed for this pathwise identity. -/
theorem cutState_actual (τ L : Ω → ℝ≥0) (hc : ∀ ω, τ ω ≤ L ω) :
    ∀ᵐ ω ∂G.μ,
      W.cutState admission constant complete start
        (fun a ↦ (start a).state ω, W.world.initial ω, W.world.sources ω)
        (L ω) ⟨τ ω, (τ ω).coe_nonneg, hc ω⟩ =
      W.currentState admission constant complete start τ ω := by
  filter_upwards [admittedGroup_replay_data E] with ω he
  let D := (E).data.globalData ω
  let c : HorizonTime (L ω : ℝ) := ⟨τ ω, (τ ω).coe_nonneg, hc ω⟩
  have hh (d : A × Bool) : ((D.toFinite (τ ω)).history d).val =
      nativeActionHistory (((D.toFinite (L ω)).observe (D.toFinite (L ω)).path d).closedPrefix
        (τ ω) (hc ω)) := physicalGroupGlobal_closed_history D (L ω) c d
  unfold cutState
  rw [he]
  apply Prod.ext
  · funext a
    apply Prod.ext
    · exact (physicalGroupGlobal_path_eq D (L ω) (τ ω) (hc ω) a).symm
    · apply Prod.ext
      · change remainingPulse (τ ω) ((I a).pause true) 0 _ =
          remainingPulse (τ ω) ((I a).pause true) 0 _
        rw [← hh (a,true)]
      · funext b
        change remainingRelease (τ ω) ((I a).pause b) 0 _ =
          (release ((I a).pause b) _ - τ ω).toNNReal
        rw [← hh (a,b)]
        unfold remainingRelease
        have hr : 0 ≤ release ((I a).pause b) ((D.toFinite (τ ω)).history (a,b)).val := by
          have hn := native_next_release_nonneg
            ((D.toFinite (τ ω)).observe (D.toFinite (τ ω)).path (a,b))
          rw [← release_native] at hn
          have heq : ((D.toFinite (τ ω)).history (a,b)).val =
              nativeActionHistory ((D.toFinite (τ ω)).observe (D.toFinite (τ ω)).path (a,b)) :=
            (physical_group_solution (D.toFinite (τ ω)) a).2 b
          rw [heq]
          exact hn
        simp only [NNReal.coe_zero, max_eq_right hr]
        rfl
  · change W.advance _ _ (τ ω) _ = W.advance _ _ (τ ω) _
    congr 1
    funext a
    exact (hh (a,false)).symm

end HomogeneousGroupWorld
end
end MindFormal
