import MindFormal.Run.A784CutWellPosed.Causal
set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

/-! The causal step on the laws of complete information.

Constructed runs under two programs that read the same before `S` have the same paths through
`S` (`programRun_cross`). If a program holds the input `u c` on `[c, c + ℓ)`, the law of the
complete information of its run at `c + ℓ` is its law at `c` carried by the constant-input kernel
of `u c` over `ℓ` (`constant_step`), whatever the program does elsewhere; the same holds for any
complete experiment with that program, given the restart coupling of its own world from time zero
(`constant_step_of_coupling`). -/

namespace MindFormal.A784CutWellPosed
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld GroupsWorld.PrimitiveGroup
  A775KilledProbe A759CompleteRestart A769RestartConsumers A764RetentionMonotone A699Shared
open scoped NNReal Topology
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  [ℱ.IsRightContinuous] (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

omit [Fintype J] in
/-- **Causality across programs.** The constructed runs of one complete entering information
under two programs that read the same before `S` have the same paths through `S`. -/
theorem programRun_cross [Finite J]
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    {u w : Program A N} (hu : Admissible (fun a ↦ (E.observed.member a).sensed) u)
    (hw : Admissible (fun a ↦ (E.observed.member a).sensed) w) {S : ℝ≥0}
    (hag : ∀ t < S, u t = w t) :
    ∀ᵐ ω ∂μ, ∀ a t, t ≤ S → (programRun hnull E hu).observed.path a t ω =
      (programRun hnull E hw).observed.path a t ω := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ S) with hS | hS
  · subst hS
    filter_upwards [runOf_initial hnull _ _ (programBound_spec hu),
      runOf_initial hnull _ _ (programBound_spec hw)] with ω h1 h2 a t ht
    rw [nonpos_iff_eq_zero.mp ht]
    exact (h1 a).trans (h2 a).symm
  · have hm (m : ℕ) : ∀ᵐ ω ∂μ, ∀ a t, t ≤ S - 1 / ((m : ℝ≥0) + 1) →
        (programRun hnull E hu).observed.path a t ω =
          (programRun hnull E hw).observed.path a t ω := by
      have hlt : S - 1 / ((m : ℝ≥0) + 1) < S := tsub_lt_self hS (by positivity)
      exact canonical_cross (G := startGroup E (programWorld hu)) (W := programWorld hw) hnull
        (fun t ht _ _ ↦ hag t (ht.trans_lt hlt))
        (canonicalRun_identifies hnull _) (canonicalRun_identifies hnull _)
    filter_upwards [ae_all_iff.mpr hm] with ω hω a t ht
    have hsub : Iio S ⊆ {t | (programRun hnull E hu).observed.path a t ω =
        (programRun hnull E hw).observed.path a t ω} := by
      intro t htS
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < S - t by
        have : (t : ℝ) < S := htS
        linarith)
      refine hω m a t ?_
      apply le_tsub_of_add_le_right
      have h1 : ((1 / ((m : ℝ≥0) + 1) : ℝ≥0) : ℝ) = 1 / ((m : ℝ) + 1) := by push_cast; ring
      have h2 : (t : ℝ) + 1 / ((m : ℝ) + 1) ≤ S := by linarith
      exact_mod_cast (show ((t + 1 / ((m : ℝ≥0) + 1) : ℝ≥0) : ℝ) ≤ S by push_cast; linarith)
    have hcl : IsClosed {t | (programRun hnull E hu).observed.path a t ω =
        (programRun hnull E hw).observed.path a t ω} :=
      isClosed_eq ((programRun hnull E hu).observed.continuous a ω)
        ((programRun hnull E hw).observed.continuous a ω)
    have hcls : closure (Iio S) = Iic S := closure_Iio' ⟨0, hS⟩
    exact hcl.closure_subset_iff.mpr hsub (hcls ▸ ht)

set_option maxHeartbeats 1000000 in
-- The kernel compares the members of two constructed runs through their constructions.
/-- **The causal step.** If the program holds an input `v` on `[c, c + ℓ)`, the law of the
complete information of its run at `c + ℓ` is its law at `c` carried by the constant-input kernel
of `v` over `ℓ`. -/
theorem constant_step (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    {u : Program A N} (hu : Admissible (fun a ↦ (E.observed.member a).sensed) u) {c ℓ : ℝ≥0}
    {v : GroupInput A N} (hv : Admissible (fun a ↦ (E.observed.member a).sensed) fun _ ↦ v)
    (hseg : ∀ t, c ≤ t → t < c + ℓ → u t = v)
    (P : WellPosed hB E.observed.member (constRespond (n := n) (V := V) (Λ := Λ) v)
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓ)) :
    μ.map (info (programRun hnull E hu).observed (c + ℓ)) =
      constKernel P ∘ₘ μ.map (info (programRun hnull E hu).observed c) := by
  have hw := hu.switch hv c
  have hworld : afterRespond (n := n) (V := V) (Λ := Λ) (switchProgram c u fun _ ↦ v) c =
      constRespond v := by
    funext t z ξ h
    simp only [afterRespond, constRespond, switchProgram, ite_eq_right_iff]
    intro h'
    exact absurd h' (not_lt.mpr le_self_add)
  have hstep := segment_step (runOf_floorOnly hnull _ _ (programBound_spec hw))
    (programRun_exogenous hnull E hw) c ℓ (retarget P rfl hworld)
  rw [segment_retarget] at hstep
  have hag := programRun_cross hnull E hu hw (S := c + ℓ) fun t ht ↦ by
    unfold switchProgram
    split_ifs with htc
    · rfl
    · exact hseg t (not_lt.mp htc) ht
  have hinfo (s : ℝ≥0) (hs : s ≤ c + ℓ) :
      info (programRun hnull E hu).observed s =ᵐ[μ] info (programRun hnull E hw).observed s := by
    filter_upwards [hag] with ω h
    simp only [info]
    rw [infoAt_congr (X := (programRun hnull E hu).observed)
      (Y := (programRun hnull E hw).observed) rfl rfl rfl fun a t ht ↦ h a t (ht.trans hs)]
  rw [Measure.map_congr (hinfo (c + ℓ) le_rfl), Measure.map_congr (hinfo c le_self_add)]
  exact hstep

include hnull in
/-- **The causal step for a complete experiment.** A complete experiment whose world is a program
holding an input `v` on `[c, c + ℓ)`, given the restart coupling of its own world from time zero:
the law of its complete information at `c + ℓ` is its law at `c` carried by the constant-input
kernel of `v` over `ℓ`. -/
theorem constant_step_of_coupling
    {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
    (floor : A674GeneralNoise.FloorOnly E) {u : Program A N} (hu : Exogenous E u)
    {Rec : Type*} [MeasurableSpace Rec] {I : Instrument A N n V Λ Unit Unit Rec}
    (P₀ : WellPosed hB E.observed.member (afterRespond (n := n) (V := V) (Λ := Λ) u 0) I)
    {c ℓ : ℝ≥0} {v : GroupInput A N}
    (hv : Admissible (fun a ↦ (E.observed.member a).sensed) fun _ ↦ v)
    (hseg : ∀ t, c ≤ t → t < c + ℓ → u t = v)
    (P : WellPosed hB E.observed.member (constRespond (n := n) (V := V) (Λ := Λ) v)
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓ)) :
    μ.map (info E.observed (c + ℓ)) = constKernel P ∘ₘ μ.map (info E.observed c) := by
  have hid := identify hnull floor hu P₀
  have hinfo (s : ℝ≥0) : info E.observed s =ᵐ[μ]
      info (programRun hnull E (admissible_of_exogenous E hu)).observed s := by
    filter_upwards [hid] with ω h
    simp only [info]
    rw [infoAt_congr (X := E.observed)
      (Y := (programRun hnull E (admissible_of_exogenous E hu)).observed) rfl rfl rfl
      fun a t _ ↦ h a t]
  rw [Measure.map_congr (hinfo (c + ℓ)), Measure.map_congr (hinfo c)]
  exact constant_step hnull E (admissible_of_exogenous E hu) hv hseg P

end
end MindFormal.A784CutWellPosed
