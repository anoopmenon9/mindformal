import MindFormal.Run.A784CutWellPosed.Step
import MindFormal.Chapters.Ch07.A775KilledProbe.Contrasts
set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

/-! RC4.3: the finite lesson-order contrast through the complete transitions.

Two lessons `v₁` for `ℓ₁` and `v₂` for `ℓ₂`, given in either order to the same mind from the
same complete entering law `μ₀`, then the same subsequent program (delay and probe). By the
causal step each lesson has one complete transition operator `K_j`, the constant-input kernel of
its input over its duration, whichever order it is given in. Successive conditioning gives
`ΔE𝒵 = μ₀ (K₁K₂ - K₂K₁) 𝒵` for every learned read (`lesson_order`) and
`ΔF = μ₀ (K₁K₂ - K₂K₁) H_after` for the recall probability, `H_after` the recall probability in
the subsequent delay and probe; the sign of each contrast is the sign of its scalar evaluation;
all future tests agree exactly when the signed endpoint measure annihilates them; commuting
operators give a zero contrast for every preparation; and at a nonpositive recall level every probe
probability is one, so the recall instrument annihilates every learned-state difference. -/

namespace MindFormal.A784CutWellPosed
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld A775KilledProbe A759CompleteRestart
  A769RestartConsumers A764RetentionMonotone A699Shared A760RecallComparison
open scoped NNReal Topology

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

omit [Fintype J] in
/-- At a nonpositive level every probe recalls: activity is never negative. -/
theorem probeHit_certain (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (i : Fin (N a)) (p ℓ : ℝ≥0) {α : ℝ} (hα : α ≤ 0) :
    μ.real (probeHit E a i p ℓ α) = 1 := by
  have hs := probeHit_measurable E a i p ℓ α
  have hae : ∀ᵐ ω ∂μ, ω ∈ probeHit E a i p ℓ α := by
    filter_upwards [E.observed.physical] with ω hω
    refine ⟨0, zero_le, ?_⟩
    rw [add_zero]
    exact hα.trans ((hω a p).1 i)
  have h : μ (probeHit E a i p ℓ α)ᶜ = 0 := ae_iff.mp hae
  rw [Measure.real, (prob_compl_eq_zero_iff hs).mp h, ENNReal.toReal_one]

variable [ℱ.IsRightContinuous] (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

include hnull in
/-- **RC4.3, the finite lesson-order contrast.** -/
theorem lesson_order
    {E E' : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
    (floor : A674GeneralNoise.FloorOnly E) (floor' : A674GeneralNoise.FloorOnly E')
    (hm : E'.observed.member = E.observed.member)
    {u u' : Program A N} (hu : Exogenous E u) (hu' : Exogenous E' u')
    {Rec Rec' : Type*} [MeasurableSpace Rec] [MeasurableSpace Rec']
    {I : Instrument A N n V Λ Unit Unit Rec} {I' : Instrument A N n V Λ Unit Unit Rec'}
    (P₀ : WellPosed hB E.observed.member (afterRespond (n := n) (V := V) (Λ := Λ) u 0) I)
    (P₀' : WellPosed hB E'.observed.member (afterRespond (n := n) (V := V) (Λ := Λ) u' 0) I')
    {v₁ v₂ : GroupInput A N} {ℓ₁ ℓ₂ : ℝ≥0}
    (hv₁ : Admissible (fun a ↦ (E.observed.member a).sensed) fun _ ↦ v₁)
    (hv₂ : Admissible (fun a ↦ (E.observed.member a).sensed) fun _ ↦ v₂)
    (h₁ : ∀ t < ℓ₁, u t = v₁) (h₂ : ∀ t, ℓ₁ ≤ t → t < ℓ₁ + ℓ₂ → u t = v₂)
    (h₂' : ∀ t < ℓ₂, u' t = v₂) (h₁' : ∀ t, ℓ₂ ≤ t → t < ℓ₂ + ℓ₁ → u' t = v₁)
    (hafter : ∀ t, ℓ₁ + ℓ₂ ≤ t → u' t = u t)
    (hμ₀ : μ.map (info E'.observed 0) = μ.map (info E.observed 0))
    (K₁ : WellPosed hB E.observed.member (constRespond (n := n) (V := V) (Λ := Λ) v₁)
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓ₁))
    (K₂ : WellPosed hB E.observed.member (constRespond (n := n) (V := V) (Λ := Λ) v₂)
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓ₂))
    {d ℓ : ℝ≥0}
    (Pd : WellPosed hB E.observed.member (afterRespond (n := n) (V := V) (Λ := Λ) u (ℓ₁ + ℓ₂))
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) d))
    (Pp : WellPosed hB E.observed.member
      (afterRespond (n := n) (V := V) (Λ := Λ) u (ℓ₁ + ℓ₂ + d))
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓ))
    (a : A) (i : Fin (N a)) (α : ℝ) :
    let μ₀ := μ.map (info E.observed 0)
    let ν₁₂ := constKernel K₂ ∘ₘ (constKernel K₁ ∘ₘ μ₀)
    let ν₂₁ := constKernel K₁ ∘ₘ (constKernel K₂ ∘ₘ μ₀)
    let H := act (stateKernel (segment Pd)) (success Pp a i α)
    (μ.map (info E.observed (ℓ₁ + ℓ₂)) = ν₁₂ ∧ μ.map (info E'.observed (ℓ₁ + ℓ₂)) = ν₂₁) ∧
    (∀ Z : Info A N n V Λ → ℝ, Measurable Z →
      ∫ ω, Z (info E.observed (ℓ₁ + ℓ₂) ω) ∂μ - ∫ ω, Z (info E'.observed (ℓ₁ + ℓ₂) ω) ∂μ =
        ∫ z, Z z ∂ν₁₂ - ∫ z, Z z ∂ν₂₁) ∧
    (μ.real (probeHit E a i (ℓ₁ + ℓ₂ + d) ℓ α) - μ.real (probeHit E' a i (ℓ₁ + ℓ₂ + d) ℓ α) =
        ∫ z, H z ∂ν₁₂ - ∫ z, H z ∂ν₂₁) ∧
    (0 < μ.real (probeHit E a i (ℓ₁ + ℓ₂ + d) ℓ α) - μ.real (probeHit E' a i (ℓ₁ + ℓ₂ + d) ℓ α) ↔
        0 < ∫ z, H z ∂ν₁₂ - ∫ z, H z ∂ν₂₁) ∧
    (μ.real (probeHit E a i (ℓ₁ + ℓ₂ + d) ℓ α) - μ.real (probeHit E' a i (ℓ₁ + ℓ₂ + d) ℓ α) = 0 ↔
        ∫ z, H z ∂ν₁₂ - ∫ z, H z ∂ν₂₁ = 0) ∧
    (μ.real (probeHit E a i (ℓ₁ + ℓ₂ + d) ℓ α) - μ.real (probeHit E' a i (ℓ₁ + ℓ₂ + d) ℓ α) < 0 ↔
        ∫ z, H z ∂ν₁₂ - ∫ z, H z ∂ν₂₁ < 0) ∧
    (∀ 𝒯 : Set (Info A N n V Λ → ℝ), (∀ f ∈ 𝒯, Measurable f) →
      ((∀ f ∈ 𝒯, ∫ ω, f (info E.observed (ℓ₁ + ℓ₂) ω) ∂μ =
          ∫ ω, f (info E'.observed (ℓ₁ + ℓ₂) ω) ∂μ) ↔
        ∀ f ∈ 𝒯, ∫ z, f z ∂ν₁₂ = ∫ z, f z ∂ν₂₁)) ∧
    (constKernel K₂ ∘ₖ constKernel K₁ = constKernel K₁ ∘ₖ constKernel K₂ →
      ∀ ν : Measure (Info A N n V Λ),
        constKernel K₂ ∘ₘ (constKernel K₁ ∘ₘ ν) = constKernel K₁ ∘ₘ (constKernel K₂ ∘ₘ ν)) ∧
    (α ≤ 0 → μ.real (probeHit E a i (ℓ₁ + ℓ₂ + d) ℓ α) = 1 ∧
      μ.real (probeHit E' a i (ℓ₁ + ℓ₂ + d) ℓ α) = 1 ∧
      ∫ z, H z ∂ν₁₂ - ∫ z, H z ∂ν₂₁ = 0) := by
  intro μ₀ ν₁₂ ν₂₁ H
  have hv₁' : Admissible (fun a ↦ (E'.observed.member a).sensed) fun _ ↦ v₁ := hm ▸ hv₁
  have hv₂' : Admissible (fun a ↦ (E'.observed.member a).sensed) fun _ ↦ v₂ := hm ▸ hv₂
  -- the two laws at the end of the lessons
  have e1 := constant_step_of_coupling hnull floor hu P₀ (c := 0) (ℓ := ℓ₁) hv₁
    (fun t _ ht ↦ h₁ t (by simpa using ht)) K₁
  have e2 := constant_step_of_coupling hnull floor hu P₀ (c := ℓ₁) (ℓ := ℓ₂) hv₂
    (fun t ht ht' ↦ h₂ t ht ht') K₂
  have e1' := constant_step_of_coupling hnull floor' hu' P₀' (c := 0) (ℓ := ℓ₂) hv₂'
    (fun t _ ht ↦ h₂' t (by simpa using ht)) (retarget K₂ hm rfl)
  have e2' := constant_step_of_coupling hnull floor' hu' P₀' (c := ℓ₂) (ℓ := ℓ₁) hv₁'
    (fun t ht ht' ↦ h₁' t ht ht') (retarget K₁ hm rfl)
  rw [zero_add] at e1 e1'
  have hlaw : μ.map (info E.observed (ℓ₁ + ℓ₂)) = ν₁₂ := by
    rw [e2, e1]
  have hlaw' : μ.map (info E'.observed (ℓ₁ + ℓ₂)) = ν₂₁ := by
    rw [add_comm ℓ₁ ℓ₂, e2', e1', hμ₀]
    rfl
  -- the subsequent delay and probe
  have hwd : afterRespond (n := n) (V := V) (Λ := Λ) u' (ℓ₁ + ℓ₂) =
      afterRespond (n := n) (V := V) (Λ := Λ) u (ℓ₁ + ℓ₂) := by
    funext t z ξ h
    exact hafter _ le_self_add
  have hwp : afterRespond (n := n) (V := V) (Λ := Λ) u' (ℓ₁ + ℓ₂ + d) =
      afterRespond (n := n) (V := V) (Λ := Λ) u (ℓ₁ + ℓ₂ + d) := by
    funext t z ξ h
    exact hafter _ (le_self_add.trans le_self_add)
  have hF (X : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
      (fX : A674GeneralNoise.FloorOnly X) {w : Program A N} (hw : Exogenous X w)
      (Pd' : WellPosed hB X.observed.member (afterRespond (n := n) (V := V) (Λ := Λ) w (ℓ₁ + ℓ₂))
        (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) d))
      (Pp' : WellPosed hB X.observed.member
        (afterRespond (n := n) (V := V) (Λ := Λ) w (ℓ₁ + ℓ₂ + d))
        (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓ))
      (hd : Pd'.response = Pd.response) (hp : Pp'.response = Pp.response) :
      μ.real (probeHit X a i (ℓ₁ + ℓ₂ + d) ℓ α) =
        ∫ z, H z ∂(μ.map (info X.observed (ℓ₁ + ℓ₂))) := by
    rw [recall_at_onset fX hw Pp' a i α, segment_step fX hw (ℓ₁ + ℓ₂) d Pd',
      success_congr Pp Pp' hp, segment_congr Pd Pd' hd]
    exact integral_comp_eq (success_bounded Pp a i α)
  have hFE := hF E floor hu Pd Pp rfl rfl
  have hFE' := hF E' floor' hu' (retarget Pd hm hwd) (retarget Pp hm hwp) rfl rfl
  rw [hlaw] at hFE
  rw [hlaw'] at hFE'
  have hid : μ.real (probeHit E a i (ℓ₁ + ℓ₂ + d) ℓ α) -
      μ.real (probeHit E' a i (ℓ₁ + ℓ₂ + d) ℓ α) = ∫ z, H z ∂ν₁₂ - ∫ z, H z ∂ν₂₁ := by
    rw [hFE, hFE']
  have hZ (Z : Info A N n V Λ → ℝ) (hZ : Measurable Z)
      (X : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) :
      ∫ ω, Z (info X.observed (ℓ₁ + ℓ₂) ω) ∂μ = ∫ z, Z z ∂(μ.map (info X.observed (ℓ₁ + ℓ₂))) :=
    (integral_map (info_measurable _ _).aemeasurable hZ.aestronglyMeasurable).symm
  refine ⟨⟨hlaw, hlaw'⟩, fun Z hZm ↦ ?_, hid, by rw [hid], by rw [hid], by rw [hid],
    fun 𝒯 h𝒯 ↦ ?_, fun hc ν ↦ ?_, fun hα ↦ ?_⟩
  · rw [hZ Z hZm E, hZ Z hZm E', hlaw, hlaw']
  · constructor
    · intro h f hf
      rw [← hlaw, ← hlaw', ← hZ f (h𝒯 f hf) E, ← hZ f (h𝒯 f hf) E']
      exact h f hf
    · intro h f hf
      rw [hZ f (h𝒯 f hf) E, hZ f (h𝒯 f hf) E', hlaw, hlaw']
      exact h f hf
  · rw [Measure.comp_assoc, Measure.comp_assoc, hc]
  · have h1 := probeHit_certain E a i (ℓ₁ + ℓ₂ + d) ℓ hα
    have h2 := probeHit_certain E' a i (ℓ₁ + ℓ₂ + d) ℓ hα
    refine ⟨h1, h2, ?_⟩
    rw [← hid, h1, h2, sub_self]

end
end MindFormal.A784CutWellPosed
