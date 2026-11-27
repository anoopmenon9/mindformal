/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A709HeldConcepts.ViewPreparation
import MindFormal.Run.CompanionSearch.ArrivalEnvelope

/-! Causal by-deadline evocation on actual prepared native experiments. -/
namespace MindFormal.CompanionSearch
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open A699Shared A709HeldConcepts
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- Three actual continuations: background, cue for `j`, and cue for `i`.
The supplied preparation is a common training past followed by an executable
action-independent physical presentation, with its actual entering state.
The two target coordinates are read in all three complete native runs;
no arrival, acquired bank, successful cue, or probability is a field. -/
structure CausalEvocation (Z : Type*) where
  experiment : Fin 3 → CompleteExperiment (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) hB
  view : Fin 3 → Z
  preparation : ViewPreparation experiment view
  member : A
  i : Fin (N member)
  j : Fin (N member)
  deadline : ℝ≥0
  bar : ℝ

/-- Only the two complete input aggregates are held in CC4's scalar
comparison. The entering bank, values and traces may be random and continue
to learn; no deterministic full entering state is required. -/
structure HeldSupport
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (i : Fin (N a)) (H : ℝ≥0) where
  useful : ℝ
  remaining : ℝ
  inputs : ∀ᵐ ω ∂μ, ∀ s ≤ H,
    support E.observed a s ω i = useful ∧
    pool (E.observed.member a).activity.σ (support E.observed a s ω) = useful + remaining

namespace HeldSupport
variable {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {i : Fin (N a)} {H : ℝ≥0} (R : HeldSupport E a i H)

def clippedTarget : ℝ :=
  max (R.useful / (R.useful + R.remaining) - (E.observed.member a).activity.g) 0

omit [Fintype J] in
theorem completePool_pos : 0 < R.useful + R.remaining := by
  obtain ⟨ω, hω⟩ := R.inputs.exists
  have hp := pool_pos (E.observed.member a).activity.σ
    (support E.observed a 0 ω) (E.observed.member a).activity.σ_pos
    (fun _ ↦ (E.observed.member a).transform.nonneg _)
  rwa [(hω 0 (bot_le)).2] at hp

omit [Fintype J] in
theorem target_hold : ∀ᵐ ω ∂μ, ∀ s ≤ H,
    target E.observed a s ω i = R.clippedTarget := by
  filter_upwards [R.inputs] with ω h s hs
  unfold target normalizedTarget clippedTarget
  rw [(h s hs).1, (h s hs).2]

end HeldSupport

namespace CausalEvocation
variable {Z : Type*} (P : CausalEvocation (A := A) (N := N) (n := n)
  (V := V) (Λ := Λ) (hB := hB) Z)

def forward : ℝ :=
  nativePassage (P.experiment 1) P.member P.i P.deadline P.bar -
    nativePassage (P.experiment 0) P.member P.i P.deadline P.bar

def reverse : ℝ :=
  nativePassage (P.experiment 2) P.member P.j P.deadline P.bar -
    nativePassage (P.experiment 0) P.member P.j P.deadline P.bar

omit [Fintype J] in
/-- CC4.1's four full-learning terms are bounded by their own native
pre-arrival target envelopes and original-innovation passage comparisons.
All four failure bills remain in the envelope endpoints. The strict
endpoint separations certify either direction; no trial event is supplied. -/
theorem interval_bounds
    (Qfi : ArrivalEnvelope (P.experiment 1) P.member P.i P.deadline P.bar)
    (Qfb : ArrivalEnvelope (P.experiment 0) P.member P.i P.deadline P.bar)
    (Qri : ArrivalEnvelope (P.experiment 2) P.member P.j P.deadline P.bar)
    (Qrb : ArrivalEnvelope (P.experiment 0) P.member P.j P.deadline P.bar) :
    let lower := Qfi.lowerChance - Qfb.upperChance - Qri.upperChance + Qrb.lowerChance
    let upper := Qfi.upperChance - Qfb.lowerChance - Qri.lowerChance + Qrb.upperChance
    lower ≤ P.forward - P.reverse ∧ P.forward - P.reverse ≤ upper ∧
      (0 < lower → P.reverse < P.forward) ∧
      (upper < 0 → P.forward < P.reverse) := by
  dsimp only [forward, reverse]
  have hfi := Qfi.bounds
  have hfb := Qfb.bounds
  have hri := Qri.bounds
  have hrb := Qrb.bounds
  exact ⟨by linarith, by linarith, by intro h; linarith, by intro h; linarith⟩

/-- The matched held scalar corner of CC4.2--CC4.3. Each cue pays its own
complete prepared pool. Positive constant loading norms are required only
through the aperture, and their normalized original innovations are
constructed internally. Full II/III/D4, native IV/V and the causal world
continue; the complete target hold is the printed comparison premise.
Matched actual background arrival chances cancel. Clipping is retained,
and the cross-product formula is asserted only on both positive branches. -/
theorem held_comparison
    (Ri : HeldSupport (P.experiment 1) P.member P.i P.deadline)
    (Rj : HeldSupport (P.experiment 2) P.member P.j P.deadline)
    (hrate : nativeRate (P.experiment 2) P.member = nativeRate (P.experiment 1) P.member)
    {χ : ℝ} (hχ : 0 < χ) (hH : 0 < P.deadline)
    (hni : ActivityNormHold (P.experiment 1) P.member P.i χ P.deadline)
    (hnj : ActivityNormHold (P.experiment 2) P.member P.j χ P.deadline)
    (hloi : ((P.experiment 1).normal.range P.member).lower (.inr (.inl P.i)) = some 0)
    (hloj : ((P.experiment 2).normal.range P.member).lower (.inr (.inl P.j)) = some 0)
    (hupi : ((P.experiment 1).normal.range P.member).upper (.inr (.inl P.i)) = none)
    (hupj : ((P.experiment 2).normal.range P.member).upper (.inr (.inl P.j)) = none)
    {start : ℝ} (hs : 0 ≤ start) (ha : start < P.bar)
    (hsi : ∀ᵐ ω ∂μ, activity (P.experiment 1).observed P.member 0 ω P.i = start)
    (hsj : ∀ᵐ ω ∂μ, activity (P.experiment 2).observed P.member 0 ω P.j = start)
    (hbase : nativePassage (P.experiment 0) P.member P.i P.deadline P.bar =
      nativePassage (P.experiment 0) P.member P.j P.deadline P.bar) :
    let Ti := Ri.clippedTarget
    let Tj := Rj.clippedTarget
    let F := heldPassage (apertureScalarGround (P.experiment 1) P.member P.i hχ
      P.deadline hni) (nativeRate (P.experiment 1) P.member) χ P.deadline start P.bar
    P.forward - P.reverse = F Ti - F Tj ∧
      (P.reverse < P.forward ↔ Tj < Ti) ∧
      (P.forward = P.reverse ↔ Ti = Tj) ∧
      ((((P.experiment 1).observed.member P.member).activity.g =
        ((P.experiment 2).observed.member P.member).activity.g) →
        0 < Ti → 0 < Tj →
        (P.reverse < P.forward ↔
          Rj.useful * Ri.remaining < Ri.useful * Rj.remaining)) := by
  intro Ti Tj F
  have hei : nativePassage (P.experiment 1) P.member P.i P.deadline P.bar = F Ti :=
    native_held_norm_passage _ _ _ hχ _ hni hloi hupi hs hsi Ti Ri.target_hold _
  have hej : nativePassage (P.experiment 2) P.member P.j P.deadline P.bar = F Tj := by
    rw [native_held_norm_passage _ _ _ hχ _ hnj hloj hupj hs hsj Tj Rj.target_hold _]
    rw [heldPassage_same_law _ (apertureScalarGround (P.experiment 1) P.member P.i hχ
      P.deadline hni), hrate]
  have hF : StrictMono F := heldPassage_strictMono _
    ((P.experiment 1).observed.member P.member).activity.ν_pos hχ hH hs ha
  have he : P.forward - P.reverse = F Ti - F Tj := by
    dsimp only [forward, reverse]
    rw [hei, hej, hbase]
    ring
  have hlt : P.reverse < P.forward ↔ Tj < Ti := by
    rw [← sub_pos, he, sub_pos, hF.lt_iff_lt]
  refine ⟨he, hlt, ?_, ?_⟩
  · rw [← sub_eq_zero, he, sub_eq_zero, hF.injective.eq_iff]
  · intro hg htip htjp
    rw [hlt]
    have hip : Ri.clippedTarget = max (Ri.useful / (Ri.useful + Ri.remaining) -
        ((P.experiment 1).observed.member P.member).activity.g) 0 := rfl
    have hjp : Rj.clippedTarget = max (Rj.useful / (Rj.useful + Rj.remaining) -
        ((P.experiment 2).observed.member P.member).activity.g) 0 := rfl
    rw [hg] at hip
    have hiPool : 0 < Ri.useful + Ri.remaining := Ri.completePool_pos
    have hjPool : 0 < Rj.useful + Rj.remaining := Rj.completePool_pos
    dsimp only [Ti, Tj] at *
    rw [hip] at htip
    rw [hjp] at htjp
    rw [hip, hjp]
    exact positive_clip_cross_product hiPool hjPool htip htjp

end CausalEvocation
end
end MindFormal.CompanionSearch
