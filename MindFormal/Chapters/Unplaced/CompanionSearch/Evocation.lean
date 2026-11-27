/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.CompanionSearch.Evocation
import MindTag

/-! Whole causal evocation clauses at their separately stated native scopes. -/
namespace MindFormal.CompanionSearch
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open A699Shared A709HeldConcepts
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

variable {Z : Type*} (P : CausalEvocation (A := A) (N := N) (n := n)
  (V := V) (Λ := Λ) (hB := hB) Z)

omit [Fintype J] in
/-- Every term is an actual by-deadline arrival in the matched causal presentation family. Four
complete-learning native target envelopes pay their own original-innovation failure allowances.
Each comparison starts at the actual random entering activity. Their separated increment
intervals certify the forward or reverse direction, without held-target or matched-baseline
assumptions. -/
@[clause "10.13" 4]
theorem result_10_13_4
    (Qfi : ArrivalEnvelope (P.experiment 1) P.member P.i P.deadline P.bar)
    (Qfb : ArrivalEnvelope (P.experiment 0) P.member P.i P.deadline P.bar)
    (Qri : ArrivalEnvelope (P.experiment 2) P.member P.j P.deadline P.bar)
    (Qrb : ArrivalEnvelope (P.experiment 0) P.member P.j P.deadline P.bar) :
    let lower := Qfi.lowerChance - Qfb.upperChance - Qri.upperChance + Qrb.lowerChance
    let upper := Qfi.upperChance - Qfb.lowerChance - Qri.lowerChance + Qrb.upperChance
    lower ≤ P.forward - P.reverse ∧ P.forward - P.reverse ≤ upper ∧
      (0 < lower → P.reverse < P.forward) ∧
      (upper < 0 → P.forward < P.reverse) := by
  exact P.interval_bounds Qfi Qfb Qri Qrb

/-- Matched actual background chances and held scalar start, rate, norm and deadline give precisely
the clipped-target ordering. Each positive branch uses its own complete prepared pool and
yields CC4.2; zero targets remain tied. The physical preparation is action independent and both
native writers and clocks continue. -/
@[clause "10.13" 2]
theorem result_10_13_2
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
  exact P.held_comparison Ri Rj hrate hχ hH hni hnj hloi hloj hupi hupj hs ha hsi hsj hbase

/-- CC4.3 is the exact difference of the two constructed reflected scalar passage functions after
the matched actual baselines cancel. The same native preparation, original finite-aperture
norms, complete held targets and clipping are retained; no desired probability or event is
assumed. -/
@[clause "10.13" 3]
theorem result_10_13_3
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
  exact P.held_comparison Ri Rj hrate hχ hH hni hnj hloi hloj hupi hupj hs ha hsi hsj hbase

end
end MindFormal.CompanionSearch
