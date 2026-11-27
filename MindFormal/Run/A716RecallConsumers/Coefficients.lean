/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Run.A716RecallConsumers.Quiet
import MindFormal.Run.A699Shared.CalibratedInputTransfer
import MindFormal.Tools.A716RecallConsumers.PoolEnclosure

/-! Source coefficient identities retain III while closing the W/x/r subsystem. -/
namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators

variable {C V Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]

structure RecallCoefficients (d : MindDriftData C n V Λ) where
  M : ℝ
  M_pos : 0 < M
  beta_nonneg : 0 ≤ d.β
  beta_le_one : d.β ≤ 1
  gain : ∀ y, d.gain y = M
  drive : ∀ u q v, d.drive u q v = u + q
  presenceWeight : Λ → ℝ
  presence_nonneg : ∀ l, 0 ≤ presenceWeight l
  presence : ∀ r, d.presence r = ∑ l, presenceWeight l * r l
  residueConstant : ℝ
  residueWeight : Λ → ℝ
  residue : ∀ r, d.residue r = residueConstant + ∑ l, residueWeight l * r l

theorem RecallCoefficients.writer_bound {d : MindDriftData C n V Λ}
    (P : RecallCoefficients d) (s : MindState C n V Λ) (u : C → ℝ)
    {X W emax : ℝ} (hX : 0 ≤ X) (hW : 0 ≤ W) (R : Λ → ℝ)
    (hR : ∀ l, 0 ≤ R l) (hx : ∀ j, |mindActivity s j| ≤ X)
    (hw : ∀ i j, |mindRelation s i j| ≤ W)
    (hr : ∀ j l, 0 ≤ mindTrace s j l ∧ mindTrace s j l ≤ R l)
    (hu : ∀ i, |u i| ≤ emax) (i j : C) :
    |assembledDrift d u 0 s (.inl (i,j))| ≤
      P.M * ((1 - d.β) * (∑ l, P.presenceWeight l * R l) *
        (emax + Fintype.card C * W * X) +
        d.β * X * ((∑ l, P.presenceWeight l * R l) + W)) := by
  have hc := linear_presence_bound P.presenceWeight R (mindTrace s j)
    P.presence_nonneg (hr j)
  rw [← P.presence] at hc
  have hh := mixed_writer_bound P.M_pos.le P.beta_nonneg P.beta_le_one
    (Finset.sum_nonneg fun l _ ↦ mul_nonneg (P.presence_nonneg l) (hR l)) hX hW
    (d.presence (mindTrace s j)) (u i) (mindActivity s i) (mindRelation s i j)
    (mindRelation s i) (mindActivity s) hc (hu i) (hx i) (hw i j) (hw i) hx
  simpa only [assembledDrift, Sum.elim_inl, P.drive, Pi.zero_apply, add_zero,
    P.gain, mixedWriter, mul_comm] using hh

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N nA : A → ℕ} {VA ΛA : A → Type*} [∀ a, Fintype (VA a)] [∀ a, Fintype (ΛA a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := nA) (V := VA) (Λ := ΛA) hB)

theorem zero_read_guards (a : A)
    (hY : ∀ z, (E.observed.member a).reads.attention z = 0)
    (hO : ∀ z, (E.observed.member a).reads.output z = 0)
    (hι : 0 < (E.observed.member a).reads.attentionBar)
    (hθ : 0 < (E.observed.member a).reads.actionBar)
    (c : Bool) (s : PhysicalState (N a) (nA a) (VA a) (ΛA a)) (i : Fin (N a)) :
    (E.observed.member a).reads.guards c s i < 0 := by
  cases c
  · change (if (E.observed.member a).reads.outputs i then _ else -1) < 0
    split_ifs
    · rw [hO]
      linarith
    · norm_num
  · change min _ ((E.observed.member a).reads.attention _ - _) < 0
    exact (min_le_right _ _).trans_lt (by rw [hY]; linarith)

theorem native_zero_mode (a : A)
    (hY : ∀ z, (E.observed.member a).reads.attention z = 0)
    (hO : ∀ z, (E.observed.member a).reads.output z = 0)
    (hι : 0 < (E.observed.member a).reads.attentionBar)
    (hθ : 0 < (E.observed.member a).reads.actionBar)
    (hempty : ∀ ω i, E.observed.pulseRemaining a ω i = 0)
    (t : ℝ≥0) (ω : Ω) : E.observed.rawMode t ω a = 0 :=
  quiet_mode E.observed a (zero_read_guards E a hY hO hι hθ) hempty t ω

theorem native_raw_input (a : A)
    (P : RecallCoefficients (E.observed.member a).drift)
    (t : ℝ≥0) (ω : Ω) (hq : E.observed.rawMode t ω a = 0)
    (i : Fin (N a)) :
    A699Shared.completeRawInput E a t ω i = E.observed.input t ω a i +
      P.residueConstant + (∑ l, P.residueWeight l * mindTrace (E.observed.path a t ω) i l) +
      ∑ j, mindRelation (E.observed.path a t ω) i j * mindActivity (E.observed.path a t ω) j := by
  simp only [A699Shared.completeRawInput, rawInput, hq, P.drive, Pi.zero_apply,
    add_zero, P.residue]
  ring

end
end MindFormal.A716RecallConsumers
