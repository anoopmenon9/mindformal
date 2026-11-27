/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Chapters.Ch07.BlockRows
import MindFormal.Run.A716RecallConsumers.Coefficients
import MindFormal.Tools.A699Shared.CalibratedCurves
import MindFormal.Tools.A699Shared.CalibratedRegularity

/-! Evaluated carried traces and complete rows for a finite ordered history. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
open A699Shared

variable {N n : ℕ} {V Λ J : Type*} [Fintype Λ]
  {I : EquationInstance N n V Λ J}

structure OrderedHistoryData (C : HeldComparison I) where
  count : ℕ
  length : ℕ → ℝ
  length_nonneg : ∀ k, 0 ≤ length k
  x0 : ℕ → Fin N → ℝ
  xinf : ℕ → Fin N → ℝ
  x0_nonneg : ∀ k j, 0 ≤ x0 k j
  xinf_nonneg : ∀ k j, 0 ≤ xinf k j
  drive : ℕ → Fin N → ℝ
  drive_nonneg : ∀ k j, 0 ≤ drive k j
  profile : ∀ k < count, ∀ w ∈ Ico (∑ h ∈ Finset.range k, length h)
      ((∑ h ∈ Finset.range k, length h) + length k), ∀ j,
    C.activity w j = xinf k j + (x0 k j - xinf k j) *
      Real.exp (-I.activity.ν * (w - ∑ h ∈ Finset.range k, length h))
  input : ∀ k < count, ∀ w ∈ Ico (∑ h ∈ Finset.range k, length h)
      ((∑ h ∈ Finset.range k, length h) + length k), ∀ j, C.input w j = drive k j

namespace OrderedHistoryData
variable {C : HeldComparison I} (D : OrderedHistoryData C)

def start (k : ℕ) : ℝ := ∑ h ∈ Finset.range k, D.length h

def traces : ℕ → Fin N → Λ → ℝ
  | 0 => mindTrace (C.path 0)
  | k + 1 => fun j l ↦ D.xinf k j + (traces k j l - D.xinf k j) *
      Real.exp (-I.rate l * D.length k) + I.rate l * (D.x0 k j - D.xinf k j) *
        relaxE (I.rate l) I.activity.ν (D.length k)

theorem traces_eq (k : ℕ) (hk : k ≤ D.count) :
    mindTrace (C.path (D.start k)) = D.traces k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k < D.count := by omega
    have hs : D.start (k + 1) = D.start k + D.length k := by
      simp only [start, Finset.sum_range_succ]
    funext j l
    rw [hs]
    have ht := C.block_trace (a := D.start k) (L := D.length k)
      (x0 := D.x0 k j) (xinf := D.xinf k j)
      (Finset.sum_nonneg fun h _ ↦ D.length_nonneg h) j l
      (fun w hw ↦ D.profile k hk' w hw j) ⟨D.length_nonneg k, le_rfl⟩
    rw [ih (by omega)] at ht
    exact ht

def block (P : RecallCoefficients I.drift) (i : Fin N) (k : ℕ) : RowBlock N Λ :=
  ⟨P.M, I.β, I.activity.ν, D.drive k i, P.presenceWeight, I.rate,
    D.x0 k, D.xinf k, fun j l ↦ mindTrace (C.path (D.start k)) j l⟩

def row (P : RecallCoefficients I.drift) (i : Fin N) : AugRow N :=
  orderedProduct (fun k ↦ powerSeriesFun (propCoeff ((D.block P i k).gen i))
    (D.length k)) D.count (fun j ↦ mindRelation (C.path 0) i j, 1)

theorem rows_eq (P : RecallCoefficients I.drift) (i : Fin N) :
    ((mindRelation (C.path (D.start D.count)) i, 1) : AugRow N) = D.row P i := by
  have hh := C.history_rows P.gain P.drive P.presence (a0 := 0) le_rfl D.count
    D.length D.length_nonneg D.x0 D.xinf (fun k ↦ D.drive k i) i
    (by simpa only [zero_add] using D.profile)
    (by simpa only [zero_add] using fun k hk w hw ↦ D.input k hk w hw i)
  simpa only [zero_add, start, row, block] using hh D.count le_rfl

/-- The entering trace of every evaluated block is the recursively
computed trace, including coincident decay and activity rates. -/
theorem block_traces (P : RecallCoefficients I.drift) (i : Fin N) (k : ℕ)
    (hk : k ≤ D.count) : (D.block P i k).r0 = D.traces k := D.traces_eq k hk

/-- Only activity is replaced at declared probe entry. Every signed link,
trace and value coordinate is the endpoint of the same full history. -/
def star (x : Fin N → ℝ) : MindState (Fin N) n V Λ :=
  Sum.elim (fun ij ↦ mindRelation (C.path (D.start D.count)) ij.1 ij.2)
    (Sum.elim x (fun c ↦ C.path (D.start D.count) (.inr (.inr c))))

def raw (P : RecallCoefficients I.drift) (x e : Fin N → ℝ) (i : Fin N) : ℝ :=
  e i + P.residueConstant + (∑ l, P.residueWeight l * D.traces D.count i l) +
    ∑ j, (D.row P i).1 j * x j

def target (P : RecallCoefficients I.drift) (x e : Fin N → ℝ) (i : Fin N) : ℝ :=
  normalizedTarget I.activity.σ I.activity.g (fun j ↦ max (D.raw P x e j) 0) i

theorem raw_eq (P : RecallCoefficients I.drift) (x e : Fin N → ℝ) (i : Fin N) :
    rawInput (fun j ↦ I.drive (e j) 0 (mindValue (D.star x) j))
      (fun j ↦ I.residue (mindTrace (D.star x) j))
      (mindRelation (D.star x)) (mindActivity (D.star x)) i = D.raw P x e i := by
  have ht := D.traces_eq D.count le_rfl
  have hw := D.rows_eq P i
  have hwi := congrArg (fun r : AugRow N ↦ r.1) hw
  change mindRelation (C.path (D.start D.count)) i = (D.row P i).1 at hwi
  change I.drift.drive (e i) 0 (mindValue (D.star x) i) +
    I.drift.residue (mindTrace (D.star x) i) +
      (∑ j, mindRelation (D.star x) i j * mindActivity (D.star x) j) = _
  simp only [P.drive, P.residue, add_zero]
  change e i + (P.residueConstant + ∑ l, P.residueWeight l *
    mindTrace (C.path (D.start D.count)) i l) +
    ∑ j, mindRelation (C.path (D.start D.count)) i j * x j = _
  rw [ht, hwi]
  unfold raw
  ring

theorem target_eq (P : RecallCoefficients I.drift) (x e : Fin N → ℝ)
    (rectify : ∀ z, I.transform.ψ z = max z 0) (i : Fin N) :
    normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift e 0 (D.star x)) i =
      D.target P x e i := by
  congr 1
  funext j
  change I.transform.ψ (rawInput (fun k ↦ I.drive (e k) 0 (mindValue (D.star x) k))
    (fun k ↦ I.residue (mindTrace (D.star x) k))
    (mindRelation (D.star x)) (mindActivity (D.star x)) j) = _
  rw [rectify, D.raw_eq]

theorem target_nonneg (P : RecallCoefficients I.drift) (x e : Fin N → ℝ) (i : Fin N) :
    0 ≤ D.target P x e i := le_max_right _ _

end OrderedHistoryData
end
end MindFormal.A716RecallConsumers
