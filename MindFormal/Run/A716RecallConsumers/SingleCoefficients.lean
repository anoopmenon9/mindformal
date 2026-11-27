/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Run.A716RecallConsumers.ProbeEnclosure

/-! The multi-rate writer and input bounds reduce to RC7's one trace. -/
namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

namespace RecallCoefficients
variable {C V Λ : Type*} {n : ℕ} [Fintype Λ]
  {d : MindDriftData C n V Λ} (P : RecallCoefficients d)

theorem single_weights {M γ : ℝ} (l₀ : Λ)
    (hM : ∀ z, d.gain z = M) (hc : ∀ r, d.presence r = r l₀)
    (hr : ∀ r, d.residue r = γ * r l₀) :
    P.M = M ∧ (∀ l, P.presenceWeight l = if l = l₀ then 1 else 0) ∧
      P.residueConstant = 0 ∧ ∀ l, P.residueWeight l = if l = l₀ then γ else 0 := by
  classical
  have h0 : P.residueConstant = 0 := by
    have he := P.residue 0
    rw [hr] at he
    simpa using he.symm
  refine ⟨(P.gain 0).symm.trans (hM 0), ?_, h0, ?_⟩
  · intro l
    have he := P.presence (Pi.single l 1)
    rw [hc] at he
    simpa [Pi.single_apply, eq_comm] using he.symm
  · intro l
    have he := P.residue (Pi.single l 1)
    rw [hr, h0, zero_add] at he
    simpa [Pi.single_apply, eq_comm] using he.symm
end RecallCoefficients

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

theorem ProbeData.single_formulas (C : ProbeData E a H) {M γ : ℝ} (l₀ : Λ a)
    (hM : ∀ z, (E.observed.member a).gain z = M)
    (hc : ∀ r, (E.observed.member a).presence r = r l₀)
    (hr : ∀ r, (E.observed.member a).residue r = γ * r l₀) (hγ : 0 ≤ γ) :
    C.KW = M * ((1 - (E.observed.member a).β) * C.R l₀ *
      (‖C.drive‖ + N a * C.Wmax * C.X) +
      (E.observed.member a).β * C.X * (C.R l₀ + C.Wmax)) ∧
    ∀ i, C.δI i = γ * C.δr l₀ + (∑ j, |C.Wstar i j| * C.δx j) +
      C.δW * ∑ j, (C.xstar j + C.δx j) := by
  classical
  obtain ⟨hm, hp, _, hr⟩ := C.coefficients.single_weights l₀ hM hc hr
  constructor
  · simp only [ProbeData.KW, ProbeData.presenceCap, hm, hp, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  · intro i
    simp only [ProbeData.δI, hr, apply_ite abs, abs_zero, abs_of_nonneg hγ,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end
end MindFormal.A716RecallConsumers
