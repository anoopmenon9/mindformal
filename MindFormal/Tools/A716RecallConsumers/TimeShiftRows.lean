/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Tools.A716RecallConsumers.TimeShiftIntegral
import MindFormal.Tools.GroupsWorld.RowHorizon
import MindFormal.Tools.GroupsWorld.RowLinearity

/-! Original finite-bank row transport on the same probability space. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open ItoFiltration GroupsWorld

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {B : J → ℝ≥0 → Ω → ℝ} [Finite J]

def shiftRow (s H : ℝ≥0) (f : OriginalRow ℱ μ (s + H) J) :
    OriginalRow (elapsedFiltration ℱ s) μ H J :=
  ⟨fun j ↦ shiftScalar s H (f j), @Memℓp.all J
    (fun _ : J ↦ Lp ℝ 2 (predMeasure (elapsedFiltration ℱ s) μ H)) 2
    (fun _ ↦ inferInstance) _ _⟩

theorem shiftRow_apply (s H : ℝ≥0) (f : OriginalRow ℱ μ (s + H) J) (j : J) :
    shiftRow s H f j = shiftScalar s H (f j) := rfl

theorem rowSlice_shift (hB : BrownianFiltration μ ℱ B) (s H t : ℝ≥0)
    (f : OriginalRow ℱ μ (s + H) J) :
    rowSlice (elapsed_brownian hB s) H t (shiftRow s H f) =
      rowSlice hB (s + H) (s + min t H) f - rowSlice hB (s + H) s f := by
  classical
  let : Fintype J := Fintype.ofFinite J
  rw [rowSlice_finite, rowSlice_finite, rowSlice_finite]
  simp only [min_eq_left (show s + min t H ≤ s + H from add_le_add le_rfl (min_le_right t H)),
    min_eq_left (show s ≤ s + H from le_self_add), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact DFunLike.congr_fun (itoAt_shift hB j s H (min t H)) (f j)

theorem rowCont_shift_at (hB : BrownianFiltration μ ℱ B) (s H t : ℝ≥0)
    (f : OriginalRow ℱ μ (s + H) J) :
    rowCont (elapsed_brownian hB s) H (shiftRow s H f) t =ᵐ[μ]
      fun ω ↦ rowCont hB (s + H) f (s + min t H) ω - rowCont hB (s + H) f s ω := by
  have hv := rowCont_version (elapsed_brownian hB s) H t (shiftRow s H f)
  rw [rowSlice_shift hB] at hv
  filter_upwards [hv,
    Lp.coeFn_sub (rowSlice hB (s + H) (s + min t H) f) (rowSlice hB (s + H) s f),
    rowCont_version hB (s + H) (s + min t H) f,
    rowCont_version hB (s + H) s f] with ω he hd h1 h2
  rw [he, hd]
  exact congrArg₂ (· - ·) h1.symm h2.symm

theorem rowCont_shift (hB : BrownianFiltration μ ℱ B) (s H : ℝ≥0)
    (f : OriginalRow ℱ μ (s + H) J) :
    ∀ᵐ ω ∂μ, ∀ t,
      rowCont (elapsed_brownian hB s) H (shiftRow s H f) t ω =
        rowCont hB (s + H) f (s + min t H) ω - rowCont hB (s + H) f s ω := by
  refine continuous_versions_indistinguishable
    (rowCont_continuous (elapsed_brownian hB s) H (shiftRow s H f)) ?_
    (fun t ↦ rowCont_shift_at hB s H t f)
  filter_upwards [rowCont_continuous hB (s + H) f] with ω hc
  exact (hc.comp (continuous_const.add (continuous_id.min continuous_const))).sub
    continuous_const

end
end MindFormal.A716RecallConsumers
