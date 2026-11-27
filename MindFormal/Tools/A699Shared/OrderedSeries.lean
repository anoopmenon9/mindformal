import MindFormal.Tools.A699Shared.OrderedIntegrals
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Basic
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology Nat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def orderedTermPath (L : C(ℝ, E →L[ℝ] E)) (H : ℝ≥0) (j : ℕ) :
    C(HorizonTime H, E →L[ℝ] E) :=
  ⟨fun t ↦ orderedTerm L j t, (orderedTerm L j).continuous.comp continuous_subtype_val⟩

omit [CompleteSpace E] in
theorem orderedTermPath_bound (L : C(ℝ, E →L[ℝ] E)) (H : ℝ≥0) (j : ℕ) :
    ‖orderedTermPath L H j‖ ≤ coefficientMass L H ^ j / j ! := by
  have hA := coefficientMass_nonneg L H.coe_nonneg
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  apply (orderedTerm_bound L j t.property.1).trans
  have ht := coefficientMass_nonneg L t.property.1
  gcongr
  exact coefficientMass_mono L t.property.1 t.property.2

theorem orderedTermPath_summable (L : C(ℝ, E →L[ℝ] E)) (H : ℝ≥0) :
    Summable (orderedTermPath L H) :=
  (Real.summable_pow_div_factorial (coefficientMass L H)).of_norm_bounded
    (orderedTermPath_bound L H)

/-- The uniformly convergent chronological propagator series. The
identity term is included; no scalarization or commutation is used. -/
def orderedSeries (L : C(ℝ, E →L[ℝ] E)) (H : ℝ≥0) :
    C(HorizonTime H, E →L[ℝ] E) := ∑' j, orderedTermPath L H j

theorem orderedSeries_converges (L : C(ℝ, E →L[ℝ] E)) (H : ℝ≥0) :
    Tendsto (fun k ↦ ∑ j ∈ Finset.range k, orderedTermPath L H j)
      atTop (𝓝 (orderedSeries L H)) :=
  (orderedTermPath_summable L H).hasSum.tendsto_sum_nat

theorem factorial_product_bound (j k : ℕ) : (j ! : ℝ) * k ! ≤ (j + k)! := by
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos (j + k))
    (Nat.factorial_mul_factorial_dvd_factorial_add j k)

theorem exponential_term_tail {A : ℝ} (hA : 0 ≤ A) (j k : ℕ) :
    A ^ (j + k) / (j + k)! ≤ (A ^ k / k !) * (A ^ j / j !) := by
  rw [div_mul_div_comm, ← pow_add, Nat.add_comm k j]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  simpa only [mul_comm] using factorial_product_bound j k

/-- H4's certified tail, in uniform operator norm. At degree j use k=j+1.
The coefficient budget is exactly the integral of the generator norm.
The zero-duration and zero-generator cases are included. -/
theorem orderedSeries_tail (L : C(ℝ, E →L[ℝ] E)) (H : ℝ≥0) (k : ℕ) :
    ‖orderedSeries L H - ∑ j ∈ Finset.range k, orderedTermPath L H j‖ ≤
      Real.exp (coefficientMass L H) * coefficientMass L H ^ k / k ! := by
  have hA := coefficientMass_nonneg L H.coe_nonneg
  have he := (orderedTermPath_summable L H).sum_add_tsum_nat_add k
  have hr : orderedSeries L H - ∑ j ∈ Finset.range k, orderedTermPath L H j =
      ∑' j, orderedTermPath L H (j + k) := by
    change (∑' j, orderedTermPath L H j) - _ = _
    rw [← he]
    abel
  rw [hr]
  have hs : HasSum (fun j : ℕ ↦ coefficientMass L H ^ j / j !)
      (Real.exp (coefficientMass L H)) := by
    simpa only [Real.exp_eq_exp_ℝ] using
      NormedSpace.expSeries_div_hasSum_exp (coefficientMass L H)
  have hb := tsum_of_norm_bounded (hs.mul_left (coefficientMass L H ^ k / k !))
    (fun j ↦ (orderedTermPath_bound L H (j + k)).trans
      (exponential_term_tail hA j k))
  convert hb using 1
  ring

end
end MindFormal.A699Shared
