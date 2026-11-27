import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic
set_option linter.style.header false

namespace MindFormal.A595Trade
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal

def empiricalPrice (record : List ℝ) : Measure ℝ :=
  (record.length : ℝ≥0∞)⁻¹ • ∑ i : Fin record.length, Measure.dirac (record[i])

theorem empiricalPrice_replicate {Q : ℕ} (hQ : 0 < Q) (price : ℝ) :
    empiricalPrice (List.replicate Q price) = Measure.dirac price := by
  simp only [empiricalPrice, Fin.getElem_fin, List.getElem_replicate]
  simp only [List.length_replicate, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul,
    ENNReal.inv_mul_cancel (by exact_mod_cast hQ.ne') (ENNReal.natCast_ne_top Q), one_smul]

theorem empiricalPrice_empty (price : ℝ) :
    List.replicate 0 price = [] ∧ empiricalPrice [] = 0 := by
  simp [empiricalPrice]

end
end MindFormal.A595Trade
