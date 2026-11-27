import MindFormal.Run.A640Standards.NativeRows
import MindFormal.Tools.A640Standards.QuotientMatrix
import Mathlib.Probability.ProbabilityMassFunction.Integrals

set_option linter.style.header false

namespace MindFormal.A640Standards.NativeRows
noncomputable section
open Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators
attribute [local instance] Classical.decEq

variable {X Y I R : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [Fintype I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]

/-- The equality is the printed sufficient-quotient hold on the joint next
cell and every retained encounter mark. It is stronger than matching a
transition marginal or binning an unresolved first-passage problem. -/
structure SolvedQuotient (κ : Kernel X Y) where
  cell : X → I
  cell_measurable : Measurable cell
  cell_surjective : Function.Surjective cell
  next : Y → X
  next_measurable : Measurable next
  read : Y → R
  read_measurable : Measurable read
  solved : Kernel I (I × R)
  solved_markov : IsMarkovKernel solved
  joint : ∀ x, (κ x).map (fun y ↦ (cell (next y), read y)) = solved (cell x)

namespace SolvedQuotient
variable {κ : Kernel X Y} [IsMarkovKernel κ] (q : SolvedQuotient (I := I) (R := R) κ)

instance : IsMarkovKernel q.solved := q.solved_markov

def matrix : Matrix I I ℝ := Matrix.of (fun i j ↦
  (MarkedMass.ofLaw (q.solved i) Prod.fst measurable_fst).mass j)

omit [Nonempty I] [Fintype R] [MeasurableSingletonClass R] [IsMarkovKernel κ] in
theorem matrix_stochastic : q.matrix ∈ rowStochastic ℝ I := by
  rw [mem_rowStochastic_iff_sum]
  exact ⟨fun i j ↦ (MarkedMass.ofLaw (q.solved i) Prod.fst measurable_fst).nonnegative j,
    fun i ↦ (MarkedMass.ofLaw (q.solved i) Prod.fst measurable_fst).total⟩

def representative (i : I) : X := Classical.choose (q.cell_surjective i)

omit [Fintype I] [Nonempty I] [MeasurableSingletonClass I] [Fintype R]
  [MeasurableSingletonClass R] [IsMarkovKernel κ] in
theorem cell_representative (i : I) : q.cell (q.representative i) = i :=
  Classical.choose_spec (q.cell_surjective i)

def row (ok : R → Bool) (i : I) : ℝ :=
  NativeRows.row q.solved Prod.snd ok i

omit [Fintype I] [Nonempty I] [MeasurableSingletonClass I] [Fintype R] [IsMarkovKernel κ] in
theorem row_cell [Finite R] (ok : R → Bool) (x : X) :
    NativeRows.row κ q.read ok x = q.row ok (q.cell x) := by
  let : Fintype R := Fintype.ofFinite R
  have hm : Measurable (fun y ↦ (q.cell (q.next y),q.read y)) :=
    (q.cell_measurable.comp q.next_measurable).prodMk q.read_measurable
  have hf : Measurable (fun z : I × R ↦ if ok z.2 then (1 : ℝ) else 0) :=
    (measurable_of_countable (fun r ↦ if ok r then (1 : ℝ) else 0)).comp measurable_snd
  have he := integral_map hm.aemeasurable hf.aestronglyMeasurable (μ := κ x)
  rw [q.joint] at he
  exact he.symm

omit [Fintype I] [Nonempty I] [MeasurableSingletonClass I] [Fintype R] [IsMarkovKernel κ] in
theorem row_representative [Finite R] (ok : R → Bool) (i : I) :
    NativeRows.row κ q.read ok (q.representative i) = q.row ok i := by
  let : Fintype R := Fintype.ofFinite R
  have hm : Measurable (fun y ↦ (q.cell (q.next y),q.read y)) :=
    (q.cell_measurable.comp q.next_measurable).prodMk q.read_measurable
  have hf : Measurable (fun z : I × R ↦ if ok z.2 then (1 : ℝ) else 0) :=
    (measurable_of_countable (fun r ↦ if ok r then (1 : ℝ) else 0)).comp measurable_snd
  have he := integral_map hm.aemeasurable hf.aestronglyMeasurable
    (μ := κ (q.representative i))
  rw [q.joint,q.cell_representative] at he
  exact he.symm

variable (v : I → ℝ) (hv : ∑ i, v i = 1)
  (simple : ∀ z, q.matrix *ᵥ z = z → ∃ c, z = fun _ ↦ c)

def invariant : PMF I := PMF.ofFintype
  (fun i ↦ ENNReal.ofReal (QuotientMatrix.stationary q.matrix v i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · rw [(QuotientMatrix.stationary_formula q.matrix v q.matrix_stochastic hv simple).2.1]
      norm_num
    · intro i _
      exact (QuotientMatrix.stationary_formula q.matrix v q.matrix_stochastic hv simple).1 i)

omit [Fintype R] [MeasurableSingletonClass R] [IsMarkovKernel κ] in
theorem invariant_real (i : I) : (q.invariant v hv simple i).toReal =
    QuotientMatrix.stationary q.matrix v i :=
  ENNReal.toReal_ofReal (by
    exact (QuotientMatrix.stationary_formula q.matrix v q.matrix_stochastic hv simple).1 i)

/-- A representative lift is constructed internally. Its cell law is the
unique stationary finite row, so the sufficient joint kernel gives exactly
the same next-cell and queried-mark law for every representative choice. -/
def entering : Measure X := (q.invariant v hv simple).toMeasure.map q.representative

instance entering_probability : IsProbabilityMeasure (q.entering v hv simple) := by
  unfold entering
  infer_instance

omit [Fintype R] in
theorem integral_row [Finite R] (ok : R → Bool) :
    (∫ x, NativeRows.row κ q.read ok x ∂q.entering v hv simple) =
      ∑ i, QuotientMatrix.stationary q.matrix v i*q.row ok i := by
  let : Fintype R := Fintype.ofFinite R
  rw [entering,integral_map (measurable_of_countable q.representative).aemeasurable
    (NativeRows.row_measurable κ q.read q.read_measurable ok).aestronglyMeasurable,
    PMF.integral_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [q.invariant_real,q.row_representative,smul_eq_mul]

omit [Fintype R] [IsMarkovKernel κ] in
/-- Sufficiency applies to every actual entering law with this cell
distribution. A representative lift does not claim stationarity on X. -/
theorem integral_row_of_cell_law [Finite R] (π : Measure X)
    (cellLaw : HasLaw q.cell (q.invariant v hv simple).toMeasure π) (ok : R → Bool) :
    (∫ x, NativeRows.row κ q.read ok x ∂π) =
      ∑ i, QuotientMatrix.stationary q.matrix v i*q.row ok i := by
  let : Fintype R := Fintype.ofFinite R
  simp_rw [q.row_cell]
  have he := cellLaw.integral_comp (measurable_of_countable (q.row ok)).aestronglyMeasurable
  change (∫ x, q.row ok (q.cell x) ∂π) = _ at he
  rw [he,PMF.integral_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [q.invariant_real,smul_eq_mul]

theorem price (ok : R → Bool) {C : Type*} [DecidableEq C]
    (act : R → C) (c : C) :
    (NativeRows.law κ (q.entering v hv simple) q.read q.read_measurable).price ok act c =
      (∑ i, QuotientMatrix.stationary q.matrix v i *
        q.row (fun r ↦ ok r && decide (act r=c)) i) /
      (∑ i, QuotientMatrix.stationary q.matrix v i*q.row ok i) := by
  rw [NativeRows.price_ratio]
  unfold KernelPoisson.freeRatio
  rw [q.integral_row,q.integral_row]

end SolvedQuotient
end
end MindFormal.A640Standards.NativeRows
