import MindFormal.Run.A617Transaction.Acceptance
import MindFormal.Run.A617Market.WriterRows
import MindFormal.Tools.A617Transaction.SourceComparison

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A617Transaction
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld A595Trade A617Market Set
open CountableScopeRepair.CompleteProjection
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq

section Writer
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def sourceForcing (a : A) (i j : Fin (N a)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  rowForce E a i j t ω-∑ k ∈ Finset.univ.erase j,
    rowMatrix E a i j k t ω*mindRelation (E.observed.path a t ω) i k

omit [Countable J] in
/-- S1's scalar coefficients contain both complete writers and every
other predictor. Nothing in the pool, gain, focus or forecast is held. -/
theorem source_writer (a : A) (i j : Fin (N a)) (t : ℝ≥0) (ω : Ω) :
    writer E a t ω (.inl (i,j))=sourceForcing E a i j t ω-
      rowMatrix E a i j j t ω*mindRelation (E.observed.path a t ω) i j := by
  rw [full_row_writer]
  have hs := Finset.sum_erase_add (s := Finset.univ)
    (fun k ↦ rowMatrix E a i j k t ω*mindRelation (E.observed.path a t ω) i k)
    (Finset.mem_univ j)
  unfold sourceForcing
  linarith
end Writer

section Native
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}

/-- S4--S7 on an actual first native source report. The initial context
bias has a single fixed atomless law. No independence from the complete
run's good event is used. Qualification, other rivals and earlier acts are
the complete BinaryReleaseCoupling conditions. -/
theorem native_source_bounds
    (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (a : Fin N) (index : ℕ) (seen imagined : Fin (M a))
    (entry deadline Z δ k : ℝ) (hk : 0 < k) (θ : Ω → ℝ)
    (law : Measure ℝ) [IsProbabilityMeasure law] [NullSingletonClass law]
    (hθ : HasLaw θ law μ) (bad : Set Ω) {ε : ℝ} (hb : μ.real bad ≤ ε)
    (hc : ∀ ω, ω ∉ bad → BinaryReleaseCoupling r H a index seen imagined
      entry deadline (k*δ) (fun ω ↦ k*(Z-θ ω)) ω) :
    cdf law (Z-δ)-ε ≤ μ.real {ω | FirstMark (nativeHistories r H ω) a index seen entry deadline} ∧
    μ.real {ω | FirstMark (nativeHistories r H ω) a index seen entry deadline} ≤ cdf law (Z+δ)+ε := by
  have hstrict (y : ℝ) : μ.real {ω | θ ω < y}=cdf law y := by
    have hz : ∀ᵐ ω ∂μ, θ ω≠y := by
      rw [ae_iff]
      have hh : μ {ω | θ ω=y}=law {y} := hθ.measure_eq (measurableSet_singleton y)
      simpa only [not_not,measure_singleton] using hh
    calc
      _ = μ.real {ω | θ ω ≤ y} := by
        apply measureReal_congr
        filter_upwards [hz] with ω hn
        apply propext
        exact ⟨le_of_lt,fun h ↦ lt_of_le_of_ne h hn⟩
      _ = law.real (Iic y) := hθ.measureReal_eq measurableSet_Iic
      _ = cdf law y := (cdf_eq_real law y).symm
  have hweak (y : ℝ) : μ.real {ω | θ ω ≤ y}=cdf law y :=
    (hθ.measureReal_eq measurableSet_Iic).trans (cdf_eq_real law y).symm
  have hl : {ω | θ ω < Z-δ} ⊆
      {ω | FirstMark (nativeHistories r H ω) a index seen entry deadline} ∪ bad := by
    intro ω hω
    change θ ω < Z-δ at hω
    by_cases he : ω ∈ bad
    · exact Or.inr he
    · apply Or.inl
      apply (hc ω he).accepts
      exact mul_lt_mul_of_pos_left (by linarith : δ < Z-θ ω) hk
  have hu : {ω | FirstMark (nativeHistories r H ω) a index seen entry deadline} ⊆
      {ω | θ ω ≤ Z+δ} ∪ bad := by
    intro ω hω
    by_cases he : ω ∈ bad
    · exact Or.inr he
    · left
      by_contra hn
      change ¬θ ω ≤ Z+δ at hn
      have hd : k*(Z-θ ω) < -(k*δ) := by
        have hh := mul_lt_mul_of_pos_left (show Z-θ ω < -δ by linarith) hk
        nlinarith
      exact (hc ω he).not_accepts hd hω
  have hlo := (measureReal_mono (μ := μ) hl).trans (measureReal_union_le _ _)
  have hhi := (measureReal_mono (μ := μ) hu).trans (measureReal_union_le _ _)
  rw [hstrict] at hlo
  rw [hweak] at hhi
  constructor <;> linarith

end Native

/-- S7 finite dose or strength comparisons pay both complete failure
allowances and all read errors. No derivative is extrapolated. -/
theorem source_probability_order {P P' lo hi lo' hi' ε ε' : ℝ}
    (h : lo-ε ≤ P ∧ P ≤ hi+ε) (h' : lo'-ε' ≤ P' ∧ P' ≤ hi'+ε') :
    (hi+ε+ε' < lo' → P < P') ∧ (hi'+ε'+ε < lo → P' < P) := by
  constructor <;> intro hs <;> linarith [h.1,h.2,h'.1,h'.2]

end
end MindFormal.A617Transaction
