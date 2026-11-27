import MindFormal.Example.CompanionExchange.Sample
import MindFormal.Tools.CompanionExchange.Comparison
import MindFormal.Run.A640SharedReports.OriginalCoordinates
import MindFormal.Tools.ExcursionEvent
import MindFormal.Tools.A640SharedReports.EventCore

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionExchange
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ReceiptTiming
open CountableScopeRepair A640SharedReports
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def sourceOf (c : Coord) : Source :=
  match c with
  | .inl ij => .inl ij
  | .inr (.inl i) => .inr (.inl i)
  | .inr (.inr (.inl iba)) => .inr (.inr iba)
  | .inr (.inr (.inr _)) => .inl (0, 0)

def exchangeRow (j : Fin 2) (ε : ℝ) (c : Coord) (s : PairSource) : ℝ :=
  match c with
  | .inr (.inr (.inr _)) => 0
  | _ => if s = (j, sourceOf c) then ε else 0

theorem exchange_loading (j : Fin 2) (ε : ℝ)
    (z : InstanceArguments 4 2 Unit Unit) (c : Coord) (s : PairSource) :
    (pairMind j ε).amplitude z c s = exchangeRow j ε c s := by
  rcases c with ij | (i | (iba | il))
  all_goals
    simp only [pairMind, pairData, ReceiptTiming.loading, exchangeRow, sourceOf]
    split_ifs <;> simp_all [Prod.ext_iff]

def originalGood {Ω : Type*} (B : PairSource → ℝ≥0 → Ω → ℝ) : Set Ω :=
  {ω | ∀ s t, t ≤ 10 → |epsilon * B s t ω| ≤ noiseBudget}

def exchangeFailure : ℝ := 112 * Real.exp (-(5 * 10^10 : ℝ))

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ}
  {B : PairSource → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

include hB in
theorem originalGood_failure : μ.real (originalGood B)ᶜ ≤ exchangeFailure := by
  have hu := brownian_excursion_union B (fun s ↦ hB.brownian s) 10 (by norm_num)
    (fun _ ↦ epsilon) (fun _ ↦ noiseBudget)
    (fun _ ↦ by norm_num [epsilon]) (fun _ ↦ by norm_num [noiseBudget])
    (fun _ _ ↦ by norm_num [noiseBudget])
  have heq : excursionFailure 10 epsilon noiseBudget =
      2 * Real.exp (-(5 * 10^10 : ℝ)) := by
    norm_num [excursionFailure, epsilon, noiseBudget]
  simp only [heq, Finset.sum_const, Finset.card_univ, pair_source_count,
    nsmul_eq_mul] at hu
  change μ.real {ω | ¬∀ s t, t ≤ 10 → |epsilon * B s t ω| ≤ noiseBudget} ≤ _
  convert hu using 1
  unfold exchangeFailure
  ring

variable (E : CompleteExperiment (A := Fin 2) (N := fun _ ↦ 4) (n := fun _ ↦ 2)
  (V := fun _ ↦ Unit) (Λ := fun _ ↦ Unit) hB)

/-- The same diagonal 56-source event bounds every original coordinate
innovation; the trace rows are exactly zero. -/
theorem original_innovations
    (hm : ∀ j, E.observed.member j = pairMind j epsilon) :
    ∀ᵐ ω ∂μ, ω ∈ originalGood B → ∀ j (t : ℝ≥0), t ≤ 10 → ∀ c,
      |CompleteProjection.coordinateInnovation E j c t ω| ≤ noiseBudget := by
  have hr := ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun c : Coord ↦
    coordinate_constant_innovation E j 10 c (exchangeRow j epsilon c)
      (by intro t ω s; rw [hm j]; exact exchange_loading j epsilon _ c s)
  have hz := ae_all_iff.mpr fun s : PairSource ↦ (hB.brownian s).eval_zero_ae_eq_zero
  filter_upwards [hr, hz] with ω hr hz hg j t ht c
  rw [hr j c t ht]
  rcases c with ij | (i | (iba | il))
  · simpa only [exchangeRow, ite_mul, zero_mul, sourceOf, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, hz, sub_zero] using hg (j, .inl ij) t ht
  · simpa only [exchangeRow, ite_mul, zero_mul, sourceOf, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, hz, sub_zero] using hg (j, .inr (.inl i)) t ht
  · simpa only [exchangeRow, ite_mul, zero_mul, sourceOf, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, hz, sub_zero] using hg (j, .inr (.inr iba)) t ht
  · simpa only [exchangeRow, zero_mul, Finset.sum_const_zero, abs_zero] using
      (show (0 : ℝ) ≤ noiseBudget by norm_num [noiseBudget])

end
end MindFormal.CompanionExchange
