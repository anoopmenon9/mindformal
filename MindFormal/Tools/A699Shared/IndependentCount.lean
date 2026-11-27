import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable Classical.decEq

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]

def successes (E : I → Set Ω) (ω : Ω) : Finset I :=
  Finset.univ.filter fun i ↦ ω ∈ E i

def countEvent (E : I → Set Ω) (m : ℕ) : Set Ω :=
  {ω | m ≤ (successes E ω).card}

def eventPattern (E : I → Set Ω) (s : Finset I) : Set Ω :=
  ⋂ i, if i ∈ s then E i else (E i)ᶜ

omit [MeasurableSpace Ω] in
theorem eventPattern_eq (E : I → Set Ω) (s : Finset I) :
    eventPattern E s = {ω | successes E ω = s} := by
  ext ω
  simp only [eventPattern, mem_iInter, mem_ofPred_eq]
  constructor
  · intro h
    ext i
    simp only [successes, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i ∈ s <;> simpa [hi] using h i
  · intro h i
    have he := Finset.ext_iff.mp h i
    simp only [successes, Finset.mem_filter, Finset.mem_univ, true_and] at he
    by_cases hi : i ∈ s <;> simp_all

omit [Fintype I] in
theorem eventPattern_measurable [Finite I] (E : I → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (s : Finset I) : MeasurableSet (eventPattern E s) := by
  apply MeasurableSet.iInter
  intro i
  split_ifs <;> first | exact hE i | exact (hE i).compl

omit [MeasurableSpace Ω] in
theorem countEvent_union (E : I → Set Ω) (m : ℕ) :
    countEvent E m = ⋃ s ∈ (Finset.univ.filter fun s : Finset I ↦ m ≤ s.card),
      eventPattern E s := by
  ext ω
  simp only [countEvent, mem_ofPred_eq, mem_iUnion, eventPattern_eq, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro h
    exact ⟨successes E ω, h, rfl⟩
  · rintro ⟨s, hs, he⟩
    simpa [he] using hs

theorem countEvent_measurable (E : I → Set Ω) (hE : ∀ i, MeasurableSet (E i)) (m : ℕ) :
    MeasurableSet (countEvent E m) := by
  rw [countEvent_union]
  exact MeasurableSet.biUnion (to_countable _) fun s _ ↦ eventPattern_measurable E hE s

/-- The explicit heterogeneous independent count tail. Its arguments
are probabilities of events on individual sources, never probabilities
of mutually dependent native activities. -/
def poissonBinomial (p : I → ℝ) (m : ℕ) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Finset I ↦ m ≤ s.card),
    (∏ i ∈ s, p i) * ∏ i ∈ sᶜ, (1 - p i)

theorem independent_pattern (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : I → Set Ω) (hE : ∀ i, MeasurableSet (E i)) (hi : iIndepSet E μ)
    (s : Finset I) : μ.real (eventPattern E s) =
      (∏ i ∈ s, μ.real (E i)) * ∏ i ∈ sᶜ, (1 - μ.real (E i)) := by
  have h := (iIndepSet_iff E μ).mp hi Finset.univ
    (f := fun i ↦ if i ∈ s then E i else (E i)ᶜ) (by
      intro i _
      have he : MeasurableSet[MeasurableSpace.generateFrom {E i}] (E i) :=
        MeasurableSpace.measurableSet_generateFrom (mem_singleton _)
      split_ifs <;> first | exact he | exact he.compl)
  simp only [Finset.mem_univ, iInter_true] at h
  have hr := congrArg ENNReal.toReal h
  simp only [ENNReal.toReal_prod, ← measureReal_def] at hr
  rw [← Finset.prod_mul_prod_compl s (fun i ↦ μ.real (if i ∈ s then E i else (E i)ᶜ))] at hr
  convert hr using 1
  · rfl
  · congr 1
    · apply Finset.prod_congr rfl
      intro i hi
      simp [hi]
    · apply Finset.prod_congr rfl
      intro i hi
      simp only [Finset.mem_compl] at hi
      simp [hi, measureReal_compl (hE i)]

/-- Independent measurable events have exactly the Poisson-binomial
count probability. The full pattern law is derived from independence. -/
theorem independent_count (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : I → Set Ω) (hE : ∀ i, MeasurableSet (E i)) (hi : iIndepSet E μ) (m : ℕ) :
    μ.real (countEvent E m) = poissonBinomial (fun i ↦ μ.real (E i)) m := by
  rw [countEvent_union, measureReal_biUnion_finset]
  · exact Finset.sum_congr rfl fun s _ ↦ independent_pattern μ E hE hi s
  · intro s _ t _ hst
    apply disjoint_left.mpr
    intro ω hs ht
    rw [eventPattern_eq] at hs ht
    exact hst (hs.symm.trans ht)
  · exact fun s _ ↦ eventPattern_measurable E hE s

def binomialTail (N m : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ (Finset.range (N + 1)).filter (m ≤ ·),
    (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)

/-- With equal probabilities the heterogeneous formula is the printed
binomial tail, including counts zero and above the number of members. -/
theorem poissonBinomial_constant (p : ℝ) (m : ℕ) :
    poissonBinomial (I := I) (fun _ ↦ p) m = binomialTail (Fintype.card I) m p := by
  simp only [poissonBinomial, Finset.sum_filter, Finset.prod_const, Finset.card_compl]
  rw [← Finset.powerset_univ, Finset.sum_powerset]
  have he (k : ℕ) :
      (∑ s ∈ Finset.powersetCard k (Finset.univ : Finset I),
        if m ≤ s.card then p ^ s.card * (1 - p) ^ (Fintype.card I - s.card) else 0) =
      if m ≤ k then (Fintype.card I).choose k * p ^ k * (1 - p) ^ (Fintype.card I - k) else 0 := by
    rw [Finset.sum_powersetCard k _ (fun l ↦
      if m ≤ l then p ^ l * (1 - p) ^ (Fintype.card I - l) else 0)]
    simp only [Finset.card_univ, nsmul_eq_mul]
    split_ifs <;> ring
  simp_rw [he]
  simp only [binomialTail, Finset.card_univ, Finset.sum_filter]

end
end MindFormal.A699Shared
