import MindFormal.Run.A654StandardsWhole.Record

set_option linter.style.header false

namespace MindFormal.A654StandardsWhole
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators

/-- A declared bounded score on the finite read vector. Its regularity
is a deterministic property of the observer, not a native error premise. -/
structure BoundedReadObservers (Q Obs : Type*) [Fintype Q] where
  observe : Obs → (Q → ℝ) → ℝ
  measurable : ∀ o, Measurable (observe o)
  bounded : ∀ o x, observe o x ∈ Icc (0 : ℝ) 1
  weight : Obs → Q → ℝ
  weight_nonneg : ∀ o q, 0 ≤ weight o q
  difference : ∀ o x y, |observe o x-observe o y| ≤
    ∑ q, weight o q*|x q-y q|

variable {A Q Obs : Type*} [Fintype Q] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Finite (V a)] [∀ a, Finite (Λ a)]

def normalizedRecordReads (player : Q → A) (time : Q → ℝ≥0)
    (port : ∀ q, Fin (N (player q))) (chi : ℝ)
    (r : OfferRecord A N n V Λ Unit) : Q → ℝ :=
  fun q ↦ recordActivity (player q) (time q) (port q) r/chi

def profileRegion (player : Q → A) (time : Q → ℝ≥0)
    (port : ∀ q, Fin (N (player q))) (chi : ℝ) (reference error : Q → ℝ) :
    Set (OfferRecord A N n V Λ Unit) :=
  {r | ∀ q, |normalizedRecordReads player time port chi r q-reference q| ≤ error q}

omit [Fintype Q] in
theorem profileRegion_measurable [Finite Q] (player : Q → A) (time : Q → ℝ≥0)
    (port : ∀ q, Fin (N (player q))) (chi : ℝ) (reference error : Q → ℝ) :
    MeasurableSet (profileRegion (n := n) (V := V) (Λ := Λ)
      player time port chi reference error) := by
  have he : profileRegion (n := n) (V := V) (Λ := Λ) player time port chi reference error =
      ⋂ q : Q, {r : OfferRecord A N n V Λ Unit |
        |recordActivity (player q) (time q) (port q) r/chi-reference q| ≤ error q} := by
    ext r
    simp only [profileRegion,normalizedRecordReads,mem_ofPred_eq,mem_iInter]
  rw [he]
  exact MeasurableSet.iInter fun q ↦ measurableSet_le
    ((((recordActivity_measurable (player q) (time q) (port q)).div_const chi).sub_const
      (reference q)).abs) measurable_const

def recordObserver (O : BoundedReadObservers Q Obs) (player : Q → A) (time : Q → ℝ≥0)
    (port : ∀ q, Fin (N (player q))) (chi : ℝ) (o : Obs)
    (r : OfferRecord A N n V Λ Unit) : ℝ :=
  O.observe o (normalizedRecordReads player time port chi r)

theorem recordObserver_measurable (O : BoundedReadObservers Q Obs)
    (player : Q → A) (time : Q → ℝ≥0) (port : ∀ q, Fin (N (player q)))
    (chi : ℝ) (o : Obs) :
    Measurable (recordObserver (n := n) (V := V) (Λ := Λ) O player time port chi o) :=
  (O.measurable o).comp (Measurable.of_eval (fun q ↦
    (recordActivity_measurable (player q) (time q) (port q)).div_const chi))

omit [∀ a, Finite (V a)] [∀ a, Finite (Λ a)] in
theorem recordObserver_error (O : BoundedReadObservers Q Obs)
    (player : Q → A) (time : Q → ℝ≥0) (port : ∀ q, Fin (N (player q)))
    (chi : ℝ) (reference error : Q → ℝ) (o : Obs)
    {r : OfferRecord A N n V Λ Unit}
    (hr : r ∈ profileRegion player time port chi reference error) :
    |recordObserver O player time port chi o r-O.observe o reference| ≤
      ∑ q, O.weight o q*max 0 (error q) := by
  exact (O.difference o _ _).trans (Finset.sum_le_sum (fun q _ ↦
    mul_le_mul_of_nonneg_left ((hr q).trans (le_max_right _ _)) (O.weight_nonneg o q)))

end
end MindFormal.A654StandardsWhole
