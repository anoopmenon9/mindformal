import MindFormal.Example.PageReductions.MutualBlock
set_option linter.style.header false

/-! The actual reserved-pool covariance of R3. The entire fresh mutual
block, including diagonal entries, is one scalar on the charged quiet tube. -/
namespace MindFormal.PageReductions.Preparation
noncomputable section
open Set MeasureTheory ContentPermutation
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {N : ℕ}

def representative (F : Finset (Fin N)) (f : Fin N) (i : Fin N) : Fin N :=
  if i ∈ F then f else i

def correlate (P : Flat.Parameters N) (F : Finset (Fin N)) (f : Fin N) : Flat.Parameters N :=
  { P with source := source (representative F f) }

theorem representative_swap (F : Finset (Fin N)) (f i j : Fin N) (hi : i ∈ F) (hj : j ∈ F)
    (k : Fin N) : representative F f (Equiv.swap i j k) = representative F f k := by
  by_cases hki : k = i
  · subst k
    simp [representative,hi,hj]
  by_cases hkj : k = j
  · subst k
    simp [representative,hi,hj]
  rw [Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- Positive per-coordinate amplitudes are preserved by orbit correlation. -/
theorem correlate_admitted (P : Flat.Parameters N) (F : Finset (Fin N)) (f : Fin N) :
    InstanceAdmission (Flat.mind (correlate P F f)) := Flat.admission _

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Constant loading gives a driver equality for any two rows sharing their
source and amplitude, without presuming independent coordinates. -/
theorem equal_relation_drivers (P : Flat.Parameters N)
    (B : EquationGround Ω (Flat.Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (Flat.mind P) B) (i j k l : Fin N)
    (hn : P.noise (.inl (i, j)) = P.noise (.inl (k, l)))
    (hs : P.source (.inl (i, j)) = P.source (.inl (k, l))) :
    ∀ᵐ ω ∂B.μ, ∀ t ≤ H,
      ((Flat.experimentWorld P B hB H W).supportHistory ω).driver t (.inl (i,j)) =
        ((Flat.experimentWorld P B hB H W).supportHistory ω).driver t (.inl (k,l)) := by
  let E := Flat.experimentWorld P B hB H W
  filter_upwards [E.ownPath_constant (Flat.constantNoise P),
    physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω he hgood t ht
  rw [E.own_driver_eq hgood,E.own_driver_eq hgood,he t ht,he t ht]
  change (∑ d, Flat.matrix P (.inl (i,j)) d*B.brownian d t ω) =
    ∑ d, Flat.matrix P (.inl (k,l)) d*B.brownian d t ω
  simp only [Flat.matrix,hn,hs]

/-- Equal trace columns plus reserved-label swaps reduce every mutual
entry to the chosen scalar entry. This includes all diagonal/off-diagonal
cases, not merely the permutation orbits of those pairs. -/
theorem mutual_scalar (P : Flat.Parameters N) (R : PhysicalGlobalData N 1 Unit Unit)
    (hd : R.data = canonicalPresenceData (Flat.mind P).drift)
    (F : Finset (Fin N)) (f : Fin N) (hf : f ∈ F) {T : ℝ} (hT : 0 ≤ T)
    (hstart : R.state 0 = 0)
    (hsym : ∀ i ∈ F, ∀ j ∈ F, ∀ t ∈ Icc 0 T,
      state (Equiv.swap i j) (R.state t) = R.state t)
    (hnoise : ∀ i ∈ F, ∀ j ∈ F, ∀ k ∈ F, ∀ t ∈ Icc 0 T,
      R.driver t.toNNReal (.inl (i, j)) = R.driver t.toNNReal (.inl (i, k))) :
    ∀ i ∈ F, ∀ j ∈ F, mindRelation (R.state T) i j = mindRelation (R.state T) f f := by
  have htrace (j : Fin N) (hj : j ∈ F) (t : ℝ) (ht : t ∈ Icc 0 T) :
      mindTrace (R.state t) j = mindTrace (R.state t) f := by
    funext u
    have he := congrFun (hsym f hf j hj t ht) (.inr (.inr (.inr (f,u))))
    simpa [state,coord,mindTrace] using he
  have hrow (i : Fin N) (hi : i ∈ F) (j : Fin N) (hj : j ∈ F) :
      mindRelation (R.state T) i j = mindRelation (R.state T) i f :=
    row_equal P R hd hT i j f (by rw [hstart]; rfl) (htrace j hj) (hnoise i hi j hj f hf)
  intro i hi j hj
  rw [hrow i hi j hj]
  have he := congrFun (hsym f hf i hi T ⟨hT,le_rfl⟩) (.inl (f,f))
  have he' : mindRelation (R.state T) i i = mindRelation (R.state T) f f := by
    simpa [state,coord,mindRelation] using he
  exact (hrow i hi i hi).symm.trans he'

end
end MindFormal.PageReductions.Preparation
