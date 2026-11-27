import MindFormal.Chapters.Ch12.PendingNumerical
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Judgment
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

def numericalSide (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (numbers : Set (Fin N)) (after : ℝ) (side : Set (Fin N)) : Set Ω :=
  {ω | (E.supportRecord H false
    (firstNumberIndex ((E.supportHistory ω).native H false) numbers after) ω).2 ∈
      Sum.inl '' (numbers ∩ side)}

theorem numericalSide_measurable (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (numbers : Set (Fin N)) (after : ℝ) (side : Set (Fin N)) :
    MeasurableSet (numericalSide E H numbers after side) :=
  (Set.to_countable _).measurableSet.preimage
    ((firstNumber_record_measurable E H numbers after).snd)

theorem numericalSide_mono (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (numbers : Set (Fin N)) (after : ℝ) {a b : Set (Fin N)} (hab : a ⊆ b) :
    numericalSide E H numbers after a ⊆ numericalSide E H numbers after b := by
  rintro ω ⟨i,⟨hi,ha⟩,he⟩
  exact ⟨i,⟨hi,hab ha⟩,he⟩

/-- The defective first-number mass splits into the two numerical sides.
Deferrals supply neither side. This is an equality of original native events. -/
theorem numericalSide_split (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (numbers : Set (Fin N)) (after : ℝ) (ell : Fin N → ℝ) (z : ℝ) :
    E.ground.μ.real (numericalSide E H numbers after {i | ell i ≤ z})+
      E.ground.μ.real (numericalSide E H numbers after {i | z < ell i})=
        E.ground.μ.real (numericalSide E H numbers after univ) := by
  let : IsProbabilityMeasure E.ground.μ := E.ground.probability
  have hd : Disjoint (numericalSide E H numbers after {i | ell i ≤ z})
      (numericalSide E H numbers after {i | z < ell i}) := by
    rw [Set.disjoint_left]
    rintro ω ⟨i,⟨_,hi⟩,he⟩ ⟨j,⟨_,hj⟩,hf⟩
    have hij : i=j := Sum.inl_injective (he.trans hf.symm)
    subst j
    change ell i ≤ z at hi
    change z < ell i at hj
    exact (not_lt_of_ge hi) hj
  have hu : numericalSide E H numbers after {i | ell i ≤ z} ∪
      numericalSide E H numbers after {i | z < ell i}=
        numericalSide E H numbers after univ := by
    ext ω
    constructor
    · rintro (⟨i,⟨hi,_⟩,he⟩|⟨i,⟨hi,_⟩,he⟩) <;> exact ⟨i,⟨hi,mem_univ _⟩,he⟩
    · rintro ⟨i,⟨hi,_⟩,he⟩
      rcases le_or_gt (ell i) z with h|h
      · exact Or.inl ⟨i,⟨hi,h⟩,he⟩
      · exact Or.inr ⟨i,⟨hi,h⟩,he⟩
  rw [← hu,measureReal_union hd (numericalSide_measurable E H numbers after _)]

/-- AN10's conditioning arithmetic and lower-median separation, allowing
strictly positive defective report masses below one. -/
theorem defective_median_separation (Flo Fhi : ℝ → ℝ) (Rlo Rhi L U z : ℝ)
    (hFhi : Monotone Fhi) (hnhi : 0 ≤ Fhi z)
    (hRlo : Rlo ≤ 1) (hRhi : Rhi ≤ 1)
    (hpartlo : Flo z ≤ Rlo)
    (hL : L ≤ Flo z) (hU : U ≤ Rhi-Fhi z)
    (low : 1/2 < L) (high : 1/2 < U) :
    0 < Rlo ∧ 0 < Rhi ∧ L ≤ Flo z/Rlo ∧ Fhi z/Rhi ≤ 1-U ∧
    ∀ ml mh, (1/2 ≤ Flo ml/Rlo) → (∀ y < ml, Flo y/Rlo < 1/2) →
      (1/2 ≤ Fhi mh/Rhi) → (∀ y < mh, Fhi y/Rhi < 1/2) → ml ≤ z ∧ z < mh := by
  have hp0 : 0 < Rlo := by linarith
  have hp1 : 0 < Rhi := by linarith
  have hlo : L ≤ Flo z/Rlo := (le_div_iff₀ hp0).mpr (by nlinarith)
  have hhi : Fhi z/Rhi ≤ 1-U := (div_le_iff₀ hp1).mpr (by nlinarith)
  refine ⟨hp0,hp1,hlo,hhi,?_⟩
  intro ml mh _ hml hmh _
  constructor
  · by_contra hn
    exact (not_lt_of_ge (low.le.trans hlo)) (hml z (lt_of_not_ge hn))
  · by_contra hn
    have hh := div_le_div_of_nonneg_right (hFhi (le_of_not_gt hn)) hp1.le
    linarith

end
end MindFormal.Judgment
