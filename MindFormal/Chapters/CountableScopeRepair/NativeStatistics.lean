import MindFormal.Chapters.CountableScopeRepair.Definitions
import MindFormal.Chapters.CountableScopeRepair.RecordMeasurability
import MindFormal.Chapters.Ch12.LeadConfidence.CompletedLaw
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.CountableScopeRepair
noncomputable section
open LeadConfidence Set MeasureTheory ProbabilityTheory Judgment
open scoped NNReal ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Countable J]

/-- The source's observed binary residual, read from the original records. -/
def nativeResidual (E : NativeHistory Ω N n T Λ J) (R : ℝ≥0)
    (fav riv : Fin N) (slot : Ω → ℕ) (ell : Fin N → ℝ) (ω : Ω) : ℝ :=
  feeRating E R slot ell ω-
    {z | (feeAnswerRecord E R (fun _ ↦ fav) (fun _ ↦ riv) (fun _ ↦ 0) z).2=Sum.inl fav}.indicator
      (fun _ ↦ (1:ℝ)) ω

theorem native_residual_measurable (E : NativeHistory Ω N n T Λ J) (R : ℝ≥0)
    (fav riv : Fin N) (slot : Ω → ℕ) (hs : Measurable slot) (ell : Fin N → ℝ) :
    Measurable (nativeResidual E R fav riv slot ell) := by
  apply (rating_measurable E R slot hs ell).sub
  exact measurable_const.indicator (measurableSet_eq_fun
    (answer_record_measurable E R (fun _ ↦ fav) (fun _ ↦ riv) (fun _ ↦ 0)
      measurable_const measurable_const measurable_const).snd measurable_const)

/-- Completion, including the declared rating band, proves the half-range
bound needed by conditional Hoeffding. -/
theorem native_residual_range (E : NativeHistory Ω N n T Λ J) (R : ℝ≥0)
    (fav riv : Fin N) (slot : Ω → ℕ) (ell : Fin N → ℝ) (band : Set (Fin N))
    (range : ∀ k ∈ band, ell k ∈ Icc (1/2:ℝ) 1) (delay : ℝ)
    {ω : Ω} (hω : ω ∈ feeCompleted E R (fun _ ↦ fav) (fun _ ↦ riv) (fun _ ↦ 0) slot band delay) :
    nativeResidual E R fav riv slot ell ω ∈ Icc (-1/2:ℝ) 1 := by
  classical
  obtain ⟨ta,tr,i,k,hai,hpair,hreport,hband,ht0,ht,htR,hd⟩ := hω
  have hQ : feeRating E R slot ell ω=ell k := by simp [feeRating,hreport]
  have hh := range k hband
  dsimp only [nativeResidual]
  rw [hQ]
  simp only [Set.indicator]
  split_ifs <;> constructor <;> linarith [hh.1,hh.2]

/-- The native completion law has exactly the OC1.16 gap as its residual mean. -/
theorem native_residual_mean (E : NativeHistory Ω N n T Λ J) (R : ℝ≥0)
    (fav riv : Fin N) (slot : Ω → ℕ) (hs : Measurable slot) (ell : Fin N → ℝ)
    (D : Set Ω) :
    (∫ ω,nativeResidual E R fav riv slot ell ω ∂E.ground.μ[|D])=
      (∫ ω in D,feeRating E R slot ell ω ∂E.ground.μ)/E.ground.μ.real D-
        E.ground.μ.real (D ∩ {ω | (feeAnswerRecord E R (fun _ ↦ fav) (fun _ ↦ riv)
          (fun _ ↦ 0) ω).2=Sum.inl fav})/E.ground.μ.real D := by
  let := E.ground.probability
  exact completed_residual_mean _ _ _ (measurableSet_eq_fun
    (answer_record_measurable E R (fun _ ↦ fav) (fun _ ↦ riv) (fun _ ↦ 0)
      measurable_const measurable_const measurable_const).snd measurable_const)
    _ (rating_integrable E R slot hs ell).integrableOn

/-- Changing only the external correct key preserves every native lead and
report; the two completed correct-first probabilities add to one. -/
theorem native_key_exchange (E : NativeHistory Ω N n T Λ J) (R : ℝ≥0)
    (fav riv : Fin N) (hne : fav≠riv) (slot : Ω → ℕ) (hs : Measurable slot)
    (ell : Fin N → ℝ) (band : Set (Fin N)) (delay : ℝ) (I : Set ℝ) (hI : MeasurableSet I)
    (positive : 0<E.ground.μ.real (feeCompleted E R (fun _ ↦ fav) (fun _ ↦ riv)
      (fun _ ↦ 0) slot band delay ∩ (feeRating E R slot ell) ⁻¹' I)) :
    let D := feeCompleted E R (fun _ ↦ fav) (fun _ ↦ riv) (fun _ ↦ 0) slot band delay ∩
      (feeRating E R slot ell) ⁻¹' I
    let C := fun k ↦ {ω | (feeAnswerRecord E R (fun _ ↦ fav) (fun _ ↦ riv) (fun _ ↦ 0) ω).2=Sum.inl k}
    E.ground.μ.real (D ∩ C fav)/E.ground.μ.real D+
      E.ground.μ.real (D ∩ C riv)/E.ground.μ.real D=1 := by
  let := E.ground.probability
  dsimp only
  let D := feeCompleted E R (fun _ ↦ fav) (fun _ ↦ riv) (fun _ ↦ 0) slot band delay ∩
      (feeRating E R slot ell) ⁻¹' I
  let C := fun k ↦ {ω | (feeAnswerRecord E R (fun _ ↦ fav) (fun _ ↦ riv) (fun _ ↦ 0) ω).2=Sum.inl k}
  have hD : MeasurableSet D :=
    (completed_measurable E R _ _ _ measurable_const measurable_const measurable_const slot hs band delay).inter
      ((rating_measurable E R slot hs ell) hI)
  have hC (k : Fin N) : MeasurableSet (C k) := measurableSet_eq_fun
    (answer_record_measurable E R _ _ _ measurable_const measurable_const measurable_const).snd measurable_const
  have union : (D ∩ C fav) ∪ (D ∩ C riv)=D := by
    ext ω
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hω
      obtain ⟨ta,tr,i,k,ha,hi,hq,hk,ht0,ht,htR,hd⟩ := hω.1
      rcases (show i=fav ∨ i=riv by simpa using hi) with rfl | rfl
      · exact Or.inl ⟨hω,by dsimp [C]; rw [ha]⟩
      · exact Or.inr ⟨hω,by dsimp [C]; rw [ha]⟩
  have disj : Disjoint (D ∩ C fav) (D ∩ C riv) := disjoint_left.mpr (by
    intro ω hf hr
    exact hne (Sum.inl.inj (hf.2.symm.trans hr.2)))
  have hm := measureReal_union (μ := E.ground.μ) disj (hD.inter (hC riv))
  rw [union] at hm
  change E.ground.μ.real (D ∩ C fav)/E.ground.μ.real D+
      E.ground.μ.real (D ∩ C riv)/E.ground.μ.real D=1
  rw [← add_div,← hm,div_self (ne_of_gt positive)]

end
end MindFormal.CountableScopeRepair
