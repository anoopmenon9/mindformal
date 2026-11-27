import MindFormal.Tools.A617Judgment.EpisodeMarks
import LevyStochCalc.Poisson.RandomMeasure
set_option linter.style.header false

/-! The episode clock is the pinned Poisson recipe on unit time cells.
Its random atoms remain explicit coordinates, so later pathwise identities
can use actual finite jump lists rather than a postulated Dynkin process. -/
namespace MindFormal.A617Judgment.Episodes.Clock
noncomputable section
open MeasureTheory ProbabilityTheory Set
open LevyStochCalc.Poisson
open scoped NNReal ENNReal
variable {M : Type*} [MeasurableSpace M]

def cell (n : ℕ) : Set ℝ := Ico (n : ℝ) (n+1)

theorem cell_disjoint : Pairwise (fun n m ↦ Disjoint (cell n) (cell m)) := by
  intro n m hnm
  rcases lt_or_gt_of_ne hnm with h | h
  · apply Set.Ico_disjoint_Ico.2
    have hh : (n : ℝ)+1 ≤ m := by exact_mod_cast h
    exact (min_le_left _ _).trans (hh.trans (le_max_right _ _))
  · apply Set.Ico_disjoint_Ico.2
    have hh : (m : ℝ)+1 ≤ n := by exact_mod_cast h
    exact (min_le_right _ _).trans (hh.trans (le_max_left _ _))

theorem cell_cover : (⋃ n, cell n) = Ici 0 := by
  ext t
  constructor
  · intro ht
    obtain ⟨n,hn⟩ := mem_iUnion.1 ht
    exact (Nat.cast_nonneg n).trans hn.1
  · intro ht
    exact mem_iUnion.2 ⟨⌊t⌋₊,Nat.floor_le ht,Nat.lt_floor_add_one t⟩

def timeLaw (n : ℕ) : Measure ℝ := volume.restrict (cell n)

instance timeLaw_probability (n : ℕ) : IsProbabilityMeasure (timeLaw n) := by
  constructor
  simp [timeLaw,cell,Real.volume_Ico]

def cellLaw (ρ : Measure M) (n : ℕ) : Measure (ℝ × M) := (timeLaw n).prod ρ

instance cellLaw_probability (ρ : Measure M) [IsProbabilityMeasure ρ] (n : ℕ) :
    IsProbabilityMeasure (cellLaw ρ n) :=
  inferInstanceAs (IsProbabilityMeasure ((timeLaw n).prod ρ))

abbrev Space (M : Type*) := ℕ → PieceSpace (ℝ × M)

def intensity (q : ℝ≥0) (ρ : Measure M) : Measure M := (q : ℝ≥0∞) • ρ

instance intensity_finite (q : ℝ≥0) (ρ : Measure M) [IsProbabilityMeasure ρ] :
    IsFiniteMeasure (intensity q ρ) := by
  constructor
  simp [intensity,Measure.smul_apply]

def law (q : ℝ≥0) (ρ : Measure M) [IsProbabilityMeasure ρ] : Measure (Space M) :=
  superLaw (fun _ : ℕ ↦ q) (cellLaw ρ)

instance law_probability (q : ℝ≥0) (ρ : Measure M) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (law q ρ) :=
  inferInstanceAs (IsProbabilityMeasure (superLaw (fun _ : ℕ ↦ q) (cellLaw ρ)))

theorem super_intensity (q : ℝ≥0) (ρ : Measure M) [IsProbabilityMeasure ρ] :
    superIntensity (fun _ : ℕ ↦ q) (cellLaw ρ) = referenceIntensity (intensity q ρ) := by
  unfold superIntensity referenceIntensity intensity cellLaw timeLaw
  rw [← cell_cover,Measure.restrict_iUnion cell_disjoint (fun _ ↦ measurableSet_Ico),
    Measure.prod_sum_left]
  congr 1
  funext n
  exact (Measure.prod_smul_right _).symm

/-- The clock law is constructed on explicit Poisson counts and atom
coordinates. Its defining properties use the installed recipe proofs. -/
def randomMeasure (q : ℝ≥0) (ρ : Measure M) [IsProbabilityMeasure ρ] :
    PoissonRandomMeasure (law q ρ) (intensity q ρ) := by
  let r : ℕ → ℝ≥0 := fun _ ↦ q
  let laws := cellLaw ρ
  have hint := super_intensity q ρ
  have hm : ∀ {B : Set (ℝ × M)}, MeasurableSet B →
      Measurable (fun ω : Space M ↦ superposition ω B) :=
    fun hB ↦ measurable_superposition hB
  have hi : ∀ {κ : Type} [Countable κ] (B : κ → Set (ℝ × M)),
      (∀ i, MeasurableSet (B i)) → Pairwise (fun i j ↦ Disjoint (B i) (B j)) →
      iIndepFun (fun i (ω : Space M) ↦ superposition ω (B i)) (law q ρ) :=
    fun B hB hd ↦ iIndepFun_superposition r laws hB hd
  exact
    { N := superposition
      measurable_eval := hm
      integer_valued := fun hB hfin ↦ ae_exists_nat_superposition r laws hB (by rwa [hint])
      infinite_at_infinite_intensity := fun hB hinf ↦
        ae_eq_top_superposition r laws hB (by rwa [hint])
      poisson_law := fun hB hfin ↦ by
        change (superLaw r laws).map _ = _
        rw [map_superposition r laws hB (by rwa [hint]),hint]
        rfl
      independent_disjoint := fun B hB hd ↦ iIndepFun_superposition r laws hB hd
      joint_past_future_independent := fun {s t} _ hst {S} hS _ ↦ by
        have hh := indep_of_disjoint_region_of_indep hm hi
          (measurableSet_Ioc.prod hS : MeasurableSet (Ioc s t ×ˢ S))
        refine indep_of_indep_of_le_left hh (iSup₂_le fun C hC ↦ le_iSup₂_of_le C ?_ le_rfl)
        exact ⟨(Set.disjoint_prod.2 (Or.inl (Set.Iic_disjoint_Ioc le_rfl))).mono_left hC.1,hC.2⟩ }

end
end MindFormal.A617Judgment.Episodes.Clock
