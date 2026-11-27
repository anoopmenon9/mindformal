import MindFormal.Tools.A699Shared.SymmetricRace
set_option linter.style.header false

namespace MindFormal.A709HeldConcepts
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Function A699Shared
open scoped ENNReal BigOperators

/-- Every rival of the declared label participates, on the closed deadline. -/
def indexedRaceEvent {I Ω : Type*} (τ : I → Ω → ℝ≥0∞)
    (i : I) (H : ℝ≥0∞) (priority : I → I → Bool) : Set Ω :=
  {ω | τ i ω ≤ H ∧ ∀ j, j ≠ i → τ j ω ∈ survivalSet (priority i j) (τ i ω)}

theorem indexedRaceEvent_transport {I Ω : Type*} {m : ℕ}
    (e : Fin (m + 1) ≃ I) (τ : I → Ω → ℝ≥0∞) (i : Fin (m + 1))
    (H : ℝ≥0∞) (priority : I → I → Bool) :
    indexedRaceEvent τ (e i) H priority = raceEvent (fun j ↦ τ (e j))
      (fun j ↦ τ (e j)) i H (fun k ↦ priority (e i) (e (i.succAbove k))) := by
  ext ω
  constructor
  · rintro ⟨hh, hr⟩
    exact ⟨hh, fun k ↦ hr _ (fun h ↦ Fin.succAbove_ne i k (e.injective h))⟩
  · rintro ⟨hh, hr⟩
    refine ⟨hh, fun j hji ↦ ?_⟩
    obtain ⟨k, rfl⟩ := e.surjective j
    have hki : k ≠ i := fun h ↦ hji (congrArg e h)
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hki
    exact hr l

/-- A nonempty finite type always admits the displayed transport. -/
theorem finite_nonempty_enumeration (I : Type*) [Finite I] [Nonempty I] :
    ∃ m : ℕ, Nonempty (Fin (m + 1) ≃ I) := by
  let := Fintype.ofFinite I
  refine ⟨Fintype.card I - 1, ?_⟩
  have hc : Fintype.card I = Fintype.card I - 1 + 1 := by
    have := Fintype.card_pos (α := I)
    omega
  exact ⟨(Fintype.equivFinOfCardEq hc).symm⟩

/-- Finite first-arrival labels exhaust exactly the hit event, almost
surely, when finite simultaneous arrivals have been ruled out. The
complement remains an explicit probability mass. -/
theorem finite_race_partition {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ}
    (τ : Fin (m + 1) → Ω → ℝ≥0∞) (hm : ∀ i, Measurable (τ i))
    (H : ℝ≥0∞)
    (hnt : ∀ᵐ ω ∂μ, ∀ i j, τ i ω ≤ H → τ i ω = τ j ω → i = j)
    (hfinite : ∀ ω i, τ i ω ≤ H ∨ τ i ω = ∞) (hH : H ≠ ∞) :
    μ.real {ω | ∀ i, τ i ω = ∞} =
      1 - ∑ i, μ.real (strictFirst τ i H) := by
  classical
  have hu : (⋃ i, strictFirst τ i H) =ᵐ[μ] {ω | ∃ i, τ i ω ≤ H} := by
    filter_upwards [hnt] with ω hω
    apply propext
    constructor
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact ⟨i, hi.1⟩
    · rintro ⟨i, hi⟩
      obtain ⟨k, _, hk⟩ := Set.exists_min_image (univ : Set (Fin (m + 1)))
        (fun k ↦ τ k ω) (Set.toFinite _) ⟨i, mem_univ i⟩
      have hkH : τ k ω ≤ H := (hk i (mem_univ i)).trans hi
      apply mem_iUnion.mpr
      refine ⟨k, hkH, fun j hji ↦ ?_⟩
      exact lt_of_le_of_ne (hk j (mem_univ j))
        (fun he ↦ hji (hω k j hkH he).symm)
  have hsum : μ.real {ω | ∃ i, τ i ω ≤ H} =
      ∑ i, μ.real (strictFirst τ i H) :=
    (congrArg ENNReal.toReal (measure_congr hu)).symm.trans
      (measureReal_iUnion_fintype (strictFirst_disjoint τ H)
        (fun i ↦ strictFirst_measurable τ hm i H))
  have hc : {ω | ∀ i, τ i ω = ∞} = {ω | ∃ i, τ i ω ≤ H}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, not_exists]
    constructor
    · intro h i hi
      rw [h i] at hi
      exact hH (top_le_iff.mp hi)
    · intro h i
      exact (hfinite ω i).resolve_left (h i)
  rw [hc, measureReal_compl, probReal_univ, hsum]
  simpa only [ofPred_exists] using
    (MeasurableSet.iUnion (fun i ↦ measurableSet_le (hm i) measurable_const))

end
end MindFormal.A709HeldConcepts
