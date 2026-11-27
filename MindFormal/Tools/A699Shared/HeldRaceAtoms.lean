import MindFormal.Tools.A699Shared.HeldRaceOrder
import MindFormal.Tools.A699Shared.HeldAtoms
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Finite I]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : I → ℝ≥0 → Ω → ℝ}

def heldTimes (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0) (G : ℝ)
    (H : ℝ≥0) (start α : ℝ) (T : I → ℝ) (i : I) (ω : Ω) : ℝ≥0∞ :=
  heldClock ν G H start α (T i) (sourcePaths hB H ω i)

omit [Finite I] [IsProbabilityMeasure μ] in
theorem heldTimes_measurable (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0) (G : ℝ)
    (H : ℝ≥0) (start α : ℝ) (T : I → ℝ) (i : I) :
    Measurable (heldTimes hB ν G H start α T i) :=
  (heldClock_measurable ν G H start α (T i)).comp
    ((measurable_pi_apply i).comp (sourcePaths_measurable hB H))

omit [IsProbabilityMeasure μ] in
theorem heldTimes_independent (hB : BrownianFiltration μ ℱ B)
    (ν : ℝ≥0) (G : ℝ) (H : ℝ≥0) (start α : ℝ) (T : I → ℝ) :
    iIndepFun (heldTimes hB ν G H start α T) μ :=
  (A617Settling.sourcePaths_independent hB H).comp
    (fun i ↦ heldClock ν G H start α (T i))
    (fun i ↦ heldClock_measurable ν G H start α (T i))

omit [Finite I] in
theorem heldTimes_atom_null (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) {G : ℝ} (hG : 0 < G)
    (H : ℝ≥0) {start α : ℝ} (hs : 0 ≤ start) (ha : start < α)
    (T : I → ℝ) (i : I) (t : ℝ≥0∞) (ht : t ≤ H) :
    (μ.map (heldTimes hB ν G H start α T i)) {t} = 0 := by
  lift t to ℝ≥0 using ne_of_lt (lt_of_le_of_lt ht ENNReal.coe_lt_top)
  have htH : t ≤ H := ENNReal.coe_le_coe.mp ht
  let s : HorizonTime (H : ℝ) := ⟨t, t.coe_nonneg, htH⟩
  let hF := BrownianFiltration.singleton_natural (continuousSource_brownian hB i)
    (continuousSource_measurable hB i)
  have he : ∀ᵐ ω ∂μ, sourcePaths hF H ω () = sourcePaths hB H ω i := by
    filter_upwards [common_source_version hF] with ω hω
    ext u
    exact hω () u
  have hz := held_firstHit_atom hF hν hG H hs ha (T i) s
  rw [Measure.map_apply (heldTimes_measurable hB ν G H start α T i)
    (measurableSet_singleton _)]
  have hh : μ {ω | heldClock ν G H start α (T i) (sourcePaths hB H ω i) = t} =
      μ {ω | heldClock ν G H start α (T i) (sourcePaths hF H ω ()) = t} := by
    apply measure_congr
    filter_upwards [he] with ω hω
    rw [hω]
  exact hh.trans (by simpa only [heldClock, horizonClock, s, Real.toNNReal_coe] using hz)

/-- No finite simultaneous first arrivals for the original independent
held processes, including arbitrary common nonnegative subthreshold start.
The possible joint atom at infinity is deliberately retained. -/
theorem held_race_no_ties (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) {G : ℝ} (hG : 0 < G)
    (H : ℝ≥0) {start α : ℝ} (hs : 0 ≤ start) (ha : start < α) (T : I → ℝ) :
    ∀ᵐ ω ∂μ, ∀ i j, heldTimes hB ν G H start α T i ω ≤ H →
      heldTimes hB ν G H start α T i ω = heldTimes hB ν G H start α T j ω → i = j := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ _ _ ↦ hij
  · have hz := independent_finite_tie_null
      (heldTimes_measurable hB ν G H start α T i)
      (heldTimes_measurable hB ν G H start α T j)
      ((heldTimes_independent hB ν G H start α T).indepFun hij) H
      (heldTimes_atom_null hB hν hG H hs ha T j)
    have hn : ∀ᵐ ω ∂μ, ¬ (heldTimes hB ν G H start α T i ω ≤ H ∧
        heldTimes hB ν G H start α T i ω = heldTimes hB ν G H start α T j ω) :=
      ae_iff.mpr (by simpa only [not_not] using hz)
    filter_upwards [hn] with ω hω hh he
    exact (hω ⟨hh, he⟩).elim

omit [Finite I] in
/-- Any declared finite-label priority rule has the proved strict race
mass. This identifies the whole closed-deadline first-label event; it
does not condition on an arrival or discard an atom at infinity. -/
theorem held_priority_mass {n : ℕ} {B : Fin (n + 1) → ℝ≥0 → Ω → ℝ}
    (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) {G : ℝ} (hG : 0 < G)
    (H : ℝ≥0) {start α : ℝ} (hs : 0 ≤ start) (ha : start < α)
    (T : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (strict : Fin n → Bool) :
    μ.real (raceEvent (heldTimes hB ν G H start α T)
      (heldTimes hB ν G H start α T) i H strict) =
      heldRaceProbability hB ν G H start α T i := by
  apply congrArg ENNReal.toReal (measure_congr _)
  filter_upwards [held_race_no_ties hB hν hG H hs ha T] with ω hω
  apply propext
  constructor
  · rintro ⟨hi, hr⟩
    refine ⟨hi, fun j hji ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    have hk := hr k
    have hl : heldTimes hB ν G H start α T i ω ≤
        heldTimes hB ν G H start α T (i.succAbove k) ω := by
      cases he : strict k
      · simpa only [survivalSet, he, Bool.false_eq_true, ite_false, mem_Ici] using hk
      · exact (show heldTimes hB ν G H start α T i ω <
          heldTimes hB ν G H start α T (i.succAbove k) ω by
          simpa only [survivalSet, he, ite_true, mem_Ioi] using hk).le
    exact lt_of_le_of_ne hl (fun he ↦ (Fin.succAbove_ne i k) (hω _ _ hi he).symm)
  · rintro ⟨hi, hr⟩
    refine ⟨hi, fun k ↦ ?_⟩
    have hk := hr (i.succAbove k) (Fin.succAbove_ne i k)
    cases he : strict k
    · exact (show heldTimes hB ν G H start α T i ω ≤
        heldTimes hB ν G H start α T (i.succAbove k) ω from hk.le)
    · exact hk

end
end MindFormal.A699Shared
