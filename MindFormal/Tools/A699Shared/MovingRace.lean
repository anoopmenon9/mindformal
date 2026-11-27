import MindFormal.Tools.A699Shared.MovingScalar
import Mathlib.MeasureTheory.Measure.Real
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The scalar passage distribution is the pushforward of the constructed
moving-target reflected solution, with no-act mass retained at infinity. -/
def movingPassageLaw (H : ℝ≥0) (ν : ℝ≥0) (target : ℝ → ℝ)
    (ht : IntervalIntegrable target volume 0 H) (start α : ℝ)
    (w : Ω → C(HorizonTime (H : ℝ), ℝ)) : Measure ℝ≥0∞ :=
  μ.map (fun ω ↦ movingFirstHit H.coe_nonneg ν target ht start α (w ω))

/-- Closed-interval Stieltjes product for one candidate's target and all
rivals' targets. The candidate and rival choices can differ: slow/fast
gives the lower comparison, and fast/slow the upper comparison. -/
def movingRaceIntegral {n : ℕ} (H : ℝ≥0) (ν : ℝ≥0)
    (own rival : Fin (n + 1) → ℝ → ℝ)
    (ho : ∀ j, IntervalIntegrable (own j) volume 0 H)
    (hr : ∀ j, IntervalIntegrable (rival j) volume 0 H)
    (start : Fin (n + 1) → ℝ) (α : ℝ)
    (w : Fin (n + 1) → Ω → C(HorizonTime (H : ℝ), ℝ))
    (i : Fin (n + 1)) (strict : Fin n → Bool) : ℝ :=
  (∫⁻ t in Iic (H : ℝ≥0∞), ∏ j : Fin n,
    movingPassageLaw μ H ν (rival (i.succAbove j)) (hr (i.succAbove j))
      (start (i.succAbove j)) α (w (i.succAbove j)) (survivalSet (strict j) t)
    ∂movingPassageLaw μ H ν (own i) (ho i) (start i) α (w i)).toReal

/-- Independent original continuous innovations give the exact mixed
moving-target race product. Independence is applied coordinate by coordinate
to the proved measurable solver, including the initial atom and no-act mass. -/
theorem independent_moving_race_mass {n : ℕ} (H : ℝ≥0) (ν : ℝ≥0)
    (own rival : Fin (n + 1) → ℝ → ℝ)
    (ho : ∀ j, IntervalIntegrable (own j) volume 0 H)
    (hr : ∀ j, IntervalIntegrable (rival j) volume 0 H)
    (start : Fin (n + 1) → ℝ) (α : ℝ)
    (w : Fin (n + 1) → Ω → C(HorizonTime (H : ℝ), ℝ))
    (hw : ∀ j, Measurable (w j)) (hi : iIndepFun w μ)
    (i : Fin (n + 1)) (strict : Fin n → Bool) :
    μ.real (raceEvent
      (fun j ω ↦ movingFirstHit H.coe_nonneg ν (own j) (ho j) (start j) α (w j ω))
      (fun j ω ↦ movingFirstHit H.coe_nonneg ν (rival j) (hr j) (start j) α (w j ω))
      i H strict) = movingRaceIntegral μ H ν own rival ho hr start α w i strict := by
  classical
  let f := fun j ↦ if j = i then movingFirstHit H.coe_nonneg ν (own j) (ho j) (start j) α
    else movingFirstHit H.coe_nonneg ν (rival j) (hr j) (start j) α
  have hf (j) : Measurable (f j) := by
    dsimp only [f]
    split_ifs <;> exact movingFirstHit_measurable _ _ _ _ _ _
  have hh := independent_race_mass (fun j ω ↦ f j (w j ω))
    (fun j ↦ (hf j).comp (hw j)) (hi.comp f hf) i H strict
  have hj (j : Fin n) : i.succAbove j ≠ i := Fin.succAbove_ne i j
  simpa only [raceEvent, movingRaceIntegral, movingPassageLaw, f,
    ite_eq_left rfl, ite_eq_right (hj _), Measure.real] using congrArg ENNReal.toReal hh

/-- A comparison valid on a common enclosure event pays only that event's
failure mass. Almost-sure native equations may be used without choosing a
measurable set of all their pathwise witnesses. No independence from the
enclosure event is required. -/
theorem prefix_race_probability {n : ℕ} (H : ℝ≥0) (α : ℝ)
    (x lo hi : Fin (n + 1) → Ω → C(HorizonTime (H : ℝ), ℝ))
    (good : Set Ω) (ε : ℝ) (hε : μ.real goodᶜ ≤ ε)
    (hc : ∀ᵐ ω ∂μ, ω ∈ good → RacePrefixComparison H α
      (fun j ↦ x j ω) (fun j ↦ lo j ω) (fun j ↦ hi j ω))
    (i : Fin (n + 1)) (strict : Fin n → Bool) :
    let tx := fun j ω ↦ compactFirstHit H.coe_nonneg α (x j ω)
    let tl := fun j ω ↦ compactFirstHit H.coe_nonneg α (lo j ω)
    let th := fun j ω ↦ compactFirstHit H.coe_nonneg α (hi j ω)
    max 0 (μ.real (raceEvent tl th i H strict) - ε) ≤
      μ.real (raceEvent tx tx i H strict) ∧
    μ.real (raceEvent tx tx i H strict) ≤
      min 1 (μ.real (raceEvent th tl i H strict) + ε) := by
  dsimp only
  let actual := raceEvent (fun j ω ↦ compactFirstHit H.coe_nonneg α (x j ω))
    (fun j ω ↦ compactFirstHit H.coe_nonneg α (x j ω)) i H strict
  let lower := raceEvent (fun j ω ↦ compactFirstHit H.coe_nonneg α (lo j ω))
    (fun j ω ↦ compactFirstHit H.coe_nonneg α (hi j ω)) i H strict
  let upper := raceEvent (fun j ω ↦ compactFirstHit H.coe_nonneg α (hi j ω))
    (fun j ω ↦ compactFirstHit H.coe_nonneg α (lo j ω)) i H strict
  have hl : lower ≤ᵐ[μ] actual ∪ goodᶜ := by
    filter_upwards [hc] with ω hc hl
    by_cases hgood : ω ∈ good
    · exact Or.inl ((prefix_race_sandwich H α _ _ _ (hc hgood) i strict).1 hl)
    · exact Or.inr hgood
  have hu : actual ≤ᵐ[μ] upper ∪ goodᶜ := by
    filter_upwards [hc] with ω hc hu
    by_cases hgood : ω ∈ good
    · exact Or.inl ((prefix_race_sandwich H α _ _ _ (hc hgood) i strict).2 hu)
    · exact Or.inr hgood
  have hlr : μ.real lower ≤ μ.real actual + ε :=
    ((ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hl)).trans
      (measureReal_union_le _ _)).trans (add_le_add le_rfl hε)
  have hur : μ.real actual ≤ μ.real upper + ε :=
    ((ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hu)).trans
      (measureReal_union_le _ _)).trans (add_le_add le_rfl hε)
  exact ⟨max_le measureReal_nonneg (by linarith), le_min measureReal_le_one hur⟩

/-- The split-time first-label lower bound uses only marginal passage
probabilities and a union bound. It holds for every strict/weak convention
and for arbitrary dependence among the innovations. -/
theorem prefix_split_probability {n : ℕ} (H : ℝ≥0) (α : ℝ)
    (x lo hi : Fin (n + 1) → Ω → C(HorizonTime (H : ℝ), ℝ))
    (good : Set Ω) (ε : ℝ) (hε : μ.real goodᶜ ≤ ε)
    (hc : ∀ᵐ ω ∂μ, ω ∈ good → RacePrefixComparison H α
      (fun j ↦ x j ω) (fun j ↦ lo j ω) (fun j ↦ hi j ω))
    (i : Fin (n + 1)) (strict : Fin n → Bool) (z : ℝ≥0∞) (hz : z ≤ H) :
    let tx := fun j ω ↦ compactFirstHit H.coe_nonneg α (x j ω)
    let tl := fun j ω ↦ compactFirstHit H.coe_nonneg α (lo j ω)
    let th := fun j ω ↦ compactFirstHit H.coe_nonneg α (hi j ω)
    max 0 (μ.real {ω | tl i ω ≤ z} -
      ∑ j : Fin n, μ.real {ω | th (i.succAbove j) ω ≤ z} - ε) ≤
        μ.real (raceEvent tx tx i H strict) := by
  dsimp only
  let tx := fun j ω ↦ compactFirstHit H.coe_nonneg α (x j ω)
  let tl := fun j ω ↦ compactFirstHit H.coe_nonneg α (lo j ω)
  let th := fun j ω ↦ compactFirstHit H.coe_nonneg α (hi j ω)
  let actual := raceEvent tx tx i H strict
  let early := fun j : Fin n ↦ {ω | th (i.succAbove j) ω ≤ z}
  have hs : {ω | tl i ω ≤ z} ≤ᵐ[μ] actual ∪ ((⋃ j, early j) ∪ goodᶜ) := by
    filter_upwards [hc] with ω hp hh
    by_cases hg : ω ∈ good
    · by_cases he : ω ∈ ⋃ j, early j
      · exact Or.inr (Or.inl he)
      · left
        apply (prefix_race_sandwich H α _ _ _ (hp hg) i strict).1
        refine ⟨hh.trans hz, fun j ↦ ?_⟩
        have hj : z < th (i.succAbove j) ω := by
          apply lt_of_not_ge
          intro hh'
          exact he (mem_iUnion.mpr ⟨j, hh'⟩)
        cases strict j
        · exact (hh.trans_lt hj).le
        · exact hh.trans_lt hj
    · exact Or.inr (Or.inr hg)
  have he : μ.real (⋃ j, early j) ≤ ∑ j : Fin n, μ.real (early j) := by
    simpa only [Finset.mem_univ, iUnion_true] using
      (measureReal_biUnion_finset_le (μ := μ) Finset.univ early)
  have hbad : μ.real ((⋃ j, early j) ∪ goodᶜ) ≤
      (∑ j : Fin n, μ.real (early j)) + ε :=
    (measureReal_union_le _ _).trans (add_le_add he hε)
  have hp : μ.real {ω | tl i ω ≤ z} ≤ μ.real actual +
      ((∑ j : Fin n, μ.real (early j)) + ε) :=
    ((ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hs)).trans
      (measureReal_union_le _ _)).trans (add_le_add le_rfl hbad)
  apply max_le measureReal_nonneg
  linarith

/-- For arbitrary dependence, winning is bounded above by the fast own
comparison hitting by the deadline, plus the same enclosure failure. -/
theorem prefix_first_upper_probability {n : ℕ} (H : ℝ≥0) (α : ℝ)
    (x lo hi : Fin (n + 1) → Ω → C(HorizonTime (H : ℝ), ℝ))
    (good : Set Ω) (ε : ℝ) (hε : μ.real goodᶜ ≤ ε)
    (hc : ∀ᵐ ω ∂μ, ω ∈ good → RacePrefixComparison H α
      (fun j ↦ x j ω) (fun j ↦ lo j ω) (fun j ↦ hi j ω))
    (i : Fin (n + 1)) (strict : Fin n → Bool) :
    μ.real (raceEvent (fun j ω ↦ compactFirstHit H.coe_nonneg α (x j ω))
      (fun j ω ↦ compactFirstHit H.coe_nonneg α (x j ω)) i H strict) ≤
        min 1 (μ.real {ω | compactFirstHit H.coe_nonneg α (hi i ω) ≤ H} + ε) := by
  have hu := (prefix_race_probability μ H α x lo hi good ε hε hc i strict).2
  apply hu.trans
  apply min_le_min le_rfl
  apply add_le_add _ le_rfl
  exact measureReal_mono (fun _ h ↦ h.1)

end
end MindFormal.A699Shared
