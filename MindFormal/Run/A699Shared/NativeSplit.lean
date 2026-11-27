import MindFormal.Run.A699Shared.AdaptedNative
import MindFormal.Run.A699Shared.NativeRace
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The constructed scalar comparisons for arbitrary adapted native
loading satisfy stopped path order until the first actual concept arrives.
Only the complete target enclosure is required on the priced event. -/
theorem native_adapted_race_prefix {m : ℕ} (a : A) (concept : Fin (m + 1) → Fin (N a))
    (hfloor : ∀ j, (E.normal.range a).lower (.inr (.inl (concept j))) = some 0)
    (hupper : ∀ j, (E.normal.range a).upper (.inr (.inl (concept j))) = none)
    (H : ℝ≥0) (α : ℝ) (start : Fin (m + 1) → ℝ)
    (hstart : ∀ᵐ ω ∂μ, ∀ j, activity E.observed a 0 ω (concept j) = start j)
    (lo hi : Fin (m + 1) → ℝ → ℝ)
    (hlo : ∀ j, IntervalIntegrable (lo j) volume 0 H)
    (hhi : ∀ j, IntervalIntegrable (hi j) volume 0 H)
    (good : Set Ω) (hb : NativeRaceEnclosure E a concept H α lo hi good) :
    ∀ᵐ ω ∂μ, ω ∈ good → RacePrefixComparison H α
      (fun j ↦ nativeActivityPath E a (concept j) H ω)
      (fun j ↦ movingScalar H.coe_nonneg (nativeRate E a) (lo j) (hlo j)
        (start j) (nativeDriver E a (.inr (.inl (concept j))) H ω))
      (fun j ↦ movingScalar H.coe_nonneg (nativeRate E a) (hi j) (hhi j)
        (start j) (nativeDriver E a (.inr (.inl (concept j))) H ω)) := by
  have hd := ae_all_iff.mpr fun j ↦ native_adapted_activity_dynamics E a (concept j)
    H (hfloor j) (hupper j)
  filter_upwards [hd, hstart] with ω hx hs hgood
  have h0 (j) : nativeActivityPath E a (concept j) H ω ⟨0, le_rfl, H.coe_nonneg⟩ =
      start j := by
    simpa only [nativeActivityPath, ContinuousMap.coe_mk, Real.toNNReal_zero] using hs j
  have hc := movingScalar_race_prefix H α (nativeRate E a)
    (fun j ↦ nativeActivityPath E a (concept j) H ω)
    (fun j ↦ nativeDriver E a (.inr (.inl (concept j))) H ω)
    (fun j s ↦ target E.observed a s.toNNReal ω (concept j)) lo hi hlo hhi hx
    (hb ω hgood)
  simpa only [h0] using hc

/-- G08's dependence-free split-time lower bound and own-hit upper bound
for the supplied complete native experiment. The scalar comparison copies
the actual original stochastic integral, including adapted state-dependent
loadings and their dependence on all writers. Every displayed probability
is of a constructed measurable first-hit event. No independent innovation,
constant norm or Gaussian law is presumed. Sol consumers may insert their
verified scalar marginal bounds and optimize over the split time. -/
theorem native_adapted_comparison_split {m : ℕ} (a : A)
    (concept : Fin (m + 1) → Fin (N a))
    (hfloor : ∀ j, (E.normal.range a).lower (.inr (.inl (concept j))) = some 0)
    (hupper : ∀ j, (E.normal.range a).upper (.inr (.inl (concept j))) = none)
    (H : ℝ≥0) (α : ℝ) (start : Fin (m + 1) → ℝ)
    (hstart : ∀ᵐ ω ∂μ, ∀ j, activity E.observed a 0 ω (concept j) = start j)
    (lo hi : Fin (m + 1) → ℝ → ℝ)
    (hlo : ∀ j, IntervalIntegrable (lo j) volume 0 H)
    (hhi : ∀ j, IntervalIntegrable (hi j) volume 0 H)
    (good : Set Ω) (hb : NativeRaceEnclosure E a concept H α lo hi good)
    (ε : ℝ) (hε : μ.real goodᶜ ≤ ε) (i : Fin (m + 1)) (strict : Fin m → Bool)
    (z : ℝ≥0∞) (hz : z ≤ H) :
    max 0 (μ.real {ω | movingFirstHit H.coe_nonneg (nativeRate E a) (lo i) (hlo i)
      (start i) α (nativeDriver E a (.inr (.inl (concept i))) H ω) ≤ z} -
      ∑ j : Fin m, μ.real {ω | movingFirstHit H.coe_nonneg (nativeRate E a)
        (hi (i.succAbove j)) (hhi (i.succAbove j)) (start (i.succAbove j)) α
        (nativeDriver E a (.inr (.inl (concept (i.succAbove j)))) H ω) ≤ z} - ε) ≤
          μ.real (raceEvent (nativeConceptTimes E a concept H α)
            (nativeConceptTimes E a concept H α) i H strict) ∧
    μ.real (raceEvent (nativeConceptTimes E a concept H α)
      (nativeConceptTimes E a concept H α) i H strict) ≤
        min 1 (μ.real {ω | movingFirstHit H.coe_nonneg (nativeRate E a) (hi i) (hhi i)
          (start i) α (nativeDriver E a (.inr (.inl (concept i))) H ω) ≤ H} + ε) := by
  have hc := native_adapted_race_prefix E a concept hfloor hupper H α start hstart
    lo hi hlo hhi good hb
  refine ⟨?_, ?_⟩
  · exact prefix_split_probability μ H α
      (fun j ↦ nativeActivityPath E a (concept j) H)
      (fun j ω ↦ movingScalar H.coe_nonneg (nativeRate E a) (lo j) (hlo j)
        (start j) (nativeDriver E a (.inr (.inl (concept j))) H ω))
      (fun j ω ↦ movingScalar H.coe_nonneg (nativeRate E a) (hi j) (hhi j)
        (start j) (nativeDriver E a (.inr (.inl (concept j))) H ω)) good ε hε hc i strict z hz
  · exact prefix_first_upper_probability μ H α
      (fun j ↦ nativeActivityPath E a (concept j) H)
      (fun j ω ↦ movingScalar H.coe_nonneg (nativeRate E a) (lo j) (hlo j)
        (start j) (nativeDriver E a (.inr (.inl (concept j))) H ω))
      (fun j ω ↦ movingScalar H.coe_nonneg (nativeRate E a) (hi j) (hhi j)
        (start j) (nativeDriver E a (.inr (.inl (concept j))) H ω)) good ε hε hc i strict

end
end MindFormal.A699Shared
