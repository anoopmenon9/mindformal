import MindFormal.Run.A699Shared.ConstantNative
import MindFormal.Tools.A699Shared.MovingRace
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld GivenCompleteHistory
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The actual member's declared positive relaxation rate. -/
def nativeRate (a : A) : ℝ≥0 :=
  ⟨(E.observed.member a).activity.ν, (E.observed.member a).activity.ν_pos.le⟩

/-- Actual concept first-hit times read on the closed horizon. These use
the supplied complete native paths, including all writers and events. -/
def nativeConceptTimes {m : ℕ} (a : A) (concept : Fin (m + 1) → Fin (N a))
    (H : ℝ≥0) (α : ℝ) : Fin (m + 1) → Ω → ℝ≥0∞ :=
  fun j ω ↦ compactFirstHit H.coe_nonneg α (nativeActivityPath E a (concept j) H ω)

omit [Fintype J] in
theorem nativeConceptTimes_measurable {m : ℕ} (a : A)
    (concept : Fin (m + 1) → Fin (N a)) (H : ℝ≥0) (α : ℝ) (j : Fin (m + 1)) :
    Measurable (nativeConceptTimes E a concept H α j) :=
  (compactFirstHit_measurable H.coe_nonneg α).comp
    (nativeActivityPath_measurable E a (concept j) H)

/-- Target enclosure for the full native normalized pool, needed only
before the first concept arrives. No bound after that event is imposed. -/
def NativeRaceEnclosure {m : ℕ} (a : A) (concept : Fin (m + 1) → Fin (N a))
    (H : ℝ≥0) (α : ℝ) (lo hi : Fin (m + 1) → ℝ → ℝ) (good : Set Ω) : Prop :=
  ∀ ω ∈ good, ∀ t : HorizonTime (H : ℝ),
    (∀ j, ∀ s < t, nativeActivityPath E a (concept j) H ω s < α) → ∀ j,
      lo j t ≤ target E.observed a t.val.toNNReal ω (concept j) ∧
        target E.observed a t.val.toNNReal ω (concept j) ≤ hi j t

/-- Native assembly of the stopped moving-target comparison. Inputs are
primitive constant activity rows, the actual zero-only physical floor,
specified entering activities and a target enclosure. All scalar solutions
and their original Brownian drivers are constructed internally. -/
theorem native_race_prefix {m : ℕ} (a : A) (concept : Fin (m + 1) → Fin (N a))
    (r : Fin (m + 1) → J → ℝ)
    (hr : ∀ j q b, (E.observed.member a).amplitude q (.inr (.inl (concept j))) b = r j b)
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
        (start j) (constantDriver hB (r j) H ω))
      (fun j ↦ movingScalar H.coe_nonneg (nativeRate E a) (hi j) (hhi j)
        (start j) (constantDriver hB (r j) H ω)) := by
  have hd := ae_all_iff.mpr fun j ↦ native_constant_activity_dynamics E a (concept j)
    (r j) (hr j) H (hfloor j) (hupper j)
  filter_upwards [hd, hstart] with ω hx hs hgood
  have h0 (j) : nativeActivityPath E a (concept j) H ω ⟨0, le_rfl, H.coe_nonneg⟩ =
      start j := by
    simpa only [nativeActivityPath, ContinuousMap.coe_mk, Real.toNNReal_zero] using hs j
  have hc := movingScalar_race_prefix H α (nativeRate E a)
    (fun j ↦ nativeActivityPath E a (concept j) H ω)
    (fun j ↦ constantDriver hB (r j) H ω)
    (fun j s ↦ target E.observed a s.toNNReal ω (concept j)) lo hi hlo hhi hx
    (hb ω hgood)
  simpa only [h0] using hc

/-- G08 native comparison race, including moving deterministic targets,
closed deadline, time-zero atoms and arbitrary strict/weak tie conventions.
Takes the full supplied native experiment, primitive constant activity rows,
independence of those original innovations, specified initial activities,
and a priced complete target enclosure until first concept arrival. Provides
the native first-label probability between two constructed scalar Stieltjes
products with exactly one enclosure charge. Actual interacting concepts are
never assumed independent; other coordinate loadings remain unrestricted.
Sol consumers choose strict rivals from their fixed priority order, or choose
all weak for non-exclusive arrival. This theorem does not evaluate the
separate G10 Gaussian-integral passage representation. -/
theorem native_comparison_race {m : ℕ} (a : A) (concept : Fin (m + 1) → Fin (N a))
    (r : Fin (m + 1) → J → ℝ)
    (hr : ∀ j q b, (E.observed.member a).amplitude q (.inr (.inl (concept j))) b = r j b)
    (hfloor : ∀ j, (E.normal.range a).lower (.inr (.inl (concept j))) = some 0)
    (hupper : ∀ j, (E.normal.range a).upper (.inr (.inl (concept j))) = none)
    (H : ℝ≥0) (α : ℝ) (start : Fin (m + 1) → ℝ)
    (hstart : ∀ᵐ ω ∂μ, ∀ j, activity E.observed a 0 ω (concept j) = start j)
    (lo hi : Fin (m + 1) → ℝ → ℝ)
    (hlo : ∀ j, IntervalIntegrable (lo j) volume 0 H)
    (hhi : ∀ j, IntervalIntegrable (hi j) volume 0 H)
    (hind : iIndepFun (fun j ↦ constantDriver hB (r j) H) μ)
    (good : Set Ω) (hb : NativeRaceEnclosure E a concept H α lo hi good)
    (ε : ℝ) (hε : μ.real goodᶜ ≤ ε) (i : Fin (m + 1)) (strict : Fin m → Bool) :
    max 0 (movingRaceIntegral μ H (nativeRate E a) lo hi hlo hhi start α
      (fun j ↦ constantDriver hB (r j) H) i strict - ε) ≤
        μ.real (raceEvent (nativeConceptTimes E a concept H α)
          (nativeConceptTimes E a concept H α) i H strict) ∧
    μ.real (raceEvent (nativeConceptTimes E a concept H α)
      (nativeConceptTimes E a concept H α) i H strict) ≤
        min 1 (movingRaceIntegral μ H (nativeRate E a) hi lo hhi hlo start α
          (fun j ↦ constantDriver hB (r j) H) i strict + ε) := by
  have hc := native_race_prefix E a concept r hr hfloor hupper H α start hstart
    lo hi hlo hhi good hb
  have hp := prefix_race_probability μ H α
    (fun j ↦ nativeActivityPath E a (concept j) H)
    (fun j ω ↦ movingScalar H.coe_nonneg (nativeRate E a) (lo j) (hlo j)
      (start j) (constantDriver hB (r j) H ω))
    (fun j ω ↦ movingScalar H.coe_nonneg (nativeRate E a) (hi j) (hhi j)
      (start j) (constantDriver hB (r j) H ω)) good ε hε hc i strict
  have hl := independent_moving_race_mass μ H (nativeRate E a) lo hi hlo hhi start α
    (fun j ↦ constantDriver hB (r j) H) (fun j ↦ constantDriver_measurable hB (r j) H)
    hind i strict
  have hu := independent_moving_race_mass μ H (nativeRate E a) hi lo hhi hlo start α
    (fun j ↦ constantDriver hB (r j) H) (fun j ↦ constantDriver_measurable hB (r j) H)
    hind i strict
  simp only [movingFirstHit] at hl hu
  dsimp only at hp
  rw [hl, hu] at hp
  exact hp

/-- Dependence-free native split-time bound. The native enclosure is the
same as in the independent race theorem, but no independence is required.
Every split time in the closed horizon gives a lower bound; taking the
supremum of these numbers preserves the bound. -/
theorem native_comparison_split {m : ℕ} (a : A) (concept : Fin (m + 1) → Fin (N a))
    (r : Fin (m + 1) → J → ℝ)
    (hr : ∀ j q b, (E.observed.member a).amplitude q (.inr (.inl (concept j))) b = r j b)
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
      (start i) α (constantDriver hB (r i) H ω) ≤ z} -
      ∑ j : Fin m, μ.real {ω | movingFirstHit H.coe_nonneg (nativeRate E a)
        (hi (i.succAbove j)) (hhi (i.succAbove j)) (start (i.succAbove j)) α
        (constantDriver hB (r (i.succAbove j)) H ω) ≤ z} - ε) ≤
          μ.real (raceEvent (nativeConceptTimes E a concept H α)
            (nativeConceptTimes E a concept H α) i H strict) ∧
    μ.real (raceEvent (nativeConceptTimes E a concept H α)
      (nativeConceptTimes E a concept H α) i H strict) ≤
        min 1 (μ.real {ω | movingFirstHit H.coe_nonneg (nativeRate E a) (hi i) (hhi i)
          (start i) α (constantDriver hB (r i) H ω) ≤ H} + ε) := by
  have hc := native_race_prefix E a concept r hr hfloor hupper H α start hstart
    lo hi hlo hhi good hb
  refine ⟨?_, ?_⟩
  · exact prefix_split_probability μ H α
      (fun j ↦ nativeActivityPath E a (concept j) H)
      (fun j ω ↦ movingScalar H.coe_nonneg (nativeRate E a) (lo j) (hlo j)
        (start j) (constantDriver hB (r j) H ω))
      (fun j ω ↦ movingScalar H.coe_nonneg (nativeRate E a) (hi j) (hhi j)
        (start j) (constantDriver hB (r j) H ω)) good ε hε hc i strict z hz
  · exact prefix_first_upper_probability μ H α
      (fun j ↦ nativeActivityPath E a (concept j) H)
      (fun j ω ↦ movingScalar H.coe_nonneg (nativeRate E a) (lo j) (hlo j)
        (start j) (constantDriver hB (r j) H ω))
      (fun j ω ↦ movingScalar H.coe_nonneg (nativeRate E a) (hi j) (hhi j)
        (start j) (constantDriver hB (r j) H ω)) good ε hε hc i strict

end
end MindFormal.A699Shared
