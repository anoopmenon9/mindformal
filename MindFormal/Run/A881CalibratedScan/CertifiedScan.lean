import MindFormal.Run.A881CalibratedScan.Comparison

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A881CalibratedScan
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionBounds CompanionAttention
open CountableScopeRepair
open scoped NNReal ENNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

namespace PoolReadCalibration
variable {E} {a : A} {i : Fin (N a)} {H : ℝ≥0} (C : PoolReadCalibration E a i H)

def ReadClaim : Prop :=
  ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ C.enclosure ∧
    1 - C.price ≤ μ.real good ∧ ∀ ω ∈ good, C.Read ω

def ScanClaim (σ z d sizes : ℝ) : Prop :=
  let K := scanTarget σ z d (E.observed.member a).activity.g sizes
  ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ C.enclosure ∧
    1 - C.price ≤ μ.real good ∧ ∀ ω ∈ good,
      (∀ c (t : ℝ≥0), t ≤ H →
        |CompleteProjection.coordinateInnovation E a c t ω| < C.allowance c) ∧
      AwarenessRead E a i H K (mindActivity C.star i) C.activityError ω ∧
      FocusRead E a i H K (mindActivity C.star i) (C.activityError + C.eY) ω

/-- First native consumer of the full self-pool representation. Its target
is exactly the R17/R18 target, not an independent useful-memory pool. -/
theorem native_scan (floor : A674GeneralNoise.FloorOnly E) (σ z d sizes : ℝ)
    (hz : C.nominal i = z)
    (hother : (E.observed.member a).activity.σ + ∑ j ∈ Finset.univ.erase i, C.nominal j =
      σ + (sizes - 1) * d) : C.ScanClaim σ z d sizes := by
  have ht := C.target_representation σ z d sizes hz hother
  obtain ⟨good, hm, hs, hp, hg⟩ := C.native_read (floor.activity _ _) (floor.upper _ _)
  rw [ht] at hg
  exact ⟨good, hm, hs, hp, hg⟩

def focusBar (_C : PoolReadCalibration E a i H) : ℝ :=
  max (E.observed.member a).reads.awarenessBar (E.observed.member a).reads.attentionBar
def focusError : ℝ := C.activityError + C.eY
def firstLower : ℝ := referenceLatency (E.observed.member a).activity.ν C.target
  (mindActivity C.star i) (C.focusBar - C.focusError)
def firstUpper : ℝ := referenceLatency (E.observed.member a).activity.ν C.target
  (mindActivity C.star i) (C.focusBar + C.focusError)

end PoolReadCalibration

/-- The source's finite root/clock margins, evaluated after *all* state,
pool, innovation and score errors are paid. These are calibration
inequalities; no selected time or successful clock record is assumed. -/
structure FocusSeparation {a₁ a₂ : A} {i₁ : Fin (N a₁)} {i₂ : Fin (N a₂)} {H : ℝ≥0}
    (C₁ : PoolReadCalibration E a₁ i₁ H) (C₂ : PoolReadCalibration E a₂ i₂ H) : Prop where
  entry₁ : mindActivity C₁.star i₁ < C₁.focusBar - C₁.focusError
  entry₂ : mindActivity C₂.star i₂ < C₂.focusBar - C₂.focusError
  clearance₁ : C₁.focusBar + C₁.focusError < C₁.target
  clearance₂ : C₂.focusBar + C₂.focusError < C₂.target
  horizon₁ : C₁.firstUpper ≤ H
  horizon₂ : C₂.firstUpper ≤ H
  separated : C₁.firstUpper < C₂.firstLower

def OrderedClaim {a₁ a₂ : A} {i₁ : Fin (N a₁)} {i₂ : Fin (N a₂)} {H : ℝ≥0}
    (C₁ : PoolReadCalibration E a₁ i₁ H) (C₂ : PoolReadCalibration E a₂ i₂ H) : Prop :=
  ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ C₁.enclosure ∩ C₂.enclosure ∧
    1 - min 1 (C₁.price + C₂.price) ≤ μ.real good ∧ ∀ ω ∈ good,
      C₁.Read ω ∧ C₂.Read ω ∧ ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧
        ((nativeClock E a₁ H ω true).search 0).event = some (t₁, i₁) ∧
        ((nativeClock E a₂ H ω true).search 0).event = some (t₂, i₂)

/-- First native consumer of the priced pair. Strict noisy slowdown is
claimed only with separation of the two finite-error root intervals. -/
theorem native_ordered_reads (floor : A674GeneralNoise.FloorOnly E)
    {a₁ a₂ : A} {i₁ : Fin (N a₁)} {i₂ : Fin (N a₂)} {H : ℝ≥0}
    (C₁ : PoolReadCalibration E a₁ i₁ H) (C₂ : PoolReadCalibration E a₂ i₂ H)
    (S : FocusSeparation E C₁ C₂) : OrderedClaim E C₁ C₂ := by
  obtain ⟨good, hm, hs, hp, hg⟩ := native_pair_read E floor _ _ _ _ _ C₁ C₂
  refine ⟨good, hm, hs, hp, fun ω hω ↦ ?_⟩
  have h := hg ω hω
  exact ⟨h.1, h.2, focus_read_order E _ _ _ _ _ _ _ _ _ _ _ ω h.1.2.2 h.2.2.2
    S.entry₁ S.entry₂ S.clearance₁ S.clearance₂ S.horizon₁ S.horizon₂ S.separated⟩

/-- Full native calibration/payment contract shared by 11.9.3 and 11.9.5.
Both measurements are literal reads on the continuing admitted experiment;
the V clock and causal world continue inside every raw input/writer bound.
An overt report needs its own fixed V latency and winner certificate. -/
structure NativeReadLaws : Prop where
  full_pool_read : ∀ (a : A) (i : Fin (N a)) (H : ℝ≥0)
    (C : PoolReadCalibration E a i H), C.ReadClaim
  represented_read : ∀ (a : A) (i : Fin (N a)) (H : ℝ≥0)
    (C : PoolReadCalibration E a i H) (σ z d sizes : ℝ),
    C.nominal i = z →
    (E.observed.member a).activity.σ + ∑ j ∈ Finset.univ.erase i, C.nominal j =
      σ + (sizes - 1) * d → C.ScanClaim σ z d sizes
  ordered_reads : ∀ (a₁ a₂ : A) (i₁ : Fin (N a₁)) (i₂ : Fin (N a₂)) (H : ℝ≥0)
    (C₁ : PoolReadCalibration E a₁ i₁ H) (C₂ : PoolReadCalibration E a₂ i₂ H),
      FocusSeparation E C₁ C₂ → OrderedClaim E C₁ C₂

theorem calibrated_native_laws (floor : A674GeneralNoise.FloorOnly E) : NativeReadLaws E where
  full_pool_read := fun _ _ _ C ↦ C.native_read (floor.activity _ _) (floor.upper _ _)
  represented_read := fun _ _ _ C σ z d sizes ↦ C.native_scan floor σ z d sizes
  ordered_reads := fun _ _ _ _ _ C₁ C₂ ↦ native_ordered_reads E floor C₁ C₂

end
end MindFormal.A881CalibratedScan
