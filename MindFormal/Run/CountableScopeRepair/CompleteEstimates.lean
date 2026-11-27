import MindFormal.Run.CountableScopeRepair.CompleteProjection
import MindFormal.Run.CountableScopeRepair.WindowEstimates
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.CountableScopeRepair.CompleteProjection
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter ItoFiltration GroupsWorld
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def stoppedInnovation (a : A)
    (b : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
    (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  innovation E a b (stopTime (τ ω) t) ω

def stoppedLoading (a : A)
    (b : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
    (τ : Ω → WithTop ℝ≥0) (z : ℝ≥0 × Ω) (j : J) : ℝ :=
  (stopSet τ).indicator (fun z ↦ loading E a b z j) z

def stoppedBracket (a : A)
    (b : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
    (H : ℝ≥0) (τ : Ω → WithTop ℝ≥0) : Ω → ℝ≥0∞ :=
  OriginalWindows.bracket H (stoppedLoading E a b τ)

/-- The complete countable-source bracket of the actual stopped projection. -/
theorem stopped_bracket (a : A)
    (b : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
    (H : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ) :
    TendstoInMeasure μ (BrownianFiltration.quadraticSum (stoppedInnovation E a b τ) H)
      atTop (fun ω ↦ (stoppedBracket E a b H τ ω).toReal) :=
  OriginalWindows.quadraticSum_bracket (fun k ↦ (window E a b H k).stop τ hτ)
    (window_covers E a b H)

/-- A combined-loading price on the original filtration, before any
conditioning on a successful enclosure. Zero bracket has exactly zero price. -/
theorem stopped_tail (a : A)
    (b : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
    (H : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    {allowance cap : ℝ} (hcap : 0 ≤ cap) (ha : 0 < allowance) :
    μ.real {ω | (∃ t ≤ H, allowance ≤ |stoppedInnovation E a b τ t ω|) ∧
      stoppedBracket E a b H τ ω ≤ ENNReal.ofReal cap} ≤ rowPrice allowance cap :=
  OriginalWindows.tail_le (fun k ↦ (window E a b H k).stop τ hτ)
    (window_covers E a b H) hcap ha

/-- The enclosure bill is paid once for any finite battery, which may
include several members and arbitrary fixed correlated coordinate projections. -/
theorem finite_stopped_battery {K : Type*} [Fintype K]
    (member : K → A)
    (b : (k : K) → CoordinateIndex (Fin (N (member k))) (n (member k))
      (V (member k)) (Λ (member k)) → ℝ)
    (H : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    (allowance cap : K → ℝ) (hcap : ∀ k, 0 ≤ cap k) (ha : ∀ k, 0 < allowance k)
    (enclosure : Set Ω) (hm : MeasurableSet enclosure) {ε : ℝ}
    (he : 1 - ε ≤ μ.real enclosure) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      1 - min 1 (ε + ∑ k, rowPrice (allowance k) (cap k)) ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ k, stoppedBracket E (member k) (b k) H τ ω ≤ ENNReal.ofReal (cap k) →
        ∀ t ≤ H, |stoppedInnovation E (member k) (b k) τ t ω| < allowance k := by
  obtain ⟨good, hgm, hge, hg, hmass⟩ := finite_certificate_event μ enclosure hm he
    (fun k ↦ {ω | (∃ t ≤ H, allowance k ≤ |stoppedInnovation E (member k) (b k) τ t ω|) ∧
      stoppedBracket E (member k) (b k) H τ ω ≤ ENNReal.ofReal (cap k)})
    (fun k ↦ rowPrice (allowance k) (cap k))
    (fun k ↦ stopped_tail E (member k) (b k) H τ hτ (hcap k) (ha k))
    (Q := fun _ ↦ True) (Filter.Eventually.of_forall fun _ ↦ trivial)
  refine ⟨good, hgm, hge, hmass, ?_⟩
  intro ω hω k hc t ht
  by_contra hn
  exact (hg ω hω).2 k ⟨⟨t, ht, le_of_not_gt hn⟩, hc⟩

end
end MindFormal.CountableScopeRepair.CompleteProjection
