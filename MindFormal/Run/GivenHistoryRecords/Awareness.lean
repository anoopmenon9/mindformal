import MindFormal.Run.GivenCompleteHistory.Read
import MindFormal.Tools.ContinuousLevelHit
import Mathlib.MeasureTheory.Function.ContinuousMapDense
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.GivenHistoryRecords
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
open scoped NNReal ENNReal
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

def arrival (r : ObservedContinuation μ ℱ A N n V Λ J) (a : A)
    (i : Fin (N a)) (α : ℝ) : Ω → ℝ≥0∞ :=
  levelHit (fun t ω ↦ GivenCompleteHistory.activity r a t ω i) α

theorem arrival_le_iff (r : ObservedContinuation μ ℱ A N n V Λ J) (a : A)
    (i : Fin (N a)) (α : ℝ) (ω : Ω) (H : ℝ≥0) :
    arrival r a i α ω ≤ H ↔ ∃ t ∈ Icc 0 (H : ℝ),
      α ≤ mindActivity (GivenCompleteHistory.state r a ω t) i := by
  change levelHit (fun t ω ↦ GivenCompleteHistory.activity r a t ω i) α ω ≤
    (H : WithTop ℝ≥0) ↔ _
  rw [levelHit_le_iff (X := fun t ω ↦ GivenCompleteHistory.activity r a t ω i)
    (ω := ω) (GivenCompleteHistory.activity_continuous r a ω i)]
  constructor
  · rintro ⟨t,ht,h⟩
    exact ⟨t,⟨t.property,ht⟩,by simpa [GivenCompleteHistory.state,
      GivenCompleteHistory.activity] using h⟩
  · rintro ⟨t,ht,h⟩
    refine ⟨⟨t,ht.1⟩,ht.2,?_⟩
    change α ≤ mindActivity (r.path a ⟨t,ht.1⟩ ω) i
    have he : (⟨t,ht.1⟩ : ℝ≥0) = t.toNNReal := by
      apply Subtype.ext
      exact (Real.coe_toNNReal t ht.1).symm
    rw [he]
    exact h

theorem measurable_arrival (r : ObservedContinuation μ ℱ A N n V Λ J) (a : A)
    (i : Fin (N a)) (α : ℝ) : Measurable (arrival r a i α) :=
  (isStoppingTime_levelHit (GivenCompleteHistory.activity_adapted r a i)
    (fun ω ↦ GivenCompleteHistory.activity_continuous r a ω i) α).measurable'

def compactActivity (r : ObservedContinuation μ ℱ A N n V Λ J) (a : A)
    (i : Fin (N a)) (H0 H1 : ℝ) (ω : Ω) : C(Icc H0 H1,ℝ) :=
  ⟨fun t ↦ mindActivity (GivenCompleteHistory.state r a ω t) i,
    (continuous_apply _).comp (((r.continuous a ω).comp continuous_real_toNNReal).comp
      continuous_subtype_val)⟩

theorem measurable_compactActivity (r : ObservedContinuation μ ℱ A N n V Λ J) (a : A)
    (i : Fin (N a)) (H0 H1 : ℝ) : Measurable (compactActivity r a i H0 H1) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ((GivenCompleteHistory.activity_adapted r a i t.val.toNNReal).mono
    (ℱ.le _)).measurable

theorem measurableSet_holding (r : ObservedContinuation μ ℱ A N n V Λ J) (a : A)
    (i : Fin (N a)) (α H0 H1 : ℝ) :
    MeasurableSet {ω | ∀ t ∈ Icc H0 H1,
      α ≤ mindActivity (GivenCompleteHistory.state r a ω t) i} := by
  have hclosed : IsClosed {f : C(Icc H0 H1,ℝ) | ∀ t, α ≤ f t} := by
    rw [show {f : C(Icc H0 H1,ℝ) | ∀ t, α ≤ f t} =
      ⋂ t, {f | α ≤ f t} by ext; simp]
    exact isClosed_iInter fun t ↦ isClosed_le continuous_const (by fun_prop)
  convert hclosed.measurableSet.preimage (measurable_compactActivity r a i H0 H1) using 1
  ext ω
  change (∀ t ∈ Icc H0 H1,
    α ≤ mindActivity (GivenCompleteHistory.state r a ω t) i) ↔
      ∀ t : Icc H0 H1, α ≤ mindActivity (GivenCompleteHistory.state r a ω t) i
  exact ⟨fun h t ↦ h t t.property, fun h t ht ↦ h ⟨t,ht⟩⟩
end
end MindFormal.GivenHistoryRecords
