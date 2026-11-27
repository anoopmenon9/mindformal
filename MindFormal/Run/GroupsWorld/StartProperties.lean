import MindFormal.Run.GroupsWorld.StartRealization
import MindFormal.Run.GroupsWorld.TraceRealization
import MindFormal.Tools.GroupsWorld.InitialState
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Physical invariance and the actual starting value survive both receipt
and initial-preparation localization. No moment of the unbounded preparation
is used. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
open ItoFiltration

variable {Ω C V Λ J : Type*} {n : ℕ} [mΩ : MeasurableSpace Ω]
  [Fintype C] [Fintype V] [Fintype Λ] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {d : MindDriftData C n V Λ} {a : NativeHSLoading C n V Λ J}
  {H : ℝ≥0} {s₀ : Ω → MindState C n V Λ} {u q : ℝ≥0 → Ω → C → ℝ}

omit mΩ in
theorem clampBox_coordinate_nonnegative {K : Type*}
    (R : ℝ≥0) {s : K → ℝ} {i : K} (hs : 0 ≤ s i) : 0 ≤ clampBox R s i :=
  (le_min R.coe_nonneg hs).trans (le_max_right _ _)

omit mΩ [Fintype C] [Fintype V] [Fintype Λ] in
theorem clampBox_physical (R : ℝ≥0) {s : MindState C n V Λ}
    (hs : PhysicalMindState s) : PhysicalMindState (clampBox R s) :=
  ⟨fun i ↦ clampBox_coordinate_nonnegative R (hs.1 i),
    fun i l ↦ clampBox_coordinate_nonnegative R (hs.2 i l)⟩

theorem NativeInputRealization.initial
    (r : NativeInputRealization d a hB H s₀ u q)
    (hu : Progressive ℱ u)
    (hlocal : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω‖ ≤ R)
    (hstart : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ mindActivity (s₀ ω) i) :
    ∀ᵐ ω ∂μ, r.path 0 ω = s₀ ω := by
  have hi : ∀ k, ∀ᵐ ω ∂μ, (r.bounded k).path 0 ω = s₀ ω := by
    intro k
    apply (r.bounded k).initial
    filter_upwards [hstart] with ω hω c hc
    cases c with
    | inl _ => simp [mindFloor] at hc
    | inr c =>
      cases c with
      | inl i => exact hω i
      | inr _ => simp [mindFloor] at hc
  filter_upwards [r.same_as_bounded hu hlocal, ae_all_iff.mpr hi] with ω ⟨k, hk⟩ hω
  exact (hk 0).trans (hω k)

namespace NativeStartRealization

theorem transfer (r : NativeStartRealization d a hB H s₀ u q)
    (P : Ω → (ℝ≥0 → MindState C n V Λ) → Prop)
    (hP : ∀ k, ∀ᵐ ω ∂μ, P ω (fun t ↦ (r.bounded k).path t ω)) :
    ∀ᵐ ω ∂μ, P ω (fun t ↦ r.path t ω) := by
  filter_upwards [ae_all_iff.mpr hP] with ω hω
  have he : (fun t ↦ r.path t ω) =
      (fun t ↦ (r.bounded (startLevel s₀ ω)).path t ω) := funext (r.identifies ω)
  rw [he]
  exact hω _

theorem frozen (r : NativeStartRealization d a hB H s₀ u q)
    (hu : Progressive ℱ u)
    (hlocal : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω‖ ≤ R) :
    ∀ᵐ ω ∂μ, ∀ t, r.path (min t H) ω = r.path t ω :=
  r.transfer (fun _ p ↦ ∀ t, p (min t H) = p t)
    (fun k ↦ (r.bounded k).frozen hu hlocal)

theorem physical (r : NativeStartRealization d a hB H s₀ u q)
    (hu : Progressive ℱ u)
    (hlocal : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω‖ ≤ R)
    (hrate : ∀ l, 0 ≤ d.rate l)
    (hstart : ∀ᵐ ω ∂μ, PhysicalMindState (s₀ ω)) :
    ∀ᵐ ω ∂μ, ∀ t, PhysicalMindState (r.path t ω) := by
  apply r.transfer (fun _ p ↦ ∀ t, PhysicalMindState (p t))
  intro k
  apply (r.bounded k).physical hu hlocal hrate
  filter_upwards [hstart] with ω hω
  exact (clampBox_physical k hω).2

theorem initial (r : NativeStartRealization d a hB H s₀ u q)
    (hu : Progressive ℱ u)
    (hlocal : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω‖ ≤ R)
    (hstart : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ mindActivity (s₀ ω) i) :
    ∀ᵐ ω ∂μ, r.path 0 ω = s₀ ω := by
  have hi (k : ℕ) := (r.bounded k).initial hu hlocal (by
    filter_upwards [hstart] with ω hω i
    exact clampBox_coordinate_nonnegative k (hω i))
  filter_upwards [ae_all_iff.mpr hi] with ω hω
  exact (r.identifies ω 0).trans ((hω _).trans (startLevel_identifies s₀ ω))

end NativeStartRealization
end
end MindFormal.GroupsWorld
