import MindFormal.Run.A630NativeMargins.ActivityInnovation

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration CalibrationTransfer
open CountableScopeRepair
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def nativeActivity (a : A) (i : Fin (N a)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  mindActivity (E.observed.path a t ω) i

def nativePush (a : A) (i : Fin (N a)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  E.observed.push a t ω (.inr (.inl i))

def activityEnvelope (a : A) (i : Fin (N a)) (H : ℝ≥0) (x₀ : ℝ) (ω : Ω) : ℝ :=
  max x₀ (1 - (E.observed.member a).activity.g) +
    2 * innovationSup H (activityInnovation E a i) ω

set_option maxHeartbeats 1200000 in
-- Extracting a coordinate from dependent complete-run data needs additional reduction.
/-- The global reflected activity envelope gives L2 domination on the
whole interval. It retains the actual full target and every writer. -/
theorem native_activity_moments (a : A) (i : Fin (N a)) (H : ℝ≥0) {G x₀ : ℝ}
    (initial : ∀ᵐ ω ∂μ, nativeActivity E a i 0 ω = x₀)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2) :
    MemLp (activityEnvelope E a i H x₀) 2 μ ∧
      ∀ᵐ ω ∂μ, ∀ t ≤ H, |nativeActivity E a i t ω| ≤ activityEnvelope E a i H x₀ ω := by
  obtain ⟨hm, hb⟩ := activity_excursion_memLp E a i H bound
  have hdom : MemLp (activityEnvelope E a i H x₀) 2 μ := by
    change MemLp (fun ω ↦ max x₀ (1 - (E.observed.member a).activity.g) +
      2 * innovationSup H (activityInnovation E a i) ω) 2 μ
    exact (memLp_const (max x₀ (1 - (E.observed.member a).activity.g))).add (hm.const_mul 2)
  refine ⟨hdom, ?_⟩
  filter_upwards [native_geometry E a H, hb, initial] with ω ⟨D⟩ hb h0 t ht
  let S : ℝ := innovationSup H (activityInnovation E a i) ω
  let τ : HorizonTime (H : ℝ) := ⟨t, t.coe_nonneg, ht⟩
  have hw : ∀ s : HorizonTime (H : ℝ), s ≤ τ → |D.noise (.inr (.inl i)) s| ≤ S := by
    intro s _
    rw [D.noise_actual]
    exact hb s.val.toNNReal (Real.toNNReal_le_iff_le_coe.mpr s.property.2)
  have hu := NativeGeometry.activity_upper E D i (b := S) ENNReal.toReal_nonneg τ hw
  have hp := (D.physical t).1 i
  simp only [τ, Real.toNNReal_coe] at hu
  change nativeActivity E a i t ω ≤ max (nativeActivity E a i 0 ω)
    (1 - (E.observed.member a).activity.g) + 2 * S at hu
  rw [h0] at hu
  change 0 ≤ nativeActivity E a i t ω at hp
  rw [abs_of_nonneg hp]
  exact hu

theorem native_activity_memLp (a : A) (i : Fin (N a)) (H : ℝ≥0) {G x₀ : ℝ}
    (initial : ∀ᵐ ω ∂μ, nativeActivity E a i 0 ω = x₀)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2)
    (t : ℝ≥0) (ht : t ≤ H) : MemLp (nativeActivity E a i t) 2 μ := by
  obtain ⟨hm, hb⟩ := native_activity_moments E a i H initial bound
  have hmeas : AEStronglyMeasurable (nativeActivity E a i t) μ :=
    ((GivenCompleteHistory.activity_adapted E.observed a i t).mono (ℱ.le t)).aestronglyMeasurable
  apply hm.mono' hmeas
  filter_upwards [hb] with ω hω
  change |nativeActivity E a i t ω| ≤ activityEnvelope E a i H x₀ ω
  exact hω t ht

end
end MindFormal.A630NativeMargins
