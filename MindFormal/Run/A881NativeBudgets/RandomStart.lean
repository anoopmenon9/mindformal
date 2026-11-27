import MindFormal.Run.A630NativeMargins.ActivityMoments

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A881NativeBudgets
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CalibrationTransfer A630NativeMargins
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- An integrable domination for random L2 starts, used in limit passages.
This is not the sharp decaying second-moment estimate of 04.12.4. -/
def randomActivityEnvelope (a : A) (i : Fin (N a)) (H : ℝ≥0) (ω : Ω) : ℝ :=
  |nativeActivity E a i 0 ω| + (1 - (E.observed.member a).activity.g) +
    2 * innovationSup H (activityInnovation E a i) ω

theorem native_random_l2_domination (a : A) (i : Fin (N a)) (H : ℝ≥0) {Ki : ℝ}
    (initial : MemLp (nativeActivity E a i 0) 2 μ)
    (row_bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ Ki ^ 2) :
    MemLp (randomActivityEnvelope E a i H) 2 μ ∧
      ∀ᵐ ω ∂μ, ∀ t ≤ H, |nativeActivity E a i t ω| ≤ randomActivityEnvelope E a i H ω := by
  obtain ⟨hm, hb⟩ := activity_excursion_memLp E a i H row_bound
  have hi : MemLp (fun ω ↦ |nativeActivity E a i 0 ω|) 2 μ := by
    simpa only [Real.norm_eq_abs] using initial.norm
  refine ⟨(hi.add (memLp_const _)).add (hm.const_mul 2), ?_⟩
  filter_upwards [native_geometry E a H, hb] with ω ⟨D⟩ hb t ht
  let τ : HorizonTime (H : ℝ) := ⟨t, t.coe_nonneg, ht⟩
  have hw : ∀ s : HorizonTime (H : ℝ), s ≤ τ →
      |D.noise (.inr (.inl i)) s| ≤ innovationSup H (activityInnovation E a i) ω := by
    intro s _
    rw [D.noise_actual]
    exact hb s.val.toNNReal (Real.toNNReal_le_iff_le_coe.mpr s.property.2)
  have hu := NativeGeometry.activity_upper E D i ENNReal.toReal_nonneg τ hw
  have hp := (D.physical t).1 i
  simp only [τ, Real.toNNReal_coe] at hu
  change nativeActivity E a i t ω ≤ max (nativeActivity E a i 0 ω)
    (1 - (E.observed.member a).activity.g) +
      2 * innovationSup H (activityInnovation E a i) ω at hu
  change 0 ≤ nativeActivity E a i t ω at hp
  rw [abs_of_nonneg hp]
  apply hu.trans
  dsimp only [randomActivityEnvelope]
  have hm0 : max (nativeActivity E a i 0 ω)
      (1 - (E.observed.member a).activity.g) ≤
      |nativeActivity E a i 0 ω| + (1 - (E.observed.member a).activity.g) := by
    apply max_le
    · exact (le_abs_self _).trans (le_add_of_nonneg_right
        (sub_nonneg.mpr (E.observed.member a).activity.g_lt_one.le))
    · exact le_add_of_nonneg_left (abs_nonneg _)
  linarith

theorem native_random_l2 (a : A) (i : Fin (N a)) (H : ℝ≥0) {Ki : ℝ}
    (initial : MemLp (nativeActivity E a i 0) 2 μ)
    (row_bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ Ki ^ 2)
    (t : ℝ≥0) (ht : t ≤ H) : MemLp (nativeActivity E a i t) 2 μ := by
  obtain ⟨hm, hb⟩ := native_random_l2_domination E a i H initial row_bound
  apply hm.mono' (((GivenCompleteHistory.activity_adapted E.observed a i t).mono
    (ℱ.le t)).aestronglyMeasurable)
  filter_upwards [hb] with ω hω
  exact hω t ht

end
end MindFormal.A881NativeBudgets
