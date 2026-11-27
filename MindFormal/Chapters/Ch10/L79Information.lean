import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Kernel.Composition.MeasureComp
import MindFormal.Chapters.Ch10.Information
set_option linter.style.header false
set_option linter.style.whitespace false

/-! 06.3(2): event-supremum total variation and common-history kernels.
The conditional history kernel is an experiment premise, not an inference from
separately equal input and innovation marginals. -/
namespace MindFormal.Logic.L79
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

def eventTV (μ ν : Measure α) : ℝ :=
  sSup {d | ∃ A : Set α, MeasurableSet A ∧ d = |μ.real A - ν.real A|}

theorem eventTV_nonempty (μ ν : Measure α) :
    {d | ∃ A : Set α, MeasurableSet A ∧ d = |μ.real A - ν.real A|}.Nonempty :=
  ⟨0, ∅, MeasurableSet.empty, by simp⟩

theorem eventTV_bdd (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    BddAbove {d | ∃ A : Set α, MeasurableSet A ∧ d = |μ.real A - ν.real A|} := by
  refine ⟨1, ?_⟩
  rintro d ⟨A, _, rfl⟩
  have hm0 : 0 ≤ μ.real A := measureReal_nonneg
  have hn0 : 0 ≤ ν.real A := measureReal_nonneg
  have hm1 : μ.real A ≤ 1 := measureReal_le_one
  have hn1 : ν.real A ≤ 1 := measureReal_le_one
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem event_le_tv (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : Set α) (hA : MeasurableSet A) : |μ.real A - ν.real A| ≤ eventTV μ ν :=
  le_csSup (eventTV_bdd μ ν) ⟨A, hA, rfl⟩

theorem tv_nonneg (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    0 ≤ eventTV μ ν := by simpa using event_le_tv μ ν ∅ MeasurableSet.empty

/-- Layer cake extends the event bound to every measurable randomized test.
The integration interval has length one, so there is no factor two. -/
theorem unit_test_bound (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α → ℝ) (hf : Measurable f) (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1) :
    |(∫ a, f a ∂μ) - ∫ a, f a ∂ν| ≤ eventTV μ ν := by
  have hint (ρ : Measure α) [IsProbabilityMeasure ρ] : Integrable f ρ :=
    (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun a ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (h0 a)]
        exact h1 a)
  let g := fun (ρ : Measure α) (t : ℝ) ↦ ρ.real {a | t ≤ f a}
  have gm (ρ : Measure α) : Measurable (g ρ) := by
    exact (Antitone.measurable (f := fun t : ℝ ↦ ρ {a | t ≤ f a})
      (fun s t hst ↦ measure_mono fun a ha ↦ hst.trans ha)).ennreal_toReal
  have gi (ρ : Measure α) [IsProbabilityMeasure ρ] :
      IntegrableOn (g ρ) (Ioc 0 1) volume :=
    (integrable_const (1 : ℝ)).mono' (gm ρ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (measureReal_nonneg)]
        exact measureReal_le_one)
  have hm := (hint μ).integral_eq_integral_Ioc_meas_le
    (Filter.Eventually.of_forall h0) (Filter.Eventually.of_forall h1)
  have hn := (hint ν).integral_eq_integral_Ioc_meas_le
    (Filter.Eventually.of_forall h0) (Filter.Eventually.of_forall h1)
  rw [hm, hn, ← integral_sub (gi μ) (gi ν)]
  calc
    _ ≤ ∫ t in Ioc (0:ℝ) 1, |g μ t - g ν t| := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (fun t ↦ g μ t - g ν t)
          (μ := volume.restrict (Ioc 0 1)))
    _ ≤ ∫ _ in Ioc (0:ℝ) 1, eventTV μ ν := by
      apply integral_mono_ae ((gi μ).sub (gi ν)).norm (integrable_const _)
      exact Filter.Eventually.of_forall fun t ↦
        event_le_tv μ ν {a | t ≤ f a} (measurableSet_le measurable_const hf)
    _ = eventTV μ ν := by simp

theorem kernel_event_real (μ : Measure α) (K : Kernel α β)
    (B : Set β) (hB : MeasurableSet B) [IsMarkovKernel K] :
    (K ∘ₘ μ).real B = ∫ a, (K a).real B ∂μ := by
  rw [measureReal_def, Measure.bind_apply hB K.aemeasurable]
  exact (integral_toReal (K.measurable_coe hB).aemeasurable
    (Filter.Eventually.of_forall fun a ↦ measure_lt_top (K a) B)).symm

theorem common_kernel_contraction (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (K : Kernel α β) [IsMarkovKernel K] :
    eventTV (K ∘ₘ μ) (K ∘ₘ ν) ≤ eventTV μ ν := by
  apply csSup_le (eventTV_nonempty _ _)
  rintro d ⟨B, hB, rfl⟩
  rw [kernel_event_real μ K B hB, kernel_event_real ν K B hB]
  exact unit_test_bound μ ν (fun a ↦ (K a).real B)
    (K.measurable_coe hB).ennreal_toReal (fun _ ↦ measureReal_nonneg)
    (fun _ ↦ measureReal_le_one)

/-- A randomized reader reports alternative zero with probability f(y). -/
theorem randomized_accuracy (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (f : α → ℝ)
    (hf : Measurable f) (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1) :
    ((∫ a, f a ∂μ) + (1 - ∫ a, f a ∂ν))/2 ≤ (1 + eventTV μ ν)/2 := by
  have h := (abs_le.mp (unit_test_bound μ ν f hf h0 h1)).2
  linarith

def readerAccuracy (μ ν : Measure α) (f : α → ℝ) : ℝ :=
  ((∫ a, f a ∂μ) + (1 - ∫ a, f a ∂ν))/2

def optimalAccuracy (μ ν : Measure α) : ℝ :=
  sSup {a | ∃ f : α → ℝ, Measurable f ∧ (∀ z, 0 ≤ f z) ∧
    (∀ z, f z ≤ 1) ∧ a = readerAccuracy μ ν f}

theorem accuracy_nonempty (μ ν : Measure α) :
    {a | ∃ f : α → ℝ, Measurable f ∧ (∀ z, 0 ≤ f z) ∧
      (∀ z, f z ≤ 1) ∧ a = readerAccuracy μ ν f}.Nonempty := by
  exact ⟨1/2, fun _ ↦ 0, measurable_const, fun _ ↦ le_rfl, fun _ ↦ zero_le_one,
    by simp [readerAccuracy]⟩

theorem optimal_accuracy_le (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    optimalAccuracy μ ν ≤ (1 + eventTV μ ν)/2 := by
  apply csSup_le (accuracy_nonempty μ ν)
  rintro d ⟨f, hf, h0, h1, rfl⟩
  exact randomized_accuracy μ ν f hf h0 h1

theorem common_kernel_accuracy (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (K : Kernel α β) [IsMarkovKernel K] :
    eventTV (K ∘ₘ μ) (K ∘ₘ ν) ≤ eventTV μ ν ∧
      optimalAccuracy (K ∘ₘ μ) (K ∘ₘ ν) ≤ (1 + eventTV μ ν)/2 := by
  refine ⟨common_kernel_contraction μ ν K, ?_⟩
  exact (optimal_accuracy_le _ _).trans (by linarith [common_kernel_contraction μ ν K])


/-- The source common kernel is over complete histories. A measurable observation
is postcomposed with that kernel, so the bound holds for every such observation. -/
theorem common_history_observation {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (R : Kernel α β) [IsMarkovKernel R] (read : β → Y) (hm : Measurable read) :
    eventTV ((R ∘ₘ μ).map read) ((R ∘ₘ ν).map read) ≤ eventTV μ ν ∧
      optimalAccuracy ((R ∘ₘ μ).map read) ((R ∘ₘ ν).map read) ≤
        (1 + eventTV μ ν)/2 := by
  have : IsMarkovKernel (R.map read) := Kernel.IsMarkovKernel.map R hm
  simpa only [Measure.map_comp μ R hm, Measure.map_comp ν R hm] using
    common_kernel_accuracy μ ν (R.map read)

theorem tv_self (μ : Measure α) [IsProbabilityMeasure μ] : eventTV μ μ = 0 := by
  apply le_antisymm _ (tv_nonneg μ μ)
  apply csSup_le (eventTV_nonempty μ μ)
  rintro d ⟨A, _, rfl⟩
  simp

theorem optimal_self (μ : Measure α) [IsProbabilityMeasure μ] :
    optimalAccuracy μ μ = 1/2 := by
  apply le_antisymm
  · simpa [tv_self] using optimal_accuracy_le μ μ
  · apply le_csSup
    · refine ⟨1, ?_⟩
      rintro d ⟨f, hf, h0, h1, rfl⟩
      have h := randomized_accuracy μ μ f hf h0 h1
      rw [tv_self] at h
      dsimp only [readerAccuracy]
      linarith
    · exact ⟨fun _ ↦ 0, measurable_const, fun _ ↦ le_rfl, fun _ ↦ zero_le_one,
        by simp [readerAccuracy]⟩

/-- A compatible physical instance of the common-kernel premise. Every state
and both native event histories of the actual experiment enter the observation.
Its profile-independent law makes the information bound exact at one half. -/
theorem actual_constant_profile_case {Ω P Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace P] [MeasurableSpace Y]
    {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    (A : AnnotatedExperiment (Ω := Ω) (N := N) (n := n) (T := T) (Λ := Λ) (J := J))
    (H : ℝ≥0) (read :
      (C(ℝ, MindState (Fin N) n T Λ) × (ℕ → Option (ℝ × Fin N)) ×
        (ℕ → Option (ℝ × Fin N))) → Y)
    (hm : Measurable (fun ω ↦ read (A.history ω H)))
    (μ ν : Measure P) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    let K := Kernel.const P (A.physical.ground.μ.map (fun ω ↦ read (A.history ω H)))
    eventTV (K ∘ₘ μ) (K ∘ₘ ν) = 0 ∧
      optimalAccuracy (K ∘ₘ μ) (K ∘ₘ ν) = 1/2 := by
  have : IsProbabilityMeasure A.physical.ground.μ := A.physical.ground.probability
  have : IsProbabilityMeasure (A.physical.ground.μ.map (fun ω ↦ read (A.history ω H))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr (by infer_instance)
  dsimp only
  simp only [Measure.const_comp, measure_univ, one_smul]
  exact ⟨tv_self _, optimal_self _⟩

end
end MindFormal.Logic.L79
