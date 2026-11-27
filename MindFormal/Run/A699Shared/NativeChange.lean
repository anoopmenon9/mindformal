import MindFormal.Run.A699Shared.NativeTarget
import MindFormal.Run.A699Shared.NativeRace
import MindFormal.Tools.A699Shared.ConstantFiltration
import MindFormal.Tools.A699Shared.ScalarChange
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology GroupsWorld GivenCompleteHistory
open DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

variable {Ω A J I : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J] [Fintype I]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

omit [Fintype J] in
theorem native_output_target_progressive (a : A) (concept : I → Fin (N a)) :
    Progressive ℱ (fun t ω i ↦ nativeBoundedTarget E a t ω (concept i)) := by
  intro H
  exact (show Continuous (fun x : Fin (N a) → ℝ ↦ fun i ↦ x (concept i)) by
    fun_prop).comp_stronglyMeasurable (nativeBoundedTarget_progressive E a H)

omit [Fintype A] [Fintype I] [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] in
theorem normalized_original_driver (hB : BrownianFiltration μ ℱ B)
    [Finite I]
    (r : I → J → ℝ) {G : ℝ} (hG : 0 < G)
    (hr : ∀ i, ∑ j, r i j ^ 2 = G ^ 2)
    (hi : iIndepFun (fun i ω t ↦ constantSource (B := B) (fun j ↦ r i j / G) t ω) μ)
    (H : ℝ≥0) :
    let hW := constantSource_filtration hB (fun i j ↦ r i j / G)
      (fun i ↦ normalized_row_energy (r i) hG (hr i)) hi
    ∀ᵐ ω ∂μ, ∀ i, constantDriver hB (r i) H ω =
      loadedCompactPath G H (sourcePaths hW H ω i) := by
  intro hW
  filter_upwards [ae_all_iff.mpr fun i ↦ constantDriver_original hB (r i) H,
    common_source_version hW] with ω ho hw i
  ext t
  rw [ho i t]
  change _ = G * (continuousSource hW i ⟨t, t.property.1⟩ ω - continuousSource hW i 0 ω)
  rw [hw i _, hw i _]
  have ht : (⟨t, t.property.1⟩ : ℝ≥0) = t.val.toNNReal :=
    Subtype.ext (Real.coe_toNNReal _ t.property.1).symm
  simp only [constantSource, ht, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  field_simp [hG.ne']

/-- The full native output path family under a derived equivalent law.
Takes primitive constant output rows with equal positive norm, their
printed independent innovations, zero initial activities and the actual
zero-only floor. Provides independent zero-target reflected OU path laws
with a uniform event error. The original input, focus, relations, values,
traces and writers enter the proved progressive target; none are frozen or
conditioned away. Sol consumers instantiate the output map and primitive
rows of their supplied admitted complete experiment. -/
theorem native_output_change_law (a : A) (concept : I → Fin (N a))
    (r : I → J → ℝ)
    (hr : ∀ i q j, (E.observed.member a).amplitude q (.inr (.inl (concept i))) j = r i j)
    {G : ℝ} (hG : 0 < G) (hrG : ∀ i, ∑ j, r i j ^ 2 = G ^ 2)
    (hi : iIndepFun (fun i ω t ↦ constantSource (B := B) (fun j ↦ r i j / G) t ω) μ)
    (hfloor : ∀ i, (E.normal.range a).lower (.inr (.inl (concept i))) = some 0)
    (hupper : ∀ i, (E.normal.range a).upper (.inr (.inl (concept i))) = none)
    (hstart : ∀ᵐ ω ∂μ, ∀ i, activity E.observed a 0 ω (concept i) = 0)
    (H : ℝ≥0) :
    let hW := constantSource_filtration hB (fun i j ↦ r i j / G)
      (fun i ↦ normalized_row_energy (r i) hG (hrG i)) hi
    ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ (Q ≪ μ ∧ μ ≪ Q) ∧
      (∀ S : Set Ω, MeasurableSet S → |Q.real S - μ.real S| ≤
        Real.sqrt (Real.exp ((H : ℝ) * Fintype.card I * ((nativeRate E a : ℝ) / G) ^ 2) - 1)) ∧
      IdentDistrib (fun ω i ↦ nativeActivityPath E a (concept i) H ω)
        (fun ω i ↦ referencePath (nativeRate E a) G H (sourcePaths hW H ω i)) Q μ := by
  intro hW
  apply scalar_change_law hW (nativeRate E a) hG H
    (native_output_target_progressive E a concept)
    (fun t ω i ↦ nativeBoundedTarget_bounds E a t ω (concept i)) _
    (Measurable.of_eval fun i ↦ nativeActivityPath_measurable E a (concept i) H)
  · filter_upwards [hstart] with ω hω i
    simpa only [nativeActivityPath, ContinuousMap.coe_mk, Real.toNNReal_zero] using hω i
  · filter_upwards [ae_all_iff.mpr fun i ↦ native_constant_activity_dynamics E a
        (concept i) (r i) (hr i) H (hfloor i) (hupper i),
      normalized_original_driver hB r hG hrG hi H,
      nativeBoundedTarget_original E a] with ω hd hw ht i
    rw [← hw i]
    convert hd i using 1
    funext s
    rw [ht s.toNNReal (concept i)]
    rfl

end
end MindFormal.A699Shared
