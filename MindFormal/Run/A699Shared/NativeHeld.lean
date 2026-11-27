import MindFormal.Run.A699Shared.NativeChange
import MindFormal.Tools.A699Shared.PassageInverse
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology GroupsWorld GivenCompleteHistory
open DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Native held-scalar adapter. Takes the supplied complete experiment,
its literal constant activity row of positive norm, the physical zero-only
floor, deterministic entering activity and the printed constant-target
hold on the whole comparison aperture. Provides the actual path identity
with the constructed scalar law, hence the actual closed-interval arrival
probability. The normalized innovation is derived on the FULL original
filtration from its finite Brownian sources. Relations, values, traces,
inputs and all native events remain those of E; the held-target premise
is explicit and does not freeze any writer. Sol can use the same scalar
construction as a comparison when the actual target only has envelopes. -/
theorem native_held_path (a : A) (i : Fin (N a)) (r : J → ℝ)
    (hr : ∀ q j, (E.observed.member a).amplitude q (.inr (.inl i)) j = r j)
    {G : ℝ} (hG : 0 < G) (hrG : ∑ j, r j ^ 2 = G ^ 2)
    (hfloor : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hupper : (E.normal.range a).upper (.inr (.inl i)) = none)
    {start : ℝ} (hs : 0 ≤ start)
    (hstart : ∀ᵐ ω ∂μ, activity E.observed a 0 ω i = start)
    (H : ℝ≥0) (T : ℝ)
    (hT : ∀ᵐ ω ∂μ, ∀ s : ℝ≥0, s ≤ H → target E.observed a s ω i = T) :
    let hW := constantSource_filtration hB (fun _ : Unit ↦ fun j ↦ r j / G)
      (fun _ ↦ normalized_row_energy r hG hrG) iIndepFun.of_subsingleton
    (∀ᵐ ω ∂μ, nativeActivityPath E a i H ω =
      heldPath (nativeRate E a) G H T start (sourcePaths hW H ω ())) ∧
    (∀ α, μ.real {ω | ∃ t, α ≤ nativeActivityPath E a i H ω t} =
      heldPassage hW (nativeRate E a) G H start α T) := by
  intro hW
  have he : ∀ᵐ ω ∂μ, nativeActivityPath E a i H ω =
      heldPath (nativeRate E a) G H T start (sourcePaths hW H ω ()) := by
    filter_upwards [native_constant_activity_dynamics E a i r hr H hfloor hupper,
      normalized_original_driver hB (fun _ : Unit ↦ r) hG (fun _ ↦ hrG)
        iIndepFun.of_subsingleton H, hT, hstart] with ω hd hw ht hz
    apply held_scalar_eq H.coe_nonneg (nativeRate E a) T hs _ _
    · rw [← hw ()]
      apply hd.congr_forcing
      intro s hs'
      have hst : s.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr hs'.2.le
      dsimp only
      rw [ht _ hst]
      rfl
    · simpa only [nativeActivityPath, ContinuousMap.coe_mk, Real.toNNReal_zero] using hz
  refine ⟨he, fun α ↦ ?_⟩
  apply congrArg ENNReal.toReal (measure_congr _)
  filter_upwards [he] with ω hω
  apply propext
  rw [heldEvent_iff, hω]

end
end MindFormal.A699Shared
