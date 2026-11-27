import MindFormal.Run.A699Shared.NativeHeld
import MindFormal.Tools.A699Shared.HeldRaceAtoms
import MindFormal.Tools.A699Shared.HeldBias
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

/-- Native G09 race adapter. Takes the supplied complete experiment,
literal constant activity rows of equal positive norm, their printed
independent original innovations, common nonnegative subthreshold start,
zero-only floors and the named target hold. Constructs the comparison on
the same original ground and identifies every native first-label mass,
with every strict/weak priority convention, with `heldRaceProbability`.
Consequently `held_race_order` and `held_binary_bias` apply directly. The
hold is the printed held comparison, not a deletion of writers: II, III,
D4, native focus, actions and the calendar remain those of E. For a moving
target the existing G08 envelope adapter applies instead. -/
theorem native_held_race {m : ℕ} (a : A) (concept : Fin (m + 1) → Fin (N a))
    (r : Fin (m + 1) → J → ℝ)
    (hr : ∀ i q j, (E.observed.member a).amplitude q (.inr (.inl (concept i))) j = r i j)
    {G : ℝ} (hG : 0 < G) (hrG : ∀ i, ∑ j, r i j ^ 2 = G ^ 2)
    (hi : iIndepFun (fun i ω t ↦ constantSource (B := B) (fun j ↦ r i j / G) t ω) μ)
    (hfloor : ∀ i, (E.normal.range a).lower (.inr (.inl (concept i))) = some 0)
    (hupper : ∀ i, (E.normal.range a).upper (.inr (.inl (concept i))) = none)
    {start α : ℝ} (hs : 0 ≤ start) (ha : start < α)
    (hstart : ∀ᵐ ω ∂μ, ∀ i, activity E.observed a 0 ω (concept i) = start)
    (H : ℝ≥0) (T : Fin (m + 1) → ℝ)
    (hT : ∀ᵐ ω ∂μ, ∀ i, ∀ s : ℝ≥0, s ≤ H → target E.observed a s ω (concept i) = T i) :
    let hW := constantSource_filtration hB (fun i j ↦ r i j / G)
      (fun i ↦ normalized_row_energy (r i) hG (hrG i)) hi
    (∀ᵐ ω ∂μ, ∀ i, nativeActivityPath E a (concept i) H ω =
      heldPath (nativeRate E a) G H (T i) start (sourcePaths hW H ω i)) ∧
    (∀ i strict, μ.real (raceEvent (nativeConceptTimes E a concept H α)
      (nativeConceptTimes E a concept H α) i H strict) =
        heldRaceProbability hW (nativeRate E a) G H start α T i) := by
  intro hW
  have he : ∀ᵐ ω ∂μ, ∀ i, nativeActivityPath E a (concept i) H ω =
      heldPath (nativeRate E a) G H (T i) start (sourcePaths hW H ω i) := by
    filter_upwards [ae_all_iff.mpr fun i ↦ native_constant_activity_dynamics E a
        (concept i) (r i) (hr i) H (hfloor i) (hupper i),
      normalized_original_driver hB r hG hrG hi H, hT, hstart] with ω hd hw ht hz i
    apply held_scalar_eq H.coe_nonneg (nativeRate E a) (T i) hs _ _
    · rw [← hw i]
      apply (hd i).congr_forcing
      intro s hs'
      have hst : s.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr hs'.2.le
      dsimp only
      rw [ht i _ hst]
      rfl
    · simpa only [nativeActivityPath, ContinuousMap.coe_mk, Real.toNNReal_zero] using hz i
  refine ⟨he, fun i strict ↦ ?_⟩
  rw [← held_priority_mass hW (show 0 < nativeRate E a from
    (E.observed.member a).activity.ν_pos) hG H hs ha T i strict]
  apply congrArg ENNReal.toReal (measure_congr _)
  filter_upwards [he] with ω hω
  have ht (k) : nativeConceptTimes E a concept H α k ω =
      heldTimes hW (nativeRate E a) G H start α T k ω := by
    change compactFirstHit _ _ _ = compactFirstHit _ _ _
    rw [hω k]
  simp only [raceEvent, mem_ofPred_eq, ht]

end
end MindFormal.A699Shared
