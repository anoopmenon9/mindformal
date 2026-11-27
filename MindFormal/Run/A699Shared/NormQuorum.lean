import MindFormal.Run.A699Shared.OrthogonalActivities
import MindFormal.Run.A699Shared.NativeQuorum
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

variable {Ω A J I : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J] [Finite I]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

omit [Fintype J] in
theorem native_quorumHit_iff (a : A) (concept : I → Fin (N a)) (b : I → ℝ)
    (m : ℕ) (H : ℝ≥0) (ω : Ω) :
    quorumHit (nativeActivities E a concept) b m ω ≤ H ↔
      compactQuorum (fun i ↦ nativeActivityPath E a (concept i) H ω) b m := by
  let := Fintype.ofFinite I
  rw [quorumHit_le_iff _ _ _ _ (nativeActivities_continuous E a concept ω)]
  constructor
  · rintro ⟨t, ht, hq⟩
    obtain ⟨s, hs, hb⟩ := (quorumCount_iff b _ m).mp hq
    refine ⟨⟨t, t.coe_nonneg, ht⟩, s, hs, ?_⟩
    simpa only [nativeActivities, nativeActivityPath, ContinuousMap.coe_mk,
      Real.toNNReal_coe] using hb
  · rintro ⟨t, s, hs, hb⟩
    refine ⟨t.val.toNNReal, Real.toNNReal_le_iff_le_coe.mpr t.property.2,
      (quorumCount_iff b _ m).mpr ⟨s, hs, ?_⟩⟩
    exact hb

/-- SF10 for the actual complete native learner with heterogeneous
positive constant norms and orthogonal, possibly adapted, activity rows.
The full original filtration carries the derived Brownian bank. A single
whole-interval target enclosure is charged once, including after each
member's first hit. SF9 evaluates the two comparison probabilities. -/
theorem native_norm_quorum_comparison (a : A) (concept : I ↪ Fin (N a))
    (D : NativeOrthogonalActivities E a concept) (H : ℝ≥0)
    (start b : I → ℝ) (m : ℕ)
    (hstart : ∀ᵐ ω ∂μ, ∀ i, activity E.observed a 0 ω (concept i) = start i)
    (lo hi : I → ℝ → ℝ) (hlo : ∀ i, IntervalIntegrable (lo i) volume 0 H)
    (hhi : ∀ i, IntervalIntegrable (hi i) volume 0 H)
    (good : Set Ω) (hb : NativeQuorumEnclosure E a concept H lo hi good)
    (ε : ℝ) (hε : μ.real goodᶜ ≤ ε) :
    max 0 (sourceQuorumProbability D.filtration H (nativeRate E a) lo hlo start D.χ b m - ε) ≤
      μ.real {ω | quorumHit (nativeActivities E a concept) b m ω ≤ H} ∧
    μ.real {ω | quorumHit (nativeActivities E a concept) b m ω ≤ H} ≤
      min 1 (sourceQuorumProbability D.filtration H (nativeRate E a) hi hhi start D.χ b m + ε) := by
  have hx := ae_all_iff.mpr fun i ↦ native_adapted_activity_dynamics E a (concept i)
    H (D.floor i) (D.upper i)
  have h0 : ∀ᵐ ω ∂μ, ∀ i,
      nativeActivityPath E a (concept i) H ω ⟨0, le_rfl, H.coe_nonneg⟩ = start i := by
    simpa only [nativeActivityPath, ContinuousMap.coe_mk, Real.toNNReal_zero] using hstart
  have hp := reflected_quorum_probability μ H (nativeRate E a)
    (fun ω i ↦ nativeActivityPath E a (concept i) H ω)
    (fun ω i ↦ nativeDriver E a (.inr (.inl (concept i))) H ω)
    (fun ω i s ↦ target E.observed a s.toNNReal ω (concept i)) lo hi hlo hhi start b m
    hx h0 good hb ε hε
  have he (T : I → ℝ → ℝ) (hT : ∀ i, IntervalIntegrable (T i) volume 0 H) :
      μ.real {ω | compactQuorum
        (fun i ↦ movingScalar H.coe_nonneg (nativeRate E a) (T i) (hT i) (start i)
          (nativeDriver E a (.inr (.inl (concept i))) H ω)) b m} =
        sourceQuorumProbability D.filtration H (nativeRate E a) T hT start D.χ b m := by
    apply measureReal_congr
    filter_upwards [D.driver H] with ω hω
    simp only [compactQuorum, hω]
  rw [he lo hlo, he hi hhi] at hp
  simpa only [native_quorumHit_iff] using hp

end
end MindFormal.A699Shared
