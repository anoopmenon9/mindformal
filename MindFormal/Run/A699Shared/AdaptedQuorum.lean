import MindFormal.Run.A699Shared.NormQuorum
import MindFormal.Tools.A699Shared.DependentCompactQuorum
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal ENNReal

variable {Ω A J I : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite I]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def nativeMovingPaths (a : A) (concept : I → Fin (N a)) (H : ℝ≥0)
    (T : I → ℝ → ℝ) (hT : ∀ i, IntervalIntegrable (T i) volume 0 H)
    (start : I → ℝ) (i : I) (ω : Ω) : C(HorizonTime (H : ℝ), ℝ) :=
  movingScalar H.coe_nonneg (nativeRate E a) (T i) (hT i) (start i)
    (nativeDriver E a (.inr (.inl (concept i))) H ω)

omit [Finite I] in
theorem nativeMovingPaths_measurable (a : A) (concept : I → Fin (N a)) (H : ℝ≥0)
    (T : I → ℝ → ℝ) (hT : ∀ i, IntervalIntegrable (T i) volume 0 H)
    (start : I → ℝ) (i : I) : Measurable (nativeMovingPaths E a concept H T hT start i) :=
  (movingScalar_measurable H.coe_nonneg (nativeRate E a) (T i) (hT i) (start i)).comp
    (nativeDriver_measurable E a (.inr (.inl (concept i))) H)

/-- SF10 before specializing the original innovations to a Gaussian
subclass. The exact adapted rows drive the deterministic-target
comparisons. Whole-interval target enclosure failure is charged once,
without conditioning on that future event. -/
theorem native_adapted_quorum_comparison (a : A) (concept : I ↪ Fin (N a))
    (hfloor : ∀ i, (E.normal.range a).lower (.inr (.inl (concept i))) = some 0)
    (hupper : ∀ i, (E.normal.range a).upper (.inr (.inl (concept i))) = none)
    (H : ℝ≥0) (start b : I → ℝ) (m : ℕ)
    (hstart : ∀ᵐ ω ∂μ, ∀ i, activity E.observed a 0 ω (concept i) = start i)
    (lo hi : I → ℝ → ℝ) (hlo : ∀ i, IntervalIntegrable (lo i) volume 0 H)
    (hhi : ∀ i, IntervalIntegrable (hi i) volume 0 H)
    (good : Set Ω) (hb : NativeQuorumEnclosure E a concept H lo hi good)
    (ε : ℝ) (hε : μ.real goodᶜ ≤ ε) :
    max 0 (μ.real {ω | compactQuorum
      (fun i ↦ nativeMovingPaths E a concept H lo hlo start i ω) b m} - ε) ≤
      μ.real {ω | quorumHit (nativeActivities E a concept) b m ω ≤ H} ∧
    μ.real {ω | quorumHit (nativeActivities E a concept) b m ω ≤ H} ≤
      min 1 (μ.real {ω | compactQuorum
        (fun i ↦ nativeMovingPaths E a concept H hi hhi start i ω) b m} + ε) := by
  have hx := ae_all_iff.mpr fun i ↦ native_adapted_activity_dynamics E a (concept i)
    H (hfloor i) (hupper i)
  have h0 : ∀ᵐ ω ∂μ, ∀ i,
      nativeActivityPath E a (concept i) H ω ⟨0, le_rfl, H.coe_nonneg⟩ = start i := by
    simpa only [nativeActivityPath, ContinuousMap.coe_mk, Real.toNNReal_zero] using hstart
  have hp := reflected_quorum_probability μ H (nativeRate E a)
    (fun ω i ↦ nativeActivityPath E a (concept i) H ω)
    (fun ω i ↦ nativeDriver E a (.inr (.inl (concept i))) H ω)
    (fun ω i s ↦ target E.observed a s.toNNReal ω (concept i)) lo hi hlo hhi start b m
    hx h0 good hb ε hε
  simpa only [native_quorumHit_iff, nativeMovingPaths] using hp

omit [Finite I] in
/-- SF11's dependence-free count enclosure on the constructed original
adapted comparisons. The common enclosure allowance is subtracted or
added after the count bound, once. Scalar endpoint or guarded bounds and
passage bounds may be substituted by monotonicity. -/
theorem native_adapted_quorum_count_bounds [Fintype I] (a : A) (concept : I ↪ Fin (N a))
    (hfloor : ∀ i, (E.normal.range a).lower (.inr (.inl (concept i))) = some 0)
    (hupper : ∀ i, (E.normal.range a).upper (.inr (.inl (concept i))) = none)
    (H : ℝ≥0) (start b : I → ℝ) {m : ℕ} (hm : 0 < m) (hN : m ≤ Fintype.card I)
    (hstart : ∀ᵐ ω ∂μ, ∀ i, activity E.observed a 0 ω (concept i) = start i)
    (lo hi : I → ℝ → ℝ) (hlo : ∀ i, IntervalIntegrable (lo i) volume 0 H)
    (hhi : ∀ i, IntervalIntegrable (hi i) volume 0 H)
    (good : Set Ω) (hb : NativeQuorumEnclosure E a concept H lo hi good)
    (ε : ℝ) (hε : μ.real goodᶜ ≤ ε) :
    max 0 (max 0 ((∑ i, μ.real {ω | b i ≤
      nativeMovingPaths E a concept H lo hlo start i ω ⟨H, H.coe_nonneg, le_rfl⟩}) -
        ((m : ℝ) - 1)) / (Fintype.card I - m + 1 : ℝ) - ε) ≤
      μ.real {ω | quorumHit (nativeActivities E a concept) b m ω ≤ H} ∧
    μ.real {ω | quorumHit (nativeActivities E a concept) b m ω ≤ H} ≤
      min 1 ((∑ i, μ.real {ω | compactFirstHit H.coe_nonneg (b i)
        (nativeMovingPaths E a concept H hi hhi start i ω) ≤ H}) / m + ε) := by
  have hp := native_adapted_quorum_comparison E a concept hfloor hupper H start b m
    hstart lo hi hlo hhi good hb ε hε
  have hl := (dependent_compact_quorum_bounds μ H (nativeMovingPaths E a concept H lo hlo start)
    (nativeMovingPaths_measurable E a concept H lo hlo start) b hm hN).1
  have hu := (dependent_compact_quorum_bounds μ H (nativeMovingPaths E a concept H hi hhi start)
    (nativeMovingPaths_measurable E a concept H hi hhi start) b hm hN).2
  exact ⟨(max_le_max le_rfl (sub_le_sub_right hl ε)).trans hp.1,
    hp.2.trans (min_le_min le_rfl (add_le_add (hu.trans (min_le_right _ _)) le_rfl))⟩

end
end MindFormal.A699Shared
