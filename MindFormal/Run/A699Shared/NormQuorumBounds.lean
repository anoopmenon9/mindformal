import MindFormal.Run.A699Shared.NormQuorum
import MindFormal.Tools.A699Shared.SourceGuard
import MindFormal.Tools.A699Shared.LikeQuorum
import MindFormal.Tools.A699Shared.QuorumShortfall
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal ENNReal

variable {Ω A J I : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J] [Fintype I]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- SF11 on the actual native learner. Deterministic lower guarded
passages and upper individual passages give heterogeneous
Poisson-binomial bounds, with the joint enclosure allowance charged
once. The comparison independence is derived from the original rows;
the interacting activities need not be independent. -/
theorem native_norm_quorum_guard_bounds (a : A) (concept : I ↪ Fin (N a))
    (D : NativeOrthogonalActivities E a concept) {H : ℝ≥0} (hH : 0 < H)
    (start guard need d : I → ℝ) (hs : ∀ i, 0 ≤ start i)
    (hd : ∀ i, 0 < d i) (hsg : ∀ i, start i ≤ guard i)
    (hmargin : ∀ i, need i + d i ≤ guard i * Real.exp (-(nativeRate E a : ℝ) * H))
    (m : ℕ) (hstart : ∀ᵐ ω ∂μ, ∀ i, activity E.observed a 0 ω (concept i) = start i)
    (lo hi : I → ℝ → ℝ) (hlo : ∀ i, IntervalIntegrable (lo i) volume 0 H)
    (hhi : ∀ i, IntervalIntegrable (hi i) volume 0 H)
    (hlo0 : ∀ i t, t ∈ Icc (0 : ℝ) H → 0 ≤ lo i t)
    (good : Set Ω) (hb : NativeQuorumEnclosure E a concept H lo hi good)
    (ε : ℝ) (hε : μ.real goodᶜ ≤ ε) :
    max 0 (poissonBinomial (fun i ↦
      (1 - keepPrice (nativeRate E a) (D.χ i) H (d i)) * μ.real
        {ω | compactFirstHit H.coe_nonneg (guard i)
          (sourceMovingPaths D.filtration H (nativeRate E a) lo hlo start D.χ i ω) ≤ H}) m - ε) ≤
      μ.real {ω | quorumHit (nativeActivities E a concept) need m ω ≤ H} ∧
    μ.real {ω | quorumHit (nativeActivities E a concept) need m ω ≤ H} ≤
      min 1 (poissonBinomial (fun i ↦ μ.real
        {ω | compactFirstHit H.coe_nonneg (need i)
          (sourceMovingPaths D.filtration H (nativeRate E a) hi hhi start D.χ i ω) ≤ H})
          m + ε) := by
  have hp := native_norm_quorum_comparison E a concept D H start need m
    hstart lo hi hlo hhi good hb ε hε
  have hl := (source_quorum_guard_bounds D.filtration hH
    (show 0 < nativeRate E a from (E.observed.member a).activity.ν_pos)
    lo hlo hlo0 start D.χ guard need d hs D.positive hd hsg hmargin m).1
  have hu := (sourceQuorum_count_bounds D.filtration H (nativeRate E a)
    hi hhi start D.χ need m).2
  exact ⟨(max_le_max le_rfl (sub_le_sub_right hl ε)).trans hp.1,
    hp.2.trans (min_le_min le_rfl (add_le_add hu le_rfl))⟩

/-- SF12's independent subset shortfall price transferred to the actual
learner, including its whole-state enclosure failure. The gap is taken
over the complete upper deterministic activity convolution. -/
theorem native_norm_quorum_shortfall (a : A) (concept : I ↪ Fin (N a))
    (D : NativeOrthogonalActivities E a concept) {H : ℝ≥0} (hH : 0 < H)
    {χ d : ℝ} (hχ : 0 < χ) (hd : 0 < d) (hχeq : ∀ i, D.χ i = χ)
    (start need : I → ℝ) (hs : ∀ i, 0 ≤ start i) (m : ℕ)
    (hstart : ∀ᵐ ω ∂μ, ∀ i, activity E.observed a 0 ω (concept i) = start i)
    (lo hi : I → ℝ → ℝ) (hlo : ∀ i, IntervalIntegrable (lo i) volume 0 H)
    (hhi : ∀ i, IntervalIntegrable (hi i) volume 0 H)
    (hhi0 : ∀ i t, t ∈ Icc (0 : ℝ) H → 0 ≤ hi i t)
    (hshort : ∀ i, ∀ t : HorizonTime (H : ℝ),
      expConv (nativeRate E a) (start i) (hi i) t + d ≤ need i)
    (good : Set Ω) (hb : NativeQuorumEnclosure E a concept H lo hi good)
    (ε : ℝ) (hε : μ.real goodᶜ ≤ ε) :
    μ.real {ω | quorumHit (nativeActivities E a concept) need m ω ≤ H} ≤
      min 1 (ε + (Fintype.card I).choose m *
        (min 1 (2 * Real.exp (-d ^ 2 / (8 * ReflectedOU.clock (nativeRate E a) χ H)))) ^ m) := by
  have hp := (native_norm_quorum_comparison E a concept D H start need m
    hstart lo hi hlo hhi good hb ε hε).2
  have he : D.χ = fun _ ↦ χ := funext hχeq
  have hu := source_quorum_shortfall D.filtration hH
    (show 0 < nativeRate E a from (E.observed.member a).activity.ν_pos)
    hi hhi hhi0 start need hs hχ hd m hshort
  rw [← he] at hu
  apply hp.trans
  apply min_le_min le_rfl
  simpa only [add_comm ε] using add_le_add_right (hu.trans (min_le_right _ _)) ε

end
end MindFormal.A699Shared
