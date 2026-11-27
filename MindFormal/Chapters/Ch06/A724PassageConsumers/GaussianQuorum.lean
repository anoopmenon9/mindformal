import MindFormal.Chapters.Ch06.A699Shared.ContinuingPassage
import MindFormal.Tools.A724PassageConsumers.GuardedStart
import MindTag
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A724PassageConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open A699Shared DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

/-- A guard at or below the start is reached at time zero, as is the
start itself; raising the guard to the start changes no passage event. -/
theorem movingFirstHit_guard_start {H : ℝ≥0} (ν : ℝ≥0) (T : ℝ → ℝ)
    (hT : IntervalIntegrable T volume 0 H) {start : ℝ} (hs : 0 ≤ start) (guard : ℝ)
    (w : C(HorizonTime (H : ℝ), ℝ)) :
    movingFirstHit H.coe_nonneg ν T hT start (max guard start) w ≤ H ↔
      movingFirstHit H.coe_nonneg ν T hT start guard w ≤ H := by
  rcases le_total start guard with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, (movingFirstHit_zero_iff H.coe_nonneg ν T hT hs start w).mpr le_rfl,
      (movingFirstHit_zero_iff H.coe_nonneg ν T hT hs guard w).mpr h]

section Source
variable {I Ω : Type*} [Fintype I] [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : I → ℝ≥0 → Ω → ℝ}

/-- SF11's like-member binomial bounds on SF9's comparison function at
every nonnegative common start; the guard needs only the printed margin
`x^guard e^{-νt} ≥ x^need + d`. -/
theorem like_quorum_guard_bounds_any_start (hB : BrownianFiltration μ ℱ B)
    {H ν : ℝ≥0} (hH : 0 < H) (hν : 0 < ν) (i₀ : I)
    (T : ℝ → ℝ) (hT : IntervalIntegrable T volume 0 H)
    (hT0 : ∀ s ∈ Icc (0 : ℝ) H, 0 ≤ T s)
    {start χ guard need d : ℝ} (hs : 0 ≤ start) (hχ : 0 < χ) (hd : 0 < d)
    (hmargin : need + d ≤ guard * Real.exp (-(ν : ℝ) * H)) (m : ℕ) :
    binomialTail (Fintype.card I) m ((1 - keepPrice ν χ H d) * μ.real
      {ω | movingFirstHit H.coe_nonneg ν T hT start guard
        (loadedCompactPath χ H (sourcePaths hB H ω i₀)) ≤ H}) ≤
      sourceQuorumProbability hB H ν (fun _ ↦ T) (fun _ ↦ hT) (fun _ ↦ start)
        (fun _ ↦ χ) (fun _ ↦ need) m ∧
    sourceQuorumProbability hB H ν (fun _ ↦ T) (fun _ ↦ hT) (fun _ ↦ start)
        (fun _ ↦ χ) (fun _ ↦ need) m ≤
      binomialTail (Fintype.card I) m (μ.real {ω | movingFirstHit H.coe_nonneg ν T hT
        start need (loadedCompactPath χ H (sourcePaths hB H ω i₀)) ≤ H}) := by
  have h := like_quorum_guard_bounds hB hH hν i₀ T hT hT0 hs hχ hd (le_max_right guard start)
    (hmargin.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)) m
  have he : {ω | movingFirstHit H.coe_nonneg ν T hT start (max guard start)
      (loadedCompactPath χ H (sourcePaths hB H ω i₀)) ≤ H} =
      {ω | movingFirstHit H.coe_nonneg ν T hT start guard
        (loadedCompactPath χ H (sourcePaths hB H ω i₀)) ≤ H} := by
    ext ω
    exact movingFirstHit_guard_start ν T hT hs guard _
  rw [he] at h
  exact h

end Source

variable {Ω A J I : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J] [Fintype I]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- SF11's heterogeneous Poisson-binomial bounds transferred to the
actual native learner, at every nonnegative start, each guard needing
only its printed margin. The joint enclosure allowance is charged once. -/
theorem native_norm_quorum_guard_bounds_any_start (a : A) (concept : I ↪ Fin (N a))
    (D : NativeOrthogonalActivities E a concept) {H : ℝ≥0} (hH : 0 < H)
    (start guard need d : I → ℝ) (hs : ∀ i, 0 ≤ start i) (hd : ∀ i, 0 < d i)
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
  have h := native_norm_quorum_guard_bounds E a concept D hH start
    (fun i ↦ max (guard i) (start i)) need d hs hd (fun i ↦ le_max_right _ _)
    (fun i ↦ (hmargin i).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
    m hstart lo hi hlo hhi hlo0 good hb ε hε
  have he : ∀ i, {ω | compactFirstHit H.coe_nonneg (max (guard i) (start i))
      (sourceMovingPaths D.filtration H (nativeRate E a) lo hlo start D.χ i ω) ≤ H} =
      {ω | compactFirstHit H.coe_nonneg (guard i)
        (sourceMovingPaths D.filtration H (nativeRate E a) lo hlo start D.χ i ω) ≤ H} := by
    intro i
    ext ω
    exact movingFirstHit_guard_start (nativeRate E a) (lo i) (hlo i) (hs i) (guard i) _
  simp only [he] at h
  exact h

/-- SF10 read through SF11 for like members of the actual native
learner: common start, common constant norm χ of each orthogonal original
activity row, common lower and upper whole-interval target envelopes.
The probability that m of them are at or above the common required level
at one time by H lies between the guarded binomial tail of the lower
comparison minus the enclosure allowance and the hit binomial tail of
the upper comparison plus it. -/
theorem native_like_quorum_bounds (a : A) (concept : I ↪ Fin (N a))
    (D : NativeOrthogonalActivities E a concept) {H : ℝ≥0} (hH : 0 < H) (i₀ : I)
    {χ start guard need d : ℝ} (hχ : ∀ i, D.χ i = χ) (hs : 0 ≤ start) (hd : 0 < d)
    (hmargin : need + d ≤ guard * Real.exp (-(nativeRate E a : ℝ) * H)) (m : ℕ)
    (hstart : ∀ᵐ ω ∂μ, ∀ i, activity E.observed a 0 ω (concept i) = start)
    (lo hi : ℝ → ℝ) (hlo : IntervalIntegrable lo volume 0 H)
    (hhi : IntervalIntegrable hi volume 0 H) (hlo0 : ∀ s ∈ Icc (0 : ℝ) H, 0 ≤ lo s)
    (hhi0 : ∀ s ∈ Icc (0 : ℝ) H, 0 ≤ hi s) (good : Set Ω)
    (hb : NativeQuorumEnclosure E a concept H (fun _ ↦ lo) (fun _ ↦ hi) good)
    (ε : ℝ) (hε : μ.real goodᶜ ≤ ε) :
    max 0 (binomialTail (Fintype.card I) m ((1 - keepPrice (nativeRate E a) χ H d) *
      μ.real {ω | movingFirstHit H.coe_nonneg (nativeRate E a) lo hlo start guard
        (loadedCompactPath χ H (sourcePaths D.filtration H ω i₀)) ≤ H}) - ε) ≤
      μ.real {ω | quorumHit (nativeActivities E a concept) (fun _ ↦ need) m ω ≤ H} ∧
    μ.real {ω | quorumHit (nativeActivities E a concept) (fun _ ↦ need) m ω ≤ H} ≤
      min 1 (binomialTail (Fintype.card I) m (μ.real {ω | movingFirstHit H.coe_nonneg
        (nativeRate E a) hi hhi start need
          (loadedCompactPath χ H (sourcePaths D.filtration H ω i₀)) ≤ H}) + ε) := by
  have hp := native_norm_quorum_comparison E a concept D H (fun _ ↦ start) (fun _ ↦ need) m
    hstart (fun _ ↦ lo) (fun _ ↦ hi) (fun _ ↦ hlo) (fun _ ↦ hhi) good hb ε hε
  have he : D.χ = fun _ ↦ χ := funext hχ
  have hν : 0 < nativeRate E a := (E.observed.member a).activity.ν_pos
  have hχ0 : 0 < χ := hχ i₀ ▸ D.positive i₀
  have hl := (like_quorum_guard_bounds_any_start D.filtration hH hν i₀ lo hlo hlo0 hs hχ0 hd
    hmargin m).1
  have hu := (like_quorum_guard_bounds_any_start D.filtration hH hν i₀ hi hhi hhi0 hs hχ0 hd
    hmargin m).2
  rw [← he] at hl hu
  exact ⟨(max_le_max le_rfl (sub_le_sub_right hl ε)).trans hp.1,
    hp.2.trans (min_le_min le_rfl (add_le_add hu le_rfl))⟩

/-- SF11's guarded dependence-free bound on the actual native learner for
arbitrarily correlated or state-dependent original activity rows with the
printed global bounds G_i, at every entering activity. Guard retention is
priced by the original fresh stopped martingale increments; no constant
norm, orthogonality or Gaussian law is used. -/
theorem native_bounded_quorum_guard_bounds_any_start (a : A) (concept : I ↪ Fin (N a))
    (hfloor : ∀ i, (E.normal.range a).lower (.inr (.inl (concept i))) = some 0)
    (hupper : ∀ i, (E.normal.range a).upper (.inr (.inl (concept i))) = none)
    {H : ℝ≥0} (hH : 0 < H) (G : I → ℝ≥0) (hG : ∀ i, 0 < G i)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, ∀ t, ∑ j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl (concept i))) j) ^ 2 ≤ G i ^ 2)
    (d guard need : I → ℝ) (hd : ∀ i, 0 < d i) (hg : ∀ i, 0 ≤ guard i)
    (hmargin : ∀ i, need i + d i ≤ guard i *
      Real.exp (-(E.observed.member a).activity.ν * H))
    {m : ℕ} (hm : 0 < m) (hN : m ≤ Fintype.card I) :
    max 0 ((∑ i, (1 - keepPrice (E.observed.member a).activity.ν (G i) H (d i)) *
      μ.real {ω | levelHit (fun t ω ↦ activity E.observed a t ω (concept i))
        (guard i) ω ≤ H}) - ((m : ℝ) - 1)) / (Fintype.card I - m + 1 : ℝ) ≤
      μ.real {ω | quorumHit (nativeActivities E a concept) need m ω ≤ H} ∧
    μ.real {ω | quorumHit (nativeActivities E a concept) need m ω ≤ H} ≤
      min 1 ((∑ i, μ.real {ω | levelHit
        (fun t ω ↦ activity E.observed a t ω (concept i)) (need i) ω ≤ H}) / m) := by
  apply bounded_quorum_guard_bounds_any_start hB hH (E.observed.member a).activity.ν_pos
    (fun i ↦ G i) d guard need hG hd hg (nativeActivities E a concept)
    (nativeActivities_adapted E a concept) (nativeActivities_continuous E a concept)
    (fun ω i ↦ nativeDriver E a (.inr (.inl (concept i))) H ω)
    (fun ω i s ↦ target E.observed a s.toNNReal ω (concept i))
    (fun i ↦ boundedNativeRow E a (.inr (.inl (concept i))) (G i) H)
    (fun i ↦ boundedNativeRow_energy_le E a (.inr (.inl (concept i))) (G i) H (hbound i))
    (ae_all_iff.mpr fun i ↦ native_adapted_activity_dynamics E a (concept i) H
      (hfloor i) (hupper i))
    (ae_all_iff.mpr fun i ↦ nativeDriver_bounded E a (.inr (.inl (concept i))) (G i) H
      (native_energy_coordinate_bound E a (.inr (.inl (concept i))) (G i) (hbound i)))
    (Filter.Eventually.of_forall fun _ _ _ ↦ le_max_right _ _) hmargin hm hN

/-- 11.14.7; L724. SF9: for any Brownian filtration and finitely many
members with any nonnegative starts, positive constant norms, positive
levels and deterministic integrable nonnegative targets on [0,H], H>0,
one minus the probability that m comparisons are at or above their levels
at one time (the weak-threshold simultaneous event, not separate first
hits) is the limit of the explicit dyadic Gaussian integrals (products of
Gaussian increment densities over the never-quorum grid set), and almost
surely the weak and strict simultaneous crossings coincide; it is one
for m=0, zero for m above the member count, the scalar passage function
for one member, and the entering-state indicator at deadline zero. On
EQUATIONS' complete native learner (finite Brownian sources, activity
reflected at zero only, links and values unbounded, all II/III/D4
writers, native IV/V clocks and causal world continuing), members whose
original activity rows have constant positive norms and zero mutual
cross-products (directions may read the full state): SF10's actual
quorum probability lies within the joint whole-interval enclosure
allowance of SF9's lower and upper comparison functions. SF11: like
members give binomial bounds Q((1-ε_keep)F^[guard]) ≤ G ≤ Q(F^[need]) with
ε_keep=min{1,2exp(-d²/(8𝒱(H)))} and any guard with guard·e^{-νH} ≥ need+d,
on the comparison function and on the actual learner with the allowance;
heterogeneous members give the Poisson-binomial bounds. For arbitrarily
correlated or state-dependent adapted rows: the dependence-free endpoint
lower and hit-count upper bounds on the actual-row comparisons, and the
guarded dependence-free bound with global row bounds G_i, all at every
nonnegative entering activity. No Gaussian law is assigned to an
adapted norm and no independence of interacting activities is assumed.
Supplied steps: none. -/
@[clause "11.14" 7]
theorem result_11_14_7_L724 :
    (type_of% (@quorum_gaussian_integral_limit)) ∧
    (type_of% (@sourceMovingQuorum_closed_strict)) ∧
    (type_of% (@sourceQuorumProbability_zero)) ∧
    (type_of% (@sourceQuorumProbability_tooMany)) ∧
    (type_of% (@sourceQuorumProbability_one)) ∧
    (type_of% (@sourceQuorumProbability_initial)) ∧
    (type_of% (@native_norm_quorum_comparison)) ∧
    (type_of% (@like_quorum_guard_bounds_any_start)) ∧
    (type_of% (@native_like_quorum_bounds)) ∧
    (type_of% (@native_norm_quorum_guard_bounds_any_start)) ∧
    (type_of% (@native_adapted_quorum_comparison)) ∧
    (type_of% (@native_adapted_quorum_count_bounds)) ∧
    (type_of% (@native_bounded_quorum_guard_bounds_any_start)) :=
  ⟨@quorum_gaussian_integral_limit, @sourceMovingQuorum_closed_strict,
    @sourceQuorumProbability_zero,
    @sourceQuorumProbability_tooMany, @sourceQuorumProbability_one,
    @sourceQuorumProbability_initial, @native_norm_quorum_comparison,
    @like_quorum_guard_bounds_any_start, @native_like_quorum_bounds,
    @native_norm_quorum_guard_bounds_any_start, @native_adapted_quorum_comparison,
    @native_adapted_quorum_count_bounds, @native_bounded_quorum_guard_bounds_any_start⟩

end
end MindFormal.A724PassageConsumers
