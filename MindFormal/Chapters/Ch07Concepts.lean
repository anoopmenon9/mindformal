import MindFormal.Chapters.Ch07Concepts.GradedOddness.DurableNative
import MindFormal.Chapters.Ch07Concepts.GradedOddness.OddPair
import MindFormal.Chapters.Ch07Concepts.GradedOddness.MembershipTransfer
import MindFormal.Chapters.Ch07Concepts.FeaturePull
import MindFormal.Chapters.Ch07Concepts.FeatureReads
import MindFormal.Chapters.Ch07Concepts.WriterGrowth
import MindFormal.Chapters.Ch07Concepts.TrainingDose
import MindFormal.Chapters.Ch07Concepts.LearningControls
import MindFormal.Chapters.Ch07Concepts.SensitivityConsequences
import MindFormal.Chapters.Ch07Concepts.PerceptualConsequences
import MindFormal.Chapters.Ch07Concepts.CriterionConsequences
import MindFormal.Chapters.Ch07Concepts.DemandConsequences
import MindFormal.Chapters.Ch07Concepts.ListingConsequences
import MindFormal.Chapters.Ch07Concepts.CueCoverage
import MindFormal.Chapters.Ch07Concepts.ClassificationConsequences
import MindFormal.Chapters.Ch07Concepts.RatingConsequences
import MindFormal.Chapters.Ch07Concepts.VerificationNative
import MindFormal.Chapters.Ch07Concepts.TargetAlgebra
import MindFormal.Chapters.Ch07Concepts.Counts
import MindFormal.Chapters.Ch07Concepts.RowSolutions
import MindFormal.Chapters.Ch07Concepts.ConceptAlgebra
import MindFormal.Chapters.Ch07Concepts.ConceptRuns
import MindFormal.Chapters.Ch07Concepts.UnfedBlank
import MindFormal.Chapters.Ch08.ValueTransfer
import MindFormal.Chapters.Ch08.ValueWriter
import MindFormal.Chapters.Ch06.SymmetricPhaseLine
import MindFormal.Chapters.Ch06.ViewFlip
import MindFormal.Chapters.Ch06.Quorum
import MindTag
import MindFormal.Chapters.Ch07Concepts.L79Race
import MindFormal.Chapters.Ch07Concepts.L79Frequency
import MindFormal.Chapters.Ch07Concepts.L79SignedWriter
import MindFormal.Chapters.Ch07Concepts.FeatureWidthClauses
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
Chapter 7's statements (Concepts): every theorem tagged for a concepts entry (10.10 to 10.19, in
`derivations/07-concepts.md`), with its reading (its docstring) and its tag. The concepts chapter's
statements have their own file because `Chapters/Ch07.lean` holds the recall chapter's (RC1–RC5,
12.27–12.30) from before the fold. The proofs are beside it, in `Chapters/Ch07Concepts/`:
`TargetAlgebra` (the complete target against the rest of the pool, its margins, derivatives,
increments and share comparisons), `Counts` (the integer counts), `RowSolutions` (II's held
coholding row, both writers, solved exactly), `ConceptAlgebra` (the closed comparisons in reals) and
`ConceptRuns` (first labels, the truncation limit, the comparison bounds on the actual run and the
signed write bound). The corridor on the mind's own noise is chapter 8's `ValueTransfer`.

The entries 10.10 to 10.16 hold every part in their general scope (constant write gain, no primary
delivery, native focus unqualified or held, action-independent presentation); a theorem that uses a
hold takes it as a named hypothesis, and a theorem whose identity holds at every state of every
instance says that it uses none. The entries 10.17 to 10.19 move every part.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-! ### 10.10 -/

omit [Fintype T] [Fintype J] in
/-- 10.10 clause 1 ((CC1.1)–(CC1.3)); ORDER O28. The Claim's holds (action-independent presentation;
constant gain, no primary delivery and unqualified focus in its CT1 comparisons) are not used: these
are identities at every state of every instance. Admission-free: any instance I. Own conditions: an
input u, mode q, state s, concept i, awareness level α>0; for (CC1.2) any feature coordinate x
moving every transformed input as 𝒥_d=ψ(c_d+W_dj·x), ψ the instance's transform differentiable at
each input with derivative ψ'_d. Supplied step: none; instantaneous algebra. Conclusion. (CC1.1) the
target is [𝒥_i/(𝒥_i+ℋ_i)−g]₊, ℋ_i the floor and every other transformed input (`restLoad`); 𝒯_i>α
exactly when the margin 𝓜_i=𝒥_i−(g+α)𝒫 is positive and 𝒯_i≥α exactly when it is nonnegative; if
g+α≥1 every target is below α. (CC1.2) the held-state derivative of the margin in the feature
activity is ψ'(ℐ_i)W_ij−ϑ𝓛_j, 𝓛_j=Σ_dψ'(ℐ_d)W_dj the feature's complete outgoing pool derivative,
and the share's is (𝒫ψ'(ℐ_i)W_ij−𝒥_i𝓛_j)/𝒫². (CC1.3) the complete finite increments Δ𝓜=Δ𝒥−ϑΔ𝒫 and
Δ(𝒥/𝒫)=(𝒫Δ𝒥−𝒥Δ𝒫)/(𝒫(𝒫+Δ𝒫)). -/
@[clause "10.10" 1]
theorem result_10_10_clause_1 (I : EquationInstance N n T Λ J) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) {α : ℝ} (hα : 0 < α) :
    let σ := I.activity.σ
    let g := I.activity.g
    let Jv := assembledInputs I.drift u q s
    normalizedTarget σ g Jv i = max (Jv i / (Jv i + restLoad σ Jv i) - g) 0 ∧
    (α < normalizedTarget σ g Jv i ↔ 0 < Jv i - (g + α) * pool σ Jv) ∧
    (α ≤ normalizedTarget σ g Jv i ↔ 0 ≤ Jv i - (g + α) * pool σ Jv) ∧
    (1 ≤ g + α → normalizedTarget σ g Jv i < α) ∧
    (∀ (ψ' c W : Fin N → ℝ) (ϑ x : ℝ),
      (∀ d, HasDerivAt I.transform.ψ (ψ' d) (c d + W d * x)) →
      HasDerivAt (fun y ↦ I.transform.ψ (c i + W i * y) -
          ϑ * (σ + ∑ d, I.transform.ψ (c d + W d * y)))
        (ψ' i * W i - ϑ * ∑ d, ψ' d * W d) x ∧
      HasDerivAt (fun y ↦ I.transform.ψ (c i + W i * y) /
          (σ + ∑ d, I.transform.ψ (c d + W d * y)))
        (((σ + ∑ d, I.transform.ψ (c d + W d * x)) * (ψ' i * W i) -
            I.transform.ψ (c i + W i * x) * ∑ d, ψ' d * W d) /
          (σ + ∑ d, I.transform.ψ (c d + W d * x)) ^ 2) x) ∧
    (∀ Jx P ΔJ ΔP ϑ : ℝ, P ≠ 0 → P + ΔP ≠ 0 →
      ((Jx + ΔJ) - ϑ * (P + ΔP)) - (Jx - ϑ * P) = ΔJ - ϑ * ΔP ∧
      (Jx + ΔJ) / (P + ΔP) - Jx / P = (P * ΔJ - Jx * ΔP) / (P * (P + ΔP))) := by
  intro σ g Jv
  have hJ : ∀ j, 0 ≤ Jv j := fun j ↦ I.transform.nonneg _
  have hP : 0 < pool σ Jv := pool_pos σ Jv I.activity.σ_pos hJ
  refine ⟨target_eq_rest σ g Jv i, (target_margin_iff Jv i hP hα).1,
    (target_margin_iff Jv i hP hα).2, fun h ↦ target_lt_of_required Jv i I.activity.σ_pos hJ hα h,
    fun ψ' c W ϑ x hψ ↦ ⟨feature_margin_hasDerivAt I.transform.ψ ψ' c W i σ ϑ x hψ, ?_⟩,
    fun Jx P ΔJ ΔP ϑ hP hP' ↦ margin_share_increment Jx P ΔJ ΔP ϑ hP hP'⟩
  have h : ∀ d, HasDerivAt (fun y ↦ I.transform.ψ (c d + W d * y)) (ψ' d * W d) x := fun d ↦ by
    have hl : HasDerivAt (fun y ↦ c d + W d * y) (W d) x := by
      simpa using ((hasDerivAt_id x).const_mul (W d)).const_add (c d)
    exact (hψ d).comp x hl
  have hpos : σ + ∑ d, I.transform.ψ (c d + W d * x) ≠ 0 :=
    (add_pos_of_pos_of_nonneg I.activity.σ_pos
      (Finset.sum_nonneg fun d _ ↦ I.transform.nonneg _)).ne'
  exact (margin_share_hasDerivAt (fun d y ↦ I.transform.ψ (c d + W d * y)) (fun d ↦ ψ' d * W d) i
    σ ϑ x h hpos).2

/-- 10.10 clause 2 ((CC1.G1)–(CC1.G2)); ORDER O28. Every part moving: the run is the mind's own,
both writers, value learning and native attention inside it (the Claim's holds belong to its CT1
comparisons, not to this function). Admission-and-adapter: an experiment on the mind's own noise (an
admitted instance whose amplitude reads its state, input and focus, with its ground, world and
square-integrable start) and its run on the mind's own driver on every draw. Own conditions: any
path event Q of the complete run (arrival, first arrival, joint holding or any other). Supplied
step: none. Conclusion: the chance of Q is the limit over the truncation levels k (radius and input
clamp each k beyond the experiment's) of the chance that level k's exit is at or beyond the horizon
and level k's run (driven by that truncation's own driver; through the horizon it is the
truncation's reflected solution with the native switches) has Q: 𝔓_Q(H)=lim_k Pr(t_k ≥ H, Q(level
k's run)), with no transition kernel, closure or independence assumed. -/
@[clause "10.10" 2]
theorem result_10_10_clause_2 (E : StateExperiment Ω N n T Λ J)
    (Q : PhysicalGlobalData N n T Λ → Prop) :
    Tendsto (fun k : ℕ ↦ E.ground.μ {ω | (E.horizon : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω ∧
        Q ((E.level k).toNoise.data.toPhysicalNoiseData.globalData ω)}) atTop
      (𝓝 (E.ground.μ {ω | Q (E.own.data.toPhysicalNoiseData.globalData ω)})) :=
  E.own_event_limit Q

/-- 10.10 clause 4 (the three observables); ORDER O30. Every part moving: the run on the mind's own
noise. Admission-and-adapter: an experiment on the mind's own noise and its run on the mind's own
driver. Own conditions: the concepts tested, J_con, any finite set of contents c(ι) under a declared
priority (the order of ι, a convention for the read and not an attention mechanism), an awareness
level α and a deadline H. Supplied step: none; pathwise on every draw z, and a chance identity under
the experiment's probability. Conclusion, with t_k the first time concept k's activity reaches α
(`awarenessTime`): arrival t_k ≤ H is some time of [0,H] at or above α; the non-exclusive first
arrival t_k=min_{ℓ∈J_con}t_ℓ ≤ H is exactly t_k ≤ H with t_k ≤ t_ℓ for every concept ℓ of J_con;
some concept holds the exclusive first label by H exactly when some concept of J_con arrives by H,
and at most one holds it, so the exclusive labels partition the arrivals on every draw and their
chances sum to the chance that some concept of J_con arrives by H, the rest being the no-arrival
mass; t_k=0 exactly when k starts aware, and when some concept of J_con starts aware the exclusive
first label is exactly the highest-priority initially aware concept and the non-exclusive read
holds exactly for the initially aware concepts; and joint holding of contents i and ℓ on [H₀,H₁]
(H₀ ≤ H₁) is the two infima inf_{[H₀,H₁]}x_i ≥ α and inf_{[H₀,H₁]}x_ℓ ≥ α, exactly both activities
at least α throughout. -/
@[clause "10.10" 4]
theorem result_10_10_clause_4 (E : StateExperiment Ω N n T Λ J) {ι : Type*} [Fintype ι]
    [LinearOrder ι] (c : ι → Fin N) (α : ℝ) (H : ℝ≥0) :
    let S := E.own.data.toPhysicalNoiseData
    let τ := fun z k ↦ awarenessTime S (c k) α z
    (∀ z,
      (∀ k, τ z k ≤ (H : ℝ≥0∞) ↔
        ∃ t ∈ Icc 0 (H : ℝ), α ≤ mindActivity ((S.globalData z).state t) (c k)) ∧
      (∀ k, (τ z k = ⨅ ℓ, τ z ℓ ∧ τ z k ≤ (H : ℝ≥0∞)) ↔
        (τ z k ≤ (H : ℝ≥0∞) ∧ ∀ ℓ, τ z k ≤ τ z ℓ)) ∧
      ((∃ k, exclusiveFirst (τ z) (H : ℝ≥0∞) k) ↔
        ∃ k, ∃ t ∈ Icc 0 (H : ℝ), α ≤ mindActivity ((S.globalData z).state t) (c k)) ∧
      (∀ k k', exclusiveFirst (τ z) (H : ℝ≥0∞) k → exclusiveFirst (τ z) (H : ℝ≥0∞) k' → k = k') ∧
      (∀ k, τ z k = 0 ↔ α ≤ mindActivity ((S.globalData z).state 0) (c k)) ∧
      ((∃ ℓ, α ≤ mindActivity ((S.globalData z).state 0) (c ℓ)) → ∀ k,
        (exclusiveFirst (τ z) (H : ℝ≥0∞) k ↔ α ≤ mindActivity ((S.globalData z).state 0) (c k) ∧
          ∀ ℓ, ℓ < k → mindActivity ((S.globalData z).state 0) (c ℓ) < α) ∧
        ((τ z k ≤ (H : ℝ≥0∞) ∧ ∀ ℓ, τ z k ≤ τ z ℓ) ↔
          α ≤ mindActivity ((S.globalData z).state 0) (c k))) ∧
      (∀ (i ℓ : Fin N) (H0 H1 : ℝ), H0 ≤ H1 →
        ((α ≤ ⨅ t : Icc H0 H1, mindActivity ((S.globalData z).state t) i ∧
            α ≤ ⨅ t : Icc H0 H1, mindActivity ((S.globalData z).state t) ℓ) ↔
          ∀ t ∈ Icc H0 H1, α ≤ mindActivity ((S.globalData z).state t) i ∧
            α ≤ mindActivity ((S.globalData z).state t) ℓ))) ∧
    ∑ k, S.μ.real {z | exclusiveFirst (τ z) (H : ℝ≥0∞) k} =
      S.μ.real {z | ∃ k, τ z k ≤ (H : ℝ≥0∞)} := by
  intro S τ
  have hz : ∀ z k, τ z k = 0 ↔ α ≤ mindActivity ((S.globalData z).state 0) (c k) := by
    intro z k
    have h := awarenessTime_le_iff S (c k) α z 0
    simp only [ENNReal.coe_zero, nonpos_iff_eq_zero, NNReal.coe_zero, Icc_self,
      mem_singleton_iff, exists_eq_left] at h
    exact h
  have hcont : ∀ z (i : Fin N), Continuous fun t ↦ mindActivity ((S.globalData z).state t) i :=
    fun z i ↦ (continuous_apply _).comp (S.globalData z).state.continuous
  refine ⟨fun z ↦ ⟨fun k ↦ awarenessTime_le_iff S (c k) α z H, fun k ↦ ?_, ?_,
    fun k k' hk hk' ↦ exclusiveFirst_unique (τ z) _ hk hk', hz z, fun h0 k ↦ ?_,
    fun i ℓ H0 H1 h01 ↦ ?_⟩, ?_⟩
  · constructor
    · rintro ⟨he, hH⟩; exact ⟨hH, fun ℓ ↦ he ▸ iInf_le _ ℓ⟩
    · rintro ⟨hH, hle⟩; exact ⟨le_antisymm (le_iInf hle) (iInf_le _ k), hH⟩
  · rw [exists_exclusiveFirst_iff]
    exact exists_congr fun k ↦ awarenessTime_le_iff S (c k) α z H
  · obtain ⟨ℓ0, hℓ0⟩ := h0
    have hlab := initially_aware_labels (τ z) (H : ℝ≥0∞) ⟨ℓ0, (hz z ℓ0).2 hℓ0⟩ k
    refine ⟨hlab.1.trans ⟨fun ⟨h1, h2⟩ ↦ ⟨(hz z k).1 h1, fun ℓ hℓ ↦ ?_⟩,
      fun ⟨h1, h2⟩ ↦ ⟨(hz z k).2 h1, fun ℓ hℓ h ↦ ?_⟩⟩, hlab.2.trans (hz z k)⟩
    · by_contra hc; push Not at hc; exact h2 ℓ hℓ ((hz z ℓ).2 hc)
    · exact absurd ((hz z ℓ).1 h) (not_le.2 (h2 ℓ hℓ))
  · exact (and_congr (holding_iff_inf h01 (hcont z i).continuousOn α)
      (holding_iff_inf h01 (hcont z ℓ).continuousOn α)).trans
      ⟨fun h t ht ↦ ⟨h.1 t ht, h.2 t ht⟩, fun h ↦ ⟨fun t ht ↦ (h t ht).1, fun t ht ↦ (h t ht).2⟩⟩
  · have : IsProbabilityMeasure S.μ := E.ground.probability
    exact exclusive_partition S.μ (fun k z ↦ τ z k) (fun k ↦ awarenessTime_measurable S (c k) α) H

/-- 10.10 clause 7 ((CC1.7)); ORDER O28. Every part moving: both writers, value learning and native
attention continue in the run, whose complete target is enclosed. Admission-and-adapter: an
experiment on the mind's own noise and its run on the mind's own driver. Own conditions: a content
i, deadline H and level a; deterministic target functions lo ≤ hi (interval integrable) and a
measurable event G with failure at most ε on which, before the first actual hit of a, the actual
complete target of i stays between them (`StoppedTargetPathEnclosure`, CC1.1's target with every
writer moving). Supplied step: none. Conclusion: with 𝔉[c] the chance that 11.11's reflected
comparison with target c, the actual start and exactly the mind's own activity innovation reaches a
by H, the arrival chance of i is at least max(𝔉[0], 𝔉[lo]−ε) and at most min(𝔉[1−g], 𝔉[hi]+ε):
[𝔉^lo[𝒯⁻]−ε_H]₊ ≤ Pr(t_i ≤ H) ≤ min{1, 𝔉^hi[𝒯⁺]+ε_H}. -/
@[clause "10.10" 7]
theorem result_10_10_clause_7 (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (i : Fin N) {a ε : ℝ}
    (lo hi : ℝ → ℝ) (hlo : IntervalIntegrable lo volume 0 H)
    (hhi : IntervalIntegrable hi volume 0 H) (G : Set Ω) (hG : MeasurableSet G)
    (hfail : E.own.data.μ.real Gᶜ ≤ ε)
    (enclosure : StoppedTargetPathEnclosure E.own.data.toPhysicalNoiseData H G i a lo hi) :
    let S := E.own.data.toPhysicalNoiseData
    let F := fun (c : ℝ → ℝ) (hc : IntervalIntegrable c volume 0 H) ↦
      S.μ.real {z | scalarHit a (actualScalarOUPath S H i c hc z)}
    let P := S.μ.real {z | ∃ t ∈ Icc 0 (H : ℝ), a ≤ mindActivity ((S.globalData z).state t) i}
    max (F (fun _ ↦ 0) intervalIntegrable_const) (F lo hlo - ε) ≤ P ∧
      P ≤ min (F (fun _ ↦ 1 - S.data.activity.g) intervalIntegrable_const) (F hi hhi + ε) :=
  result_11_11_clause_1_general E.own H i lo hi hlo hhi G hG hfail enclosure

/-- 10.10 clause 9 ((CC1.9)); ORDER O30. Every part moving: the reference is the full-learning
continuation (both writers, values, traces and native modes in it; no omitted drift in the
allowance). Admission-and-adapter: a learning application on the mind's own noise (its verified
continuing reference of every draw and its corridor control), the truncation containing the corridor
(`hC`) and the input known within its bound (`hεu`). Own conditions: an awareness level α. Supplied
step: none. Conclusion: on one measurable event of mass at least 1−ε_H, on which the run is the
mind's run on its own noise through H almost surely, the full state stays within
𝓔_H=2(d₀+d_w+K(Δ_u+Δ_q))e^{2KH} of the reference in the sup norm at every time of [0,H]
(sup_{t≤H}‖s(t)−s̄(t)‖_∞ ≤ 𝓔_H: activities, relations, values and traces, every coordinate); there a
reference activity above α+𝓔_H at t gives actual awareness at t (arrival), a reference below α−𝓔_H
throughout [0,H] gives no arrival by H, a reference above α+𝓔_H at t with every rival below α−𝓔_H
on [0,t] gives the content aware at t with every rival below α on [0,t] (the first-label
certificate), and two reference infima above α+𝓔_H on [H₀,H₁] give both contents aware throughout
(joint holding). None of these curves is asserted to be the actual mean. -/
@[clause "10.10" 9]
theorem result_10_10_clause_9 (S : StateLearning Ω N n T Λ J) (hC : S.Contained)
    (hεu : S.control.εu = 0) (α : ℝ) :
    let E := S.run.control.error
    let x := fun z i t ↦ S.run.coordinate z (.inr (.inl i)) t
    let xr := fun z i t ↦ S.run.refCoordinate z (.inr (.inl i)) t
    MeasurableSet S.run.good ∧ 1 - S.run.control.failure ≤ S.run.data.μ.real S.run.good ∧
    (∀ᵐ z ∂S.run.data.μ, z ∈ S.run.good → S.experiment.OnOwnNoise z S.horizon) ∧
    ∀ z ∈ S.run.good,
      (∀ t ∈ Icc 0 (S.horizon : ℝ),
        ‖(S.run.data.toPhysicalNoiseData.globalData z).state t -
          (S.reference z).path.IccExtend S.horizon.coe_nonneg t‖ ≤ E ∧
        ∀ j, |S.run.coordinate z j t - S.run.refCoordinate z j t| ≤ E) ∧
      (∀ i, ∀ t ∈ Icc 0 (S.horizon : ℝ), |x z i t - xr z i t| ≤ E) ∧
      (∀ i, ∀ t ∈ Icc 0 (S.horizon : ℝ), α + E < xr z i t → α < x z i t) ∧
      (∀ i, (∀ t ∈ Icc 0 (S.horizon : ℝ), xr z i t < α - E) →
        ∀ t ∈ Icc 0 (S.horizon : ℝ), x z i t < α) ∧
      (∀ i, ∀ t ∈ Icc 0 (S.horizon : ℝ), α + E < xr z i t →
        (∀ ℓ, ℓ ≠ i → ∀ s ∈ Icc 0 t, xr z ℓ s < α - E) →
        α < x z i t ∧ ∀ ℓ, ℓ ≠ i → ∀ s ∈ Icc 0 t, x z ℓ s < α) ∧
      (∀ i ℓ (H0 H1 : ℝ), Icc H0 H1 ⊆ Icc 0 (S.horizon : ℝ) →
        (∀ t ∈ Icc H0 H1, α + E < xr z i t ∧ α + E < xr z ℓ t) →
        ∀ t ∈ Icc H0 H1, α < x z i t ∧ α < x z ℓ t) := by
  intro E x xr
  obtain ⟨hm, hp, hown, htube⟩ := S.own_tube hC hεu
  have hd : ∀ z ∈ S.run.good, ∀ i, ∀ t ∈ Icc 0 (S.horizon : ℝ), |x z i t - xr z i t| ≤ E :=
    fun z hz i t ht ↦ (htube z hz t ht).2 _
  refine ⟨hm, hp, hown, fun z hz ↦ ⟨fun t ht ↦ htube z hz t ht, hd z hz, fun i t ht h ↦ ?_,
    fun i h t ht ↦ ?_, fun i t ht h hr ↦ ⟨?_, fun ℓ hℓ s hs ↦ ?_⟩,
    fun i ℓ H0 H1 hsub h t ht ↦ ⟨?_, ?_⟩⟩⟩
  · have := abs_le.mp (hd z hz i t ht); linarith
  · have := abs_le.mp (hd z hz i t ht); linarith [h t ht]
  · have := abs_le.mp (hd z hz i t ht); linarith
  · have hs' : s ∈ Icc 0 (S.horizon : ℝ) := ⟨hs.1, hs.2.trans ht.2⟩
    have := abs_le.mp (hd z hz ℓ s hs'); linarith [hr ℓ hℓ s hs]
  · have := abs_le.mp (hd z hz i t (hsub ht)); linarith [(h t ht).1]
  · have := abs_le.mp (hd z hz ℓ t (hsub ht)); linarith [(h t ht).2]

/-- 10.10 clause 10 ((CC1.10) and the acquired signs); ORDER O28. The Claim's holds (constant gain,
no primary delivery and unqualified focus in its CT1 comparisons) enter only the evaluated
preparations, which are CT1's acquired banks read in the noise-free comparison; the difference
identities hold for any two complete protocols. Admission-free: reals. Own conditions: as displayed.
Supplied step: none. Conclusion: (CC1.10) on positive branches the second concept's target changes
by (ℋΔ𝒥−𝒥Δℋ)/((𝒥+ℋ)(𝒥+ℋ+Δ𝒥+Δℋ)), and holding its numerator while adding load Δℋ lowers its share by
exactly 𝒥Δℋ/(𝒫(𝒫+Δℋ)); help: a coholding block's share ϱ_ℓ𝒮/(K+𝒮Σϱ) (K=σ+Σe) has derivative
ϱ_ℓK/(K+𝒮Σϱ)²>0 in the acquired group's activity 𝒮; the evaluated preparations (g=1/10, σ=17/1000,
links 1/10): helping, the second whole at α=1/50 has target 0 with the first whole at 1/1000 and
9/160 at 3/100; harming, the second pair's whole has target 37/630 with the first whole at 1/1000
and 1/70 at 1/20, where the first whole's target is 3/70. -/
@[clause "10.10" 10]
theorem result_10_10_clause_10 :
    (∀ J H ΔJ ΔH g : ℝ, J + H ≠ 0 → J + H + ΔJ + ΔH ≠ 0 →
      ((J + ΔJ) / (J + H + ΔJ + ΔH) - g) - (J / (J + H) - g) =
        (H * ΔJ - J * ΔH) / ((J + H) * (J + H + ΔJ + ΔH))) ∧
    (∀ J P ΔH : ℝ, P ≠ 0 → P + ΔH ≠ 0 → J / P - J / (P + ΔH) = J * ΔH / (P * (P + ΔH))) ∧
    (∀ ϱ K R Sv : ℝ, 0 < ϱ → 0 < K → 0 ≤ R → 0 ≤ Sv →
      HasDerivAt (fun S' ↦ ϱ * S' / (K + S' * R)) (ϱ * K / (K + Sv * R) ^ 2) Sv ∧
        0 < ϱ * K / (K + Sv * R) ^ 2) ∧
    (max ((1 / 10 : ℝ) * (1 / 1000 + 1 / 50) /
        (17 / 1000 + 3 * ((1 / 10) * (1 / 1000 + 1 / 50))) - 1 / 10) 0 = 0 ∧
      max ((1 / 10 : ℝ) * (3 / 100 + 1 / 50) /
        (17 / 1000 + 3 * ((1 / 10) * (3 / 100 + 1 / 50))) - 1 / 10) 0 = 9 / 160) ∧
    (max ((1 / 250 : ℝ) / (17 / 1000 + 2 * (1 / 250) + 2 * ((1 / 10) * (1 / 1000))) - 1 / 10) 0 =
        37 / 630 ∧
      max ((1 / 250 : ℝ) / (17 / 1000 + 2 * (1 / 250) + 2 * ((1 / 10) * (1 / 20))) - 1 / 10) 0 =
        1 / 70 ∧
      max ((1 / 10 : ℝ) * (1 / 20) / (17 / 1000 + 2 * (1 / 250) + 2 * ((1 / 10) * (1 / 20))) -
        1 / 10) 0 = 3 / 70) := by
  refine ⟨fun J H ΔJ ΔH g h0 h1 ↦ help_harm_difference J H ΔJ ΔH g h0 h1,
    fun J P ΔH hP hP' ↦ load_suppression J P ΔH hP hP', fun ϱ K R Sv hϱ hK hR hS ↦ ⟨?_, ?_⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩⟩
  · have hden : K + Sv * R ≠ 0 := by positivity
    have h1 : HasDerivAt (fun S' ↦ ϱ * S') ϱ Sv := by
      simpa using (hasDerivAt_id Sv).const_mul ϱ
    have h2 : HasDerivAt (fun S' ↦ K + S' * R) R Sv := by
      simpa using ((hasDerivAt_id Sv).mul_const R).const_add K
    refine (h1.fun_div h2 hden).congr_deriv ?_
    field_simp
    ring
  · have : 0 < K + Sv * R := by positivity
    positivity

omit [Fintype T] [Fintype J] in
/-- 10.10 clause 12 ((CC1.11), the Derivation's arrival time, CT3's cost); ORDER O28. The Claim's
holds are not used: a noise-free continuation of I, the held-target reference and an instantaneous
bound at any state. Admission-free: any instance I for the cost; reals otherwise. Own conditions:
for the retention test a continuous path x on [t₀,t₀+d] solving I's noise-free equation
x(t)=x(t₀)+∫_{t₀}^tν(𝒯̄−x) with an interval-integrable complete target 𝒯̄ (the full deterministic
continuation, both writers in 𝒯̄); for the reference ν>0 and x⁰<α<𝒯; for the cost an input, mode,
state and a nonempty set of contents each with target at least α>0. Supplied step: none. Conclusion:
(CC1.11) x(t₀+d)=e^{−νd}x(t₀)+ν∫_0^de^{−ν(d−z)}𝒯̄(t₀+z)dz, so the retention test is the infimum of
this convolution at least α; the held-target reference x̄(t)=𝒯+(x⁰−𝒯)e^{−νt} reaches α exactly at
t_ref=ν⁻¹log((𝒯−x⁰)/(𝒯−α)) and is at least α exactly from then on; and N_held(g+α)<1 for the N_held
contents held at α (wholes and members alike): the necessary, not sufficient, cost. -/
@[clause "10.10" 12]
theorem result_10_10_clause_12 (I : EquationInstance N n T Λ J) :
    (∀ (ν t0 d : ℝ) (x Tg : ℝ → ℝ), 0 ≤ d → ContinuousOn x (Icc t0 (t0 + d)) →
      IntervalIntegrable Tg volume t0 (t0 + d) →
      (∀ t ∈ Icc t0 (t0 + d), x t = x t0 + ∫ w in t0..t, ν * (Tg w - x w)) →
      x (t0 + d) = Real.exp (-(ν * d)) * x t0 +
        ν * ∫ w in (0:ℝ)..d, Real.exp (-(ν * (d - w))) * Tg (t0 + w)) ∧
    (∀ ν Tg x0 α : ℝ, 0 < ν → x0 < α → α < Tg →
      referenceActivity ν Tg x0 (passageTime ν Tg x0 α) = α ∧
      ∀ t, α ≤ referenceActivity ν Tg x0 t ↔ passageTime ν Tg x0 α ≤ t) ∧
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (S : Finset (Fin N)) (α : ℝ), 0 < α →
      (∀ i ∈ S, α ≤ normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q s) i) →
      (S.card : ℝ) * (I.activity.g + α) < 1) := by
  refine ⟨fun ν t0 d x Tg hd hx hT heq ↦ ?_, fun ν Tg x0 α hν h0 h1 ↦
    ⟨referenceActivity_at_passage hν h0 h1, fun t ↦ qualification_iff hν h0 h1⟩,
    fun u q s S α hα hall ↦ ?_⟩
  · have h := segment_linear_local hd x (fun _ ↦ ν) (fun w ↦ ν * Tg w) hx intervalIntegrable_const
      (hT.const_mul ν) (fun t ht ↦ by
        rw [heq t ht]; congr 1
        exact intervalIntegral.integral_congr fun w _ ↦ by ring)
    rw [h]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [mul_add, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    congr 1
    · rw [show -(d * ν) = -(ν * d) by ring]
    · refine intervalIntegral.integral_congr fun w _ ↦ ?_
      rw [show -(ν * (d - w)) = -(d * ν) + w * ν by ring, Real.exp_add]
      ring
  · set Jv := assembledInputs I.drift u q s
    have hJ : ∀ j, 0 ≤ Jv j := fun j ↦ I.transform.nonneg _
    have hP : 0 < pool I.activity.σ Jv := pool_pos _ Jv I.activity.σ_pos hJ
    have hi : ∀ i ∈ S, (I.activity.g + α) ≤ Jv i / pool I.activity.σ Jv := by
      intro i hiS
      have h := hall i hiS
      unfold normalizedTarget at h
      rcases le_total (Jv i / pool I.activity.σ Jv - I.activity.g) 0 with h0 | h0
      · rw [max_eq_right h0] at h; linarith
      · rw [max_eq_left h0] at h; linarith
    have hsum : ∑ i ∈ S, Jv i / pool I.activity.σ Jv < 1 := by
      rw [← Finset.sum_div, div_lt_one hP]
      have : ∑ i ∈ S, Jv i ≤ ∑ j, Jv j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ hJ j
      simp only [pool]; linarith [I.activity.σ_pos]
    calc (S.card : ℝ) * (I.activity.g + α) = ∑ i ∈ S, (I.activity.g + α) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, Jv i / pool I.activity.σ Jv := Finset.sum_le_sum hi
      _ < 1 := hsum

/-- 10.10 clause 13 ((CC1.12)–(CC1.13)); ORDER O28. Every part held in the named common-rate
comparison, by its own conditions: the read's feature activities and raw-input branches fixed, CT1's
carried rows at a common rate Ω (constant gain, no primary delivery, focus unqualified; the row from
zero W^{(𝔫)}=W^∞(1−e^{−Md𝔫ℓ}) is 10.16 clause 1), so 𝒥^{(𝔫)}=𝒥⁰+𝒮_iz_𝔫 and ℋ^{(𝔫)}=ℋ⁰+𝒮_oz_𝔫 with
z_𝔫=1−e^{−Ω𝔫ℓ}. Admission-free: reals. Own conditions: Ω>0, ℓ>0. Supplied step: none. Conclusion:
the support test (1−ϑ)𝒥^{(𝔫)}>ϑℋ^{(𝔫)} is 𝒢z_𝔫>𝒟 with the initial deficit 𝒟=ϑℋ⁰−(1−ϑ)𝒥⁰ and the net
learned margin 𝒢=(1−ϑ)𝒮_i−ϑ𝒮_o; for 0 ≤ 𝒟<𝒢 the first strictly supporting count is exactly
1+⌊log(𝒢/(𝒢−𝒟))/(Ωℓ)⌋ (floor-plus-one at an integer boundary), for 𝒢 ≤ 𝒟 none passes (infinity), and
an already positive margin (𝒟<0) has count zero. A clearance γ uses ϑ=g+α+γ in the same calculation.
-/
@[clause "10.10" 13]
theorem result_10_10_clause_13 {ϑ Ω ℓ J0 H0 Si So : ℝ} (hΩ : 0 < Ω) (hℓ : 0 < ℓ) :
    let z := fun k : ℕ ↦ 1 - Real.exp (-(Ω * k * ℓ))
    let D := ϑ * H0 - (1 - ϑ) * J0
    let G := (1 - ϑ) * Si - ϑ * So
    (∀ k : ℕ, ϑ * (H0 + So * z k) < (1 - ϑ) * (J0 + Si * z k) ↔ D < G * z k) ∧
    (0 ≤ D → D < G → ∀ k : ℕ,
      (D < G * z k ↔ ⌊Real.log (G / (G - D)) / (Ω * ℓ)⌋₊ + 1 ≤ k)) ∧
    (0 ≤ D → G ≤ D → ∀ k : ℕ, ¬ D < G * z k) ∧
    (D < 0 → D < G * z 0) := by
  intro z D G
  have h := saturating_count (G := G) (D := D) hΩ hℓ
  refine ⟨fun k ↦ ⟨fun h1 ↦ by simp only [D, G]; nlinarith, fun h1 ↦ by
    simp only [D, G] at h1; nlinarith⟩, h.1, h.2.1, h.2.2⟩

/-- 10.10 clause 14 (the seed and the read); ORDER O28. The Claim's holds belong to CT1's seed
certificate, whose chance is the given lower bound. Admission-free: any probability space. Own
conditions: measurable seed and read events, the seed's chance at least 𝔓_seed, and a uniform
conditional read success: the read fails on at most the fraction ε_read ≤ 1 of the seed event.
Supplied step: none. Conclusion: the joint chance is at least 𝔓_seed(1−ε_read); without the uniform
conditional certificate only the joint-event subtraction Pr(seed)−Pr(read fails) is justified. -/
@[clause "10.10" 14]
theorem result_10_10_clause_14 {Ω' : Type*} [MeasurableSpace Ω'] (μ : Measure Ω')
    [IsProbabilityMeasure μ] {Seed Read : Set Ω'} (hR : MeasurableSet Read) {pseed εread : ℝ}
    (hp : pseed ≤ μ.real Seed) (hε : εread ≤ 1)
    (hcond : μ.real (Seed \ Read) ≤ εread * μ.real Seed) :
    pseed * (1 - εread) ≤ μ.real (Seed ∩ Read) ∧
      μ.real Seed - μ.real Readᶜ ≤ μ.real (Seed ∩ Read) := by
  have hsplit : μ.real Seed = μ.real (Seed ∩ Read) + μ.real (Seed \ Read) :=
    (measureReal_inter_add_sdiff (s := Seed) hR).symm
  refine ⟨?_, ?_⟩
  · have h0 : 0 ≤ 1 - εread := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hp h0]
  · have : μ.real (Seed \ Read) ≤ μ.real Readᶜ := measureReal_mono (fun ω hω ↦ hω.2)
    linarith

/-! ### 10.11 -/

/-- 10.11 clause 1 ((CC2.1) and the membership read); ORDER O28. The Claim's holds (constant gain
and no primary delivery in the CT1 example; value-dependent input and attention held in the target
comparisons) are the comparison's own: feature activities vary as coordinates on a held ReLU branch.
Admission-free: reals. Own conditions: as displayed. Supplied step: none. Conclusion: on a ReLU
branch with every receiver's raw input positive, feature changes Δx move the complete pool by
Σ_j𝓛_jΔx_j with 𝓛_j=Σ_dW_dj the feature's complete column charge, so the evocation function is
[(ℐ⁰+ΣW_ijΔx_j)/(𝒫₀+Δ𝒫^direct+Σ𝓛_jΔx_j)−g]₊; a change raises a positive share exactly when
𝒫⁰Δ𝒥−𝒥⁰Δ𝒫>0; raising only the concept's own transformed input by Δ𝒥 raises its share by
ℋΔ𝒥/(𝒫(𝒫+Δ𝒥)); adding only rival input Δℋ lowers it by 𝒥Δℋ/(𝒫(𝒫+Δℋ)); and a constant-target
reference from x⁰ has x(H)=x⁰e^{−νH}+𝒯(1−e^{−νH}), so its membership at H (x(H) ≥ α) is exactly 𝒯 ≥
(α−x⁰e^{−νH})/(1−e^{−νH}) for ν,H>0. -/
@[clause "10.11" 1]
theorem result_10_11_clause_1 :
    (∀ {K M : ℕ} (σ : ℝ) (I0 c : Fin K → ℝ) (W : Fin K → Fin M → ℝ) (Δx : Fin M → ℝ),
      σ + ∑ d, (I0 d + c d + ∑ j, W d j * Δx j) =
        (σ + ∑ d, I0 d) + ∑ d, c d + ∑ j, (∑ d, W d j) * Δx j) ∧
    (∀ J0 J1 P0 P1 : ℝ, 0 < P0 → 0 < P1 →
      (0 < J1 / P1 - J0 / P0 ↔ 0 < P0 * (J1 - J0) - J0 * (P1 - P0))) ∧
    (∀ J H ΔJ : ℝ, J + H ≠ 0 → J + H + ΔJ ≠ 0 →
      (J + ΔJ) / (J + H + ΔJ) - J / (J + H) = H * ΔJ / ((J + H) * (J + H + ΔJ))) ∧
    (∀ J P ΔH : ℝ, P ≠ 0 → P + ΔH ≠ 0 → J / P - J / (P + ΔH) = J * ΔH / (P * (P + ΔH))) ∧
    (∀ ν Tg x0 H : ℝ, referenceActivity ν Tg x0 H =
      x0 * Real.exp (-ν * H) + Tg * (1 - Real.exp (-ν * H))) ∧
    (∀ ν Tg x0 H α : ℝ, 0 < ν → 0 < H →
      (α ≤ referenceActivity ν Tg x0 H ↔
        (α - x0 * Real.exp (-ν * H)) / (1 - Real.exp (-ν * H)) ≤ Tg)) := by
  refine ⟨fun σ I0 c W Δx ↦ ?_, fun J0 J1 P0 P1 h0 h1 ↦ (share_change_sign h0 h1).1,
    fun J H ΔJ h0 h1 ↦ own_gain J H ΔJ h0 h1, fun J P ΔH h0 h1 ↦ load_suppression J P ΔH h0 h1,
    fun ν Tg x0 H ↦ by simp only [referenceActivity]; ring, fun ν Tg x0 H α hν hH ↦ ?_⟩
  · simp only [Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    ring
  · have he : Real.exp (-ν * H) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    rw [div_le_iff₀ (by linarith)]
    simp only [referenceActivity]
    constructor <;> intro h <;> nlinarith

/-- 10.11 clause 4 ((CC2.4)); ORDER O28. The Claim's holds are the comparison's: specified feature
changes on one unchanged ReLU branch whose effects add at the read (each change j adds its complete
margin gain 𝒢_j=(W_ij−ϑ𝓛_j)Δx_j−ϑΔ𝒫_j^direct). Admission-free: reals. Own conditions: a deficit
𝒟=−𝓜⁰ ≥ 0 and the positive gains sorted in decreasing order. Supplied step: none. Conclusion: some
set of m changes clears the target strictly exactly when the m largest gains do (a largest-sum set
of size m consists of the m largest), so the least clearing count is min{m: Σ_{j≤m}𝒢_{(j)}>𝒟}
(infinity if the list is insufficient); with equal gains 𝒢>0 it is 1+⌊𝒟/𝒢⌋. -/
@[clause "10.11" 4]
theorem result_10_11_clause_4 :
    (∀ {K : ℕ} (g : Fin K → ℝ), Antitone g → ∀ (D : ℝ) {m : ℕ}, m ≤ K →
      ((∃ S : Finset (Fin K), S.card = m ∧ D < ∑ j ∈ S, g j) ↔
        D < ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ (j : ℕ) < m), g j)) ∧
    (∀ G D : ℝ, 0 < G → 0 ≤ D → ∀ m : ℕ, D < m * G ↔ ⌊D / G⌋₊ + 1 ≤ m) :=
  ⟨fun g hg D _ hm ↦ sorted_count_iff g hg D hm, fun _ _ hG hD m ↦ equal_gain_count hG hD m⟩

/-- 10.11 clause 5 (the graded-sequence test); ORDER O30. Every part moving: the deterministic
continuations are the full-learning ones (both writers in each complete target 𝒯̄); on the actual
run they are the corridor's references. Admission-and-adapter: a learning application on the mind's
own noise, the truncation containing the corridor (`hC`) and the input known within its bound
(`hεu`). Own conditions: an awareness level α and a specified sequence, a finite list of
requirements k, each a content and an interval [a_k,b_k] ⊆ [0,H], retained (the thought held
throughout) or reached (the next thought arriving within it). Supplied step: none. Conclusion: for
any deterministic continuations solving I's noise-free equation x(t)=x(a_k)+∫ν(𝒯̄−x) on each
interval (𝒯̄ interval integrable), the tests, (CC1.11)'s convolution e^{−νd}x(a_k)+ν∫_0^de^{−ν(d−z)}
𝒯̄(a_k+z)dz at least α at every elapsed time of a retained requirement and at some elapsed time of a
reached one, are necessary and sufficient for the sequence's stated retention and arrivals; and
on one event of mass at least 1−ε_H, on which the run is the mind's run on its own noise, the tests
with shifted margins are sufficient for the noisy counterpart: a reference above α+𝓔_H throughout
a retained interval gives the actual activity above α throughout it, and a reference above α+𝓔_H
at a time of a reached interval gives the actual activity above α at a time of it. -/
@[clause "10.11" 5]
theorem result_10_11_clause_5 (S : StateLearning Ω N n T Λ J) (hC : S.Contained)
    (hεu : S.control.εu = 0) (α : ℝ) {K : ℕ} (who : Fin K → Fin N) (a b : Fin K → ℝ)
    (hab : ∀ k, Icc (a k) (b k) ⊆ Icc 0 (S.horizon : ℝ)) :
    (∀ (ν : ℝ) (x Tg : Fin N → ℝ → ℝ) (retain : Fin K → Prop), (∀ k, a k ≤ b k) →
      (∀ k, ContinuousOn (x (who k)) (Icc (a k) (b k))) →
      (∀ k, IntervalIntegrable (Tg (who k)) volume (a k) (b k)) →
      (∀ k, ∀ t ∈ Icc (a k) (b k),
        x (who k) t = x (who k) (a k) + ∫ w in (a k)..t, ν * (Tg (who k) w - x (who k) w)) →
      ((∀ k, (retain k → ∀ d ∈ Icc 0 (b k - a k), α ≤ Real.exp (-(ν * d)) * x (who k) (a k) +
            ν * ∫ w in (0:ℝ)..d, Real.exp (-(ν * (d - w))) * Tg (who k) (a k + w)) ∧
          (¬ retain k → ∃ d ∈ Icc 0 (b k - a k), α ≤ Real.exp (-(ν * d)) * x (who k) (a k) +
            ν * ∫ w in (0:ℝ)..d, Real.exp (-(ν * (d - w))) * Tg (who k) (a k + w))) ↔
        ∀ k, (retain k → ∀ t ∈ Icc (a k) (b k), α ≤ x (who k) t) ∧
          (¬ retain k → ∃ t ∈ Icc (a k) (b k), α ≤ x (who k) t))) ∧
    MeasurableSet S.run.good ∧ 1 - S.run.control.failure ≤ S.run.data.μ.real S.run.good ∧
    (∀ᵐ z ∂S.run.data.μ, z ∈ S.run.good → S.experiment.OnOwnNoise z S.horizon) ∧
    ∀ z ∈ S.run.good, ∀ k,
      ((∀ t ∈ Icc (a k) (b k),
          α + S.run.control.error < S.run.refCoordinate z (.inr (.inl (who k))) t) →
        ∀ t ∈ Icc (a k) (b k), α < S.run.coordinate z (.inr (.inl (who k))) t) ∧
      ((∃ t ∈ Icc (a k) (b k),
          α + S.run.control.error < S.run.refCoordinate z (.inr (.inl (who k))) t) →
        ∃ t ∈ Icc (a k) (b k), α < S.run.coordinate z (.inr (.inl (who k))) t) := by
  obtain ⟨hm, hp, hown, htube⟩ := S.own_tube hC hεu
  refine ⟨fun ν x Tg retain hab' hx hT heq ↦ forall_congr' fun k ↦ ?_, hm, hp, hown,
    fun z hz k ↦ ⟨fun h t ht ↦ ?_, fun ⟨t, ht, h⟩ ↦ ⟨t, ht, ?_⟩⟩⟩
  · obtain ⟨-, h1, h2⟩ :=
      convolution_reads (hab' k) (x (who k)) (Tg (who k)) (hx k) (hT k) (heq k) α
    rw [h1, h2]
  · have := abs_le.mp ((htube z hz t (hab k ht)).2 (.inr (.inl (who k)))); linarith [h t ht]
  · have := abs_le.mp ((htube z hz t (hab k ht)).2 (.inr (.inl (who k)))); linarith

/-- 10.11 clause 6 ((CC2.5) and the evaluated check); ORDER O28. Held, by its own conditions:
11.14's held-coefficient symmetric sparse-launch comparison (N thoughts with equal learned links W
including self links, raw cue support ℐ ≥ 0, and ℋ>0 the floor and all outside transformed input,
CC1's rivals included); the bank is CT1's, constant gain and no primary delivery. Admission-free:
reals and the comparison's solutions, at a rate ν>0. Own conditions: SF3's bistability and 1 ≤ 𝔪_* ≤
N, need>0. Supplied step: none; 11.14's characterization. Conclusion: every sparse launch has a
solution, and (𝔪_*−1)need/N<x̄₋<𝔪_*need/N with need<x̄₊ hold exactly when every launch of fewer than
𝔪_* seeds returns to zero and every launch of 𝔪_* to N seeds recruits (all members eventually above
need). The check (N=3, g=1/10, need=1/50, ℐ=0, W=1/10, ℋ=17/1000): the strictly rounded count is
𝔪_*=2 (support threshold 51/32), the roots are (193∓√31129)/1800 with 1/150<x̄₋<1/75 and x̄₊>1/50,
the bistability holds; and CT1's bank: three equal coholding activities 1/5 with β=9/10 have
limiting link 3/16, and the dose (125/24)log(15/7) gives 1/10. -/
@[clause "10.11" 6]
theorem result_10_11_clause_6 {ν I W Hx g need : ℝ} {M mstar : ℕ} (hν : 0 < ν) (hM : 1 ≤ M)
    (hI : 0 ≤ I) (hW : 0 < W) (hH : 0 < Hx) (hn : 0 < need) (hD0 : 0 < symD0 M I Hx g)
    (hD1 : symD1 M I W Hx g < 0)
    (hdisc : 4 * ((M : ℝ) ^ 2 * W) * symD0 M I Hx g < symD1 M I W Hx g ^ 2)
    (hm1 : 1 ≤ mstar) (hmM : mstar ≤ M) :
    ((∀ S : Finset (Fin M), ∃ x : Fin M → ℝ → ℝ, SymSystemSolution ν I W Hx g x ∧
      ∀ j, x j 0 = sparseLaunch S need j) ∧
    ((((mstar : ℝ) - 1) * need / M < symRootLow M I W Hx g ∧
      symRootLow M I W Hx g < mstar * need / M ∧ need < symRootHigh M I W Hx g) ↔
    ((∀ m : ℕ, 1 ≤ m → m < mstar → ∀ S : Finset (Fin M), S.card = m →
        ∀ x : Fin M → ℝ → ℝ, SymSystemSolution ν I W Hx g x →
          (∀ j, x j 0 = sparseLaunch S need j) → ∀ j, Tendsto (x j) atTop (𝓝 0)) ∧
     (∀ m : ℕ, mstar ≤ m → m ≤ M → ∀ S : Finset (Fin M), S.card = m →
        ∀ x : Fin M → ℝ → ℝ, SymSystemSolution ν I W Hx g x →
          (∀ j, x j 0 = sparseLaunch S need j) → ∃ T, ∀ t, T ≤ t → ∀ j, need < x j t)))) ∧
    criticalCount 3 (((1 / 10 + 1 / 50) * (17 / 1000) / (1 - 3 * (1 / 10 + 1 / 50)) - 0) /
      ((1 / 10) * (1 / 50))) = 2 ∧
    symRootLow 3 0 (1 / 10) (17 / 1000) (1 / 10) = (193 - Real.sqrt 31129) / 1800 ∧
    symRootHigh 3 0 (1 / 10) (17 / 1000) (1 / 10) = (193 + Real.sqrt 31129) / 1800 ∧
    1 / 150 < (193 - Real.sqrt 31129) / 1800 ∧ (193 - Real.sqrt 31129) / 1800 < 1 / 75 ∧
    1 / 50 < (193 + Real.sqrt 31129) / 1800 ∧
    0 < symD0 3 0 (17 / 1000) (1 / 10) ∧ symD1 3 0 (1 / 10) (17 / 1000) (1 / 10) < 0 ∧
    4 * ((3 : ℝ) ^ 2 * (1 / 10)) * symD0 3 0 (17 / 1000) (1 / 10) <
      symD1 3 0 (1 / 10) (17 / 1000) (1 / 10) ^ 2 ∧
    (1 / 5 : ℝ) * (((1 - 9 / 10) * 0 + 9 / 10 * (1 / 5)) /
      ((1 - 9 / 10) * (3 * (1 / 5) ^ 2) + 9 / 10 * (1 / 5))) = 3 / 16 ∧
    3 / 16 * (1 - Real.exp (-(24 / 125 * (125 / 24 * Real.log (15 / 7))))) = (1 / 10 : ℝ) := by
  have hsq : Real.sqrt (31129 / 1000000) = Real.sqrt 31129 / 1000 := by
    rw [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 1000000),
      show (1000000 : ℝ) = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlo : (176 : ℝ) < Real.sqrt 31129 := by
    rw [show (176 : ℝ) = Real.sqrt (176 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : Real.sqrt 31129 < 177 := by
    rw [show (177 : ℝ) = Real.sqrt (177 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hdisc' : symD1 3 0 (1 / 10) (17 / 1000) (1 / 10) ^ 2 -
      4 * ((3 : ℝ) ^ 2 * (1 / 10)) * symD0 3 0 (17 / 1000) (1 / 10) = 31129 / 1000000 := by
    simp only [symD1, symD0]; norm_num
  refine ⟨sym_launch_characterization hν hM hI hW hH hn hD0 hD1 hdisc hm1 hmM, ?_, ?_, ?_,
    by linarith, by linarith, by linarith, by simp only [symD0]; norm_num,
    by simp only [symD1]; norm_num, by simp only [symD0, symD1]; norm_num, by norm_num, ?_⟩
  · simp only [criticalCount]
    norm_num
  · simp only [symRootLow]
    rw [show (3 : ℝ) ^ 2 = 9 by norm_num]
    have := hdisc'
    simp only [show (3 : ℝ) ^ 2 = 9 by norm_num] at this
    rw [this, hsq]
    simp only [symD1]
    ring
  · simp only [symRootHigh]
    have := hdisc'
    simp only [show (3 : ℝ) ^ 2 = 9 by norm_num] at this
    rw [show (3 : ℝ) ^ 2 = 9 by norm_num, this, hsq]
    simp only [symD1]
    ring
  · rw [show -(24 / 125 * (125 / 24 * Real.log (15 / 7))) = -Real.log (15 / 7) by ring,
      Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num

/-- 10.11 clause 7 (the actual coordinated switch); ORDER O28. Every part moving: the quorum is read
on the actual run with the complete targets enclosed, and the summed activity on the corridor.
Admission-and-adapter: an experiment on the mind's own noise and its run on the mind's own driver;
for the summed error, a learning application on the mind's own noise with the truncation containing
the corridor and the input known within its bound. Own conditions: a set of required thoughts, a
count m, a level need, deterministic target functions lo ≤ hi enclosing every member's complete
target on an event of failure at most ε. Supplied step: none. Conclusion: the chance that at least m
members are at or above need at the same time is between the comparison quorum chance with targets
lo less ε and with targets hi plus ε (11.14's simultaneous quorum, not a product of separate
arrivals); and on the corridor's event the summed activity of the members stays within |set|·𝓔_H of
the reference's sum. -/
@[clause "10.11" 7]
theorem result_10_11_clause_7 (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (members : Finset (Fin N)) (m : ℕ) (need : ℝ) (lo hi : Fin N → ℝ → ℝ)
    (hlo : ∀ i, IntervalIntegrable (lo i) volume 0 H)
    (hhi : ∀ i, IntervalIntegrable (hi i) volume 0 H) (G : Set Ω) {ε : ℝ}
    (hfail : E.own.data.μ.real Gᶜ ≤ ε)
    (enclosure : ∀ z ∈ G, ∀ i ∈ members, ∀ t : HorizonTime (H : ℝ),
      lo i t ≤ actualTarget E.own.data.toPhysicalNoiseData i z t ∧
        actualTarget E.own.data.toPhysicalNoiseData i z t ≤ hi i t)
    (L : StateLearning Ω N n T Λ J) (hC : L.Contained) (hεu : L.control.εu = 0) :
    (let S := E.own.data.toPhysicalNoiseData
    S.μ.real {z | searchQuorum members m need
        (fun i ↦ actualScalarOUPath S H i (lo i) (hlo i) z)} - ε ≤
        S.μ.real {z | searchQuorum members m need (fun i ↦ actualScalarPath S H i z)} ∧
      S.μ.real {z | searchQuorum members m need (fun i ↦ actualScalarPath S H i z)} ≤
        S.μ.real {z | searchQuorum members m need
          (fun i ↦ actualScalarOUPath S H i (hi i) (hhi i) z)} + ε) ∧
    ∀ z ∈ L.run.good, ∀ t ∈ Icc 0 (L.horizon : ℝ),
      |∑ i ∈ members, L.run.coordinate z (.inr (.inl i)) t -
        ∑ i ∈ members, L.run.refCoordinate z (.inr (.inl i)) t| ≤
          members.card * L.run.control.error := by
  refine ⟨result_11_14_clause_6_general E.own H members m need lo hi hlo hhi G hfail enclosure,
    fun z hz t ht ↦ ?_⟩
  obtain ⟨-, -, -, htube⟩ := L.own_tube hC hεu
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ members, |L.run.coordinate z (.inr (.inl i)) t -
        L.run.refCoordinate z (.inr (.inl i)) t| ≤ ∑ _i ∈ members, L.run.control.error :=
        Finset.sum_le_sum fun i _ ↦ (htube z hz t ht).2 _
    _ = members.card * L.run.control.error := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ### 10.12 -/

/-- 10.12 clause 2 ((CC3.1), the first time, the pairwise test); ORDER O30. Held, by its own
conditions: the matched held-target comparison (held complete targets, one view's common pool for
(CC3.1)); value-dependent input and attention held. Admission-free: reals. Own conditions: as
displayed. Supplied step: none. Conclusion: with the common pool 𝒫>0 and the middle concept's share
above g, its clipped target exceeds a rival's exactly when its transformed support does (𝒥_mid>𝒥_ℓ),
so it is the unique largest exactly when it beats every rival; from a common start x⁰<α the passage
time strictly decreases in the target above α, and with every target at or below α none arrives from
below; for different starts x_k⁰<α, each constant-target reference with 𝒯_k>α first reaches α
exactly at t_k=ν⁻¹log[(𝒯_k−x_k⁰)/(𝒯_k−α)] (at or above α exactly from then on), one with 𝒯_k ≤ α
never does, some reference has reached α by a time t ≥ 0 exactly when some 𝒯_k>α has t_k ≤ t, and a
concept with 𝒯_i>α arrives first (no reference reaches α before t_i) exactly when t_i is the least
of the t_ℓ: the least such time is the first; across different preparations the pairwise comparison
on positive branches is 𝒥_iℋ_ℓ>𝒥_ℓℋ_i. -/
@[clause "10.12" 2]
theorem result_10_12_clause_2 :
    (∀ P g Jm Jl : ℝ, 0 < P → g < Jm / P →
      (max (Jl / P - g) 0 < max (Jm / P - g) 0 ↔ Jl < Jm)) ∧
    (∀ ν x0 α T1 T2 : ℝ, 0 < ν → x0 < α → α < T1 → T1 < T2 →
      passageTime ν T2 x0 α < passageTime ν T1 x0 α) ∧
    (∀ ν Tg x0 α t : ℝ, 0 < ν → 0 ≤ t → x0 < α → Tg ≤ α → referenceActivity ν Tg x0 t < α) ∧
    (∀ Ji Hi Jl Hl : ℝ, 0 < Ji + Hi → 0 < Jl + Hl →
      (Jl / (Jl + Hl) < Ji / (Ji + Hi) ↔ Jl * Hi < Ji * Hl)) ∧
    (∀ {ι : Type} (ν α : ℝ) (x0 Tg : ι → ℝ), 0 < ν → (∀ k, x0 k < α) →
      (∀ k, α < Tg k → referenceActivity ν (Tg k) (x0 k) (passageTime ν (Tg k) (x0 k) α) = α ∧
        ∀ t, α ≤ referenceActivity ν (Tg k) (x0 k) t ↔ passageTime ν (Tg k) (x0 k) α ≤ t) ∧
      (∀ k, Tg k ≤ α → ∀ t, 0 ≤ t → referenceActivity ν (Tg k) (x0 k) t < α) ∧
      (∀ t, 0 ≤ t → ((∃ k, α ≤ referenceActivity ν (Tg k) (x0 k) t) ↔
        ∃ k, α < Tg k ∧ passageTime ν (Tg k) (x0 k) α ≤ t)) ∧
      ∀ i, α < Tg i →
        ((∀ ℓ, ∀ t, 0 ≤ t → t < passageTime ν (Tg i) (x0 i) α →
            referenceActivity ν (Tg ℓ) (x0 ℓ) t < α) ↔
          ∀ ℓ, α < Tg ℓ → passageTime ν (Tg i) (x0 i) α ≤ passageTime ν (Tg ℓ) (x0 ℓ) α)) := by
  have hbelow : ∀ ν Tg x0 α t : ℝ, 0 < ν → 0 ≤ t → x0 < α → Tg ≤ α →
      referenceActivity ν Tg x0 t < α := by
    intro ν Tg x0 α t hν ht h0 h1
    unfold referenceActivity
    have he0 := Real.exp_pos (-ν * t)
    have he1 : Real.exp (-ν * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    rcases le_total x0 Tg with h | h
    · nlinarith
    · nlinarith
  refine ⟨fun P g Jm Jl hP hg ↦ (clip_lt_clip_iff hg).trans (div_lt_div_iff_of_pos_right hP),
    fun ν x0 α T1 T2 hν h0 h1 h2 ↦ ?_, hbelow, fun Ji Hi Jl Hl h1 h2 ↦ share_lt_iff h1 h2,
    fun ν α x0 Tg hν h0 ↦ ?_⟩
  · unfold passageTime
    apply div_lt_div_of_pos_right _ hν
    apply Real.log_lt_log (div_pos (by linarith) (by linarith))
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · have hq : ∀ k, α < Tg k → ∀ t, α ≤ referenceActivity ν (Tg k) (x0 k) t ↔
        passageTime ν (Tg k) (x0 k) α ≤ t := fun k hk t ↦ qualification_iff hν (h0 k) hk
    have hpos : ∀ k, α < Tg k → 0 ≤ passageTime ν (Tg k) (x0 k) α := by
      intro k hk
      by_contra hneg
      push Not at hneg
      have h := (hq k hk 0).2 hneg.le
      simp only [referenceActivity, mul_zero, Real.exp_zero, mul_one] at h
      linarith [h0 k]
    refine ⟨fun k hk ↦ ⟨referenceActivity_at_passage hν (h0 k) hk, hq k hk⟩,
      fun k hk t ht ↦ hbelow ν (Tg k) (x0 k) α t hν ht (h0 k) hk, fun t ht ↦ ⟨?_, ?_⟩,
      fun i hi ↦ ⟨fun h ℓ hℓ ↦ ?_, fun h ℓ t ht htl ↦ ?_⟩⟩
    · rintro ⟨k, hk⟩
      by_cases hT : α < Tg k
      · exact ⟨k, hT, (hq k hT t).1 hk⟩
      · exact absurd hk (not_le.2 (hbelow ν (Tg k) (x0 k) α t hν ht (h0 k) (not_lt.1 hT)))
    · rintro ⟨k, hT, hk⟩; exact ⟨k, (hq k hT t).2 hk⟩
    · by_contra hlt
      push Not at hlt
      have h1 := h ℓ _ (hpos ℓ hℓ) hlt
      rw [referenceActivity_at_passage hν (h0 ℓ) hℓ] at h1
      exact lt_irrefl _ h1
    · by_cases hT : α < Tg ℓ
      · exact not_le.1 fun hle ↦ absurd ((hq ℓ hT t).1 hle) (not_le.2 (htl.trans_le (h ℓ hT)))
      · exact hbelow ν (Tg ℓ) (x0 ℓ) α t hν ht (h0 ℓ) (not_lt.1 hT)

/-- 10.12 clause 4 (the affine-center obstruction and (CC3.3)); ORDER O28. Held, by its own
conditions: the matched held comparison on one convex domain where every transformed input and the
pool are affine in the read's feature activities. Admission-free: reals. Own conditions: weights π_j
≥ 0 summing to one, member useful inputs 𝒥_j and pools 𝒫_j>0, the center's values the π-mixtures
when affine. Supplied step: none. Conclusion: the center's share is the convex combination
Σ_j(π_j𝒫_j/𝒫_∘)(𝒥_j/𝒫_j), so it is at most every bound on the members' shares: an affine
feature-average center cannot beat every trained member; for any center (𝒫_∘>0), with S_max=max(g,
largest member share), its clipped target exceeds the members' best S_max−g exactly when
Δ𝒥−S_maxΔ𝒫>S_max𝒫^mix−𝒥^mix (the extra central support less its pool charge against a nonnegative
price); and at equal useful input 𝒥>0 the center's share exceeds a member's exactly when its
remaining load is smaller. -/
@[clause "10.12" 4]
theorem result_10_12_clause_4 :
    (∀ {ι : Type} [Fintype ι] (π Jm P : ι → ℝ), (∀ j, 0 ≤ π j) → (∀ j, 0 < P j) →
      ∑ j, π j = 1 → ∀ {Sb : ℝ}, (∀ j, Jm j / P j ≤ Sb) →
      (∑ j, π j * Jm j) / (∑ j, π j * P j) =
        ∑ j, (π j * P j / ∑ l, π l * P l) * (Jm j / P j) ∧
      (∑ j, π j * Jm j) / (∑ j, π j * P j) ≤ Sb) ∧
    (∀ {ι : Type} [Fintype ι] (π Jm P : ι → ℝ), (∀ j, 0 ≤ π j) → (∀ j, 0 < P j) →
      ∀ {Jc Pc g Smax : ℝ}, 0 < Pc → g ≤ Smax → (∀ j, Jm j / P j ≤ Smax) →
      (Smax - g < max (Jc / Pc - g) 0 ↔
        Smax * (∑ j, π j * P j) - ∑ j, π j * Jm j <
          (Jc - ∑ j, π j * Jm j) - Smax * (Pc - ∑ j, π j * P j)) ∧
      0 ≤ Smax * (∑ j, π j * P j) - ∑ j, π j * Jm j) ∧
    (∀ Jv Hc Hm : ℝ, 0 < Jv → 0 ≤ Hc → 0 ≤ Hm →
      (Jv / (Jv + Hm) < Jv / (Jv + Hc) ↔ Hc < Hm)) := by
  refine ⟨fun π Jm P hπ hP hs _ hS ↦ affine_center_share π Jm P hπ hP hs hS,
    fun π Jm P hπ hP _ _ _ _ hPc hg hS ↦ escape_price_iff π Jm P hπ hP hPc hg hS,
    fun Jv Hc Hm hJ hc hm ↦ ?_⟩
  rw [div_lt_div_iff_of_pos_left hJ (by linarith) (by linarith)]
  constructor <;> intro h <;> linarith

/-- 10.12 clause 5 ((CC3.4) and the context family); ORDER O30. Held, by its own conditions: the
full binary cube of a nonempty finite required-feature set on one affine branch in each context, the
starting activity, deadline and other inputs fixed, each omission subtracting its feature's complete
gain 𝓑_j at the required share ϑ_H<1. Admission-free: reals. Own conditions: as displayed. Supplied
step: none. Conclusion: in one context, the all-present margin is nonnegative and every view missing
a nonempty set of required features is rejected exactly when 0 ≤ 𝓜_all<min_j𝓑_j (which forces every
𝓑_j>0); across an explicitly allowed nonempty context family, the infimum of the all-present margins
is nonnegative and the margin of every forbidden view in every context is negative exactly when, in
every context, 0 ≤ 𝓜_all<𝓑_j for every required feature; a strictly negative supremum of the
forbidden margins is exactly a uniform negative bound on them (the robust version); on a finite
nonempty battery the supremum is negative exactly when every margin is, and the infimum nonnegative
exactly when every margin is; and with useful input held, a remaining load above (1−ϑ)𝒥/ϑ makes the
sufficient set cease to suffice ((1−ϑ)𝒥−ϑℋ<0 exactly then). -/
@[clause "10.12" 5]
theorem result_10_12_clause_5 :
    (∀ {ι : Type} (B : ι → ℝ) (M : ℝ),
      (0 ≤ M ∧ ∀ S : Finset ι, S.Nonempty → M - ∑ j ∈ S, B j < 0) ↔ (0 ≤ M ∧ ∀ j, M < B j)) ∧
    (∀ {κ ι : Type} [Nonempty κ] (Mall : κ → ℝ) (B : κ → ι → ℝ),
      ((BddBelow (range Mall) ∧ 0 ≤ ⨅ c, Mall c) ∧
        ∀ c (S : Finset ι), S.Nonempty → Mall c - ∑ j ∈ S, B c j < 0) ↔
      ∀ c, 0 ≤ Mall c ∧ ∀ j, Mall c < B c j) ∧
    (∀ {υ : Type} [Nonempty υ] (F : υ → ℝ),
      (BddAbove (range F) ∧ ⨆ i, F i < 0) ↔ ∃ b < 0, ∀ i, F i ≤ b) ∧
    (∀ {υ : Type} [Finite υ] [Nonempty υ] (F : υ → ℝ),
      (⨆ i, F i < 0 ↔ ∀ i, F i < 0) ∧ (0 ≤ ⨅ i, F i ↔ ∀ i, 0 ≤ F i)) ∧
    (∀ ϑ Jv Hv : ℝ, 0 < ϑ → ((1 - ϑ) * Jv - ϑ * Hv < 0 ↔ (1 - ϑ) * Jv / ϑ < Hv)) := by
  refine ⟨fun B M ↦ definition_iff B M, fun Mall B ↦ context_family_iff Mall B,
    fun F ↦ robust_sup_iff F, fun F ↦ finite_battery F, fun ϑ Jv Hv hϑ ↦ ?_⟩
  rw [div_lt_iff₀ hϑ]
  constructor <;> intro h <;> linarith

/-- 10.12 clause 6 (the actual finite definition read); ORDER O28. Every part moving: CC1.9 applied
to the full-learning reference endpoint on each allowed view. Admission-and-adapter: for each view a
learning application on the mind's own noise, the truncation containing the corridor and the input
known within its bound. Own conditions: an awareness level α, the required concept i and deadline H.
Supplied step: none. Conclusion: on each view's event of mass at least 1−ε (the run on its own
noise), an all-present reference endpoint above α+𝓔_H gives the actual endpoint above α and a
rejected reference endpoint below α−𝓔_H gives it below α; and for views on one probability space a
finite battery holds jointly on the intersection of their events, of mass at least 1 minus the sum
of the failures. -/
@[clause "10.12" 6]
theorem result_10_12_clause_6 (S : StateLearning Ω N n T Λ J) (hC : S.Contained)
    (hεu : S.control.εu = 0) (α : ℝ) (i : Fin N) :
    (MeasurableSet S.run.good ∧ 1 - S.run.control.failure ≤ S.run.data.μ.real S.run.good ∧
    (∀ᵐ z ∂S.run.data.μ, z ∈ S.run.good → S.experiment.OnOwnNoise z S.horizon) ∧
    ∀ z ∈ S.run.good,
      (α + S.run.control.error < S.run.refCoordinate z (.inr (.inl i)) S.horizon →
        α < S.run.coordinate z (.inr (.inl i)) S.horizon) ∧
      (S.run.refCoordinate z (.inr (.inl i)) S.horizon < α - S.run.control.error →
        S.run.coordinate z (.inr (.inl i)) S.horizon < α)) ∧
    (∀ {Ω' : Type} [MeasurableSpace Ω'] (μ : Measure Ω') [IsProbabilityMeasure μ] {K : ℕ}
      (G : Fin K → Set Ω'), (∀ k, MeasurableSet (G k)) →
      1 - ∑ k, μ.real (G k)ᶜ ≤ μ.real (⋂ k, G k)) := by
  refine ⟨?_, fun μ _ K G hG ↦ ?_⟩
  · obtain ⟨hm, hp, hown, htube⟩ := S.own_tube hC hεu
    have hH : (S.horizon : ℝ) ∈ Icc 0 (S.horizon : ℝ) := ⟨S.horizon.coe_nonneg, le_rfl⟩
    refine ⟨hm, hp, hown, fun z hz ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
    · have := abs_le.mp ((htube z hz _ hH).2 (.inr (.inl i))); linarith
    · have := abs_le.mp ((htube z hz _ hH).2 (.inr (.inl i))); linarith
  · have hc : (⋂ k, G k)ᶜ = ⋃ k, (G k)ᶜ := by rw [Set.compl_iInter]
    have h1 : μ.real (⋂ k, G k) = 1 - μ.real (⋂ k, G k)ᶜ := by
      rw [probReal_compl_eq_one_sub (MeasurableSet.iInter hG)]; ring
    rw [h1, hc]
    have := measureReal_iUnion_fintype_le (μ := μ) (fun k ↦ (G k)ᶜ)
    linarith

/-! ### 10.13 -/

/-- 10.13 clause 1 ((CC4.1)); ORDER O28. Every part moving: the four chances are the complete run's
(CC1's function or its enclosures). Admission-free: reals. Own conditions: the four arrival chances
π_i(𝔳^j), π_i(𝔳⁰), π_j(𝔳^i), π_j(𝔳⁰) and intervals enclosing them. Supplied step: none. Conclusion:
the asymmetry is exactly 𝓛_{i←j}−𝓛_{j←i}=π_i(𝔳^j)−π_i(𝔳⁰)−π_j(𝔳^i)+π_j(𝔳⁰); its lower bound takes
lower endpoints on the positive terms and upper on the negative ones, its upper bound the reverse; a
positive lower bound certifies the forward direction by at least that gap and a negative upper bound
the reverse. -/
theorem result_10_13_clause_1 :
    ∀ {a b c d al au bl bu cl cu dl du : ℝ}, (al ≤ a ∧ a ≤ au) → (bl ≤ b ∧ b ≤ bu) →
      (cl ≤ c ∧ c ≤ cu) → (dl ≤ d ∧ d ≤ du) →
      (al - bu - cu + dl ≤ (a - b) - (c - d) ∧ (a - b) - (c - d) ≤ au - bl - cl + du) ∧
      (0 < al - bu - cu + dl → al - bu - cu + dl ≤ (a - b) - (c - d)) ∧
      (au - bl - cl + du < 0 → (a - b) - (c - d) < 0) := by
  intro a b c d al au bl bu cl cu dl du ha hb hc hd
  have h := asymmetry_interval ha hb hc hd
  refine ⟨⟨by linarith [h.1], by linarith [h.2]⟩, fun _ ↦ by linarith [h.1],
    fun h2 ↦ by linarith [h.2]⟩

/-- 10.13 clause 2 ((CC4.2)); ORDER O28. Held, by its own conditions: the matched held comparison,
each direction's complete useful input and remaining pool held. Admission-free: reals. Own
conditions: nonnegative useful inputs and loads with positive totals. Supplied step: none.
Conclusion: when the forward share is above g, the forward clipped target exceeds the reverse
exactly when its share does, and on positive branches that is exactly 𝒥_{i|j}ℋ_{j|i}>𝒥_{j|i}ℋ_{i|j};
two shares at or below g give two zero targets, tied despite unequal raw shares. -/
theorem result_10_13_clause_2 :
    (∀ Jij Hij Jji Hji g : ℝ, 0 < Jij + Hij → 0 < Jji + Hji → g < Jij / (Jij + Hij) →
      (max (Jji / (Jji + Hji) - g) 0 < max (Jij / (Jij + Hij) - g) 0 ↔
        Jji * Hij < Jij * Hji)) ∧
    (∀ Jij Hij Jji Hji g : ℝ, Jij / (Jij + Hij) ≤ g → Jji / (Jji + Hji) ≤ g →
      max (Jij / (Jij + Hij) - g) 0 = max (Jji / (Jji + Hji) - g) 0) := by
  refine ⟨fun Jij Hij Jji Hji g h1 h2 hg ↦ (clip_lt_clip_iff hg).trans (share_lt_iff h1 h2),
    fun Jij Hij Jji Hji g h1 h2 ↦ ?_⟩
  rw [max_eq_right (by linarith), max_eq_right (by linarith)]

/-- 10.13 clause 3 ((CC4.3)); ORDER O28. Held, by its own conditions: the matched held comparison
(matched starts below α, matched noise, deadline and baselines), each direction's target held; the
passage function is 11.11's on the actual run. Admission-and-adapter: an experiment on the mind's
own noise and its run on the mind's own driver. Own conditions: a deadline H, level α, contents i,
j. Supplied step: none. Conclusion: with 𝔉_k[𝒯] the chance that 11.11's reflected comparison of
content k with constant target 𝒯, the actual start and exactly the mind's own activity innovation
reaches α by H, each 𝔉_k is weakly increasing in 𝒯; when the two passage functions are matched
(𝔉_i=𝔉_j) and the baselines are equal (b), the asymmetry is exactly 𝔉[𝒯_{i|j}]−𝔉[𝒯_{j|i}], the
baselines cancelling, and it is nonnegative when the forward target is at least the reverse. -/
theorem result_10_13_clause_3 (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (α : ℝ) (i j : Fin N) :
    let S := E.own.data.toPhysicalNoiseData
    let F := fun (k : Fin N) (Tg : ℝ) ↦
      S.μ.real {z | scalarHit α (actualScalarOUPath S H k (fun _ ↦ Tg) intervalIntegrable_const z)}
    (∀ k T1 T2, T1 ≤ T2 → F k T1 ≤ F k T2) ∧
    ((∀ Tg, F i Tg = F j Tg) → ∀ Tij Tji bl : ℝ,
      (F i Tij - bl) - (F j Tji - bl) = F i Tij - F i Tji ∧
      (Tji ≤ Tij → 0 ≤ (F i Tij - bl) - (F j Tji - bl))) := by
  intro S F
  have : IsProbabilityMeasure S.μ := E.ground.probability
  have hmono : ∀ k T1 T2, T1 ≤ T2 → F k T1 ≤ F k T2 := by
    intro k T1 T2 h12
    apply measureReal_mono _ (measure_ne_top _ _)
    intro z hz
    obtain ⟨t, ht⟩ := hz
    refine ⟨t, ht.trans ?_⟩
    have hs0 : 0 ≤ mindActivity (S.start z).val k := (S.start z).property.1 k
    exact scalarOUPath_mono H.coe_nonneg _ intervalIntegrable_const intervalIntegrable_const
      (fun _ _ ↦ h12) hs0 le_rfl _ t
  refine ⟨hmono, fun hm Tij Tji bl ↦ ⟨by rw [hm Tji]; ring, fun h ↦ ?_⟩⟩
  have := hmono i Tji Tij h
  rw [hm Tji] at this
  linarith

/-! ### 10.14 -/

/-- 10.14 clause 1 ((CC5.1)); ORDER O28. Every part moving: each probe's record law is the complete
run's (CC1's function, with the declared physical map, preparation and aperture); the Claim's holds
belong to the acquired examples. Admission-free: any two probability laws of a probe record (label,
arrival time) on a finite label set, o standing for no arrival. Own conditions: two independent
probe continuations from the same conditioned information (the product of their laws) and a latency
tolerance Δ. Supplied step: none. Conclusion: the chance the two records differ (different labels,
missing versus present included, or the same real concept more than Δ apart; two missing records
agree) is 1−p_z(o)p_{z'}(o)−Σ_{a≠o}∫∫1{|s−t| ≤ Δ}dμ_z(a,s)dμ_{z'}(a,t); so an across pair beats a
within pair exactly when its agreement is smaller. -/
@[clause "10.14" 1]
theorem result_10_14_clause_1 {L : Type*} [Fintype L] [DecidableEq L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (o : L) (μ μ' : Measure (L × ℝ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] (Δ : ℝ) :
    (μ.prod μ').real {p : (L × ℝ) × (L × ℝ) | ¬ ((p.1.1 = o ∧ p.2.1 = o) ∨
        (p.1.1 = p.2.1 ∧ p.1.1 ≠ o ∧ |p.1.2 - p.2.2| ≤ Δ))} =
      1 - μ.real {r | r.1 = o} * μ'.real {r | r.1 = o} -
        ∑ a ∈ Finset.univ.erase o, (μ.prod μ').real
          {p : (L × ℝ) × (L × ℝ) | p.1.1 = a ∧ p.2.1 = a ∧ |p.1.2 - p.2.2| ≤ Δ} :=
  paired_disagreement o μ μ' Δ

/-- 10.14 clause 2 ((CC5.2)–(CC5.3)); ORDER O28. Every part moving: the label vectors (no-arrival
mass included) are the complete run's before and after a native training history. Admission-free:
reals. Own conditions: label vectors. Supplied step: none. Conclusion: with the label-only
disagreement 𝒟=1−𝐩·𝐩', 𝒟(a,b)−𝒟(c,d)=𝐩_c·𝐩_d−𝐩_a·𝐩_b and, before and after learning,
𝒟¹−𝒟⁰=𝐩⁰_z·𝐩⁰_{z'}−𝐩¹_z·𝐩¹_{z'}; and the excess over the two repeated-view baselines
𝒳=𝒟(z,z')−½{𝒟(z,z)+𝒟(z',z')} is ½‖𝐩_z−𝐩_{z'}‖², zero for identical vectors whatever the raw
disagreement. -/
@[clause "10.14" 2]
theorem result_10_14_clause_2 {L : Type*} [Fintype L] (pa pb pc pd p p' : L → ℝ) :
    labelDisagreement pa pb - labelDisagreement pc pd =
      ∑ a, pc a * pd a - ∑ a, pa a * pb a ∧
    labelDisagreement p p' - (labelDisagreement p p + labelDisagreement p' p') / 2 =
      (∑ a, (p a - p' a) ^ 2) / 2 :=
  record_differences pa pb pc pd p p'

/-- 10.14 clause 3 (the binary boundary); ORDER O28. Every part moving: the two concepts' arrival
chances are the complete run's. Admission-free: reals. Own conditions: two probes each with a
positive chance that L or R arrives, q=p(R)/(p(L)+p(R)) and 𝔟=2q−1. Supplied step: none. Conclusion:
conditioned on arrival the label-difference probability q(1−q')+(1−q)q' is (1−𝔟𝔟')/2: above 1/2 for
a pair strictly straddling the learned boundary 𝔟=0 and below 1/2 for a pair strictly on one side,
two such pairs differing by (𝔟_c𝔟_d−𝔟_a𝔟_b)/2; equal physical spacing adds nothing to this
conditional statement. -/
@[clause "10.14" 3]
theorem result_10_14_clause_3 (q q' : ℝ) :
    q * (1 - q') + (1 - q) * q' = (1 - (2 * q - 1) * (2 * q' - 1)) / 2 ∧
    ((2 * q - 1) * (2 * q' - 1) < 0 → 1 / 2 < q * (1 - q') + (1 - q) * q') ∧
    (0 < (2 * q - 1) * (2 * q' - 1) → q * (1 - q') + (1 - q) * q' < 1 / 2) :=
  binary_boundary q q'

/-- 10.14 clause 5 (the latency criterion); ORDER O28. Held, by its own conditions: the noise-free
held-target comparison from a common start x⁰<α. Admission-free: reals. Own conditions: ν>0, two
targets above α, a tolerance Δ ≥ 0. Supplied step: none. Conclusion: each target reaches α at
t(𝒯)=ν⁻¹log((𝒯−x⁰)/(𝒯−α)); the latency event |t(𝒯)−t(𝒯')|>Δ is exactly
|log((𝒯−x⁰)/(𝒯−α))−log((𝒯'−x⁰)/(𝒯'−α))|>νΔ; equal targets give no such event, and unequal ones a
strictly positive gap (the time strictly decreases in the target), so a tolerance below that gap
distinguishes them. -/
@[clause "10.14" 5]
theorem result_10_14_clause_5 {ν x0 α : ℝ} (hν : 0 < ν) (h0 : x0 < α) :
    (∀ Tg, α < Tg → referenceActivity ν Tg x0 (passageTime ν Tg x0 α) = α) ∧
    (∀ T1 T2 Δ : ℝ, (Δ < |passageTime ν T1 x0 α - passageTime ν T2 x0 α| ↔
      ν * Δ < |Real.log ((T1 - x0) / (T1 - α)) - Real.log ((T2 - x0) / (T2 - α))|)) ∧
    (∀ Tg Δ : ℝ, 0 ≤ Δ → ¬ Δ < |passageTime ν Tg x0 α - passageTime ν Tg x0 α|) ∧
    (∀ T1 T2 : ℝ, α < T1 → T1 < T2 → 0 < passageTime ν T1 x0 α - passageTime ν T2 x0 α) := by
  refine ⟨fun Tg h ↦ referenceActivity_at_passage hν h0 h, fun T1 T2 Δ ↦ ?_,
    fun Tg Δ hΔ ↦ by simp [hΔ], fun T1 T2 h1 h2 ↦ ?_⟩
  · unfold passageTime
    rw [← sub_div, abs_div, abs_of_pos hν, lt_div_iff₀ hν, mul_comm]
  · have := (result_10_12_clause_2.2.1) ν x0 α T1 T2 hν h0 h1 h2
    linarith

/-- 10.14 clause 6 ((CC5.4)); ORDER O28. Every part moving: the fine record is the complete run's.
Admission-free: reals. Own conditions: a deterministic merging G of the same recorded fine labels
and nonnegative label vectors. Supplied step: none. Conclusion: 𝒟_fine−𝒟_merged is exactly Σ_{i≠j,
G(i)=G(j)}p_z(i)p_{z'}(j) ≥ 0: a merge removes exactly the differences between the fine labels it
identifies, and loses nothing exactly when all those masses vanish. -/
@[clause "10.14" 6]
theorem result_10_14_clause_6 {L L' : Type*} [Fintype L] [Fintype L'] [DecidableEq L']
    [DecidableEq L] (G : L → L') (p p' : L → ℝ) (hp : ∀ a, 0 ≤ p a) (hp' : ∀ a, 0 ≤ p' a) :
    labelDisagreement p p' -
        labelDisagreement (fun k ↦ ∑ a ∈ Finset.univ.filter (fun a ↦ G a = k), p a)
          (fun k ↦ ∑ a ∈ Finset.univ.filter (fun a ↦ G a = k), p' a) =
      ∑ a, ∑ b ∈ Finset.univ.filter (fun b ↦ b ≠ a ∧ G b = G a), p a * p' b ∧
    0 ≤ ∑ a, ∑ b ∈ Finset.univ.filter (fun b ↦ b ≠ a ∧ G b = G a), p a * p' b :=
  merge_loss G p p' hp hp'

set_option linter.flexible false in
/-- 10.14 clause 7 ((CC5.5)–(CC5.6), the comparison numbers); ORDER O28. Every part held, each by
the comparison's own conditions: CT1's constant gain, no primary delivery, native focus below
qualification, coholding at a=1/5 with zero drives, β=9/10 (the held coholding row is 10.16 clause
1). Admission-free: reals and the held row. Own conditions: as displayed. Supplied step: none.
Conclusion: three equal coholding contents have damping d=24/125 and limiting link 3/16, and the
dose mt=(125/24)log(15/7) gives 1/10 (CC5.5); a pair has limit 9/47 and the dose (250/47)log(90/43)
gives 1/10; at the test entrance (σ=17/1000, U=1/20, h=1/5) the intended whole's share is 20/127>g
and a single feature's fine share 20/107>g; before formation the common vector (r/2,r/2,1−r) gives
𝒟⁰=2r−3r²/2 ≤ 2/3, at least 1/2 for r ≥ 1/2; for ε<1/6, 1−2ε>2/3 and 2ε<1/2; an inactive old fine
row (w_f,0,0) on the three coholding contents is w_f(2/3+e/3,−1/3+e/3,−1/3+e/3), e=e^{−3(1−β)ma²t}
(CC5.6); and at the limiting entrance the pool is 1157/6000 with fine share 80/1157<g and coarse
share 225/1157>g. -/
@[clause "10.14" 7]
theorem result_10_14_clause_7 :
    ((1 - 9 / 10 : ℝ) * (3 * (1 / 5) ^ 2) + 9 / 10 * (1 / 5) = 24 / 125 ∧
      (1 / 5 : ℝ) * ((9 / 10 * (1 / 5)) / (24 / 125)) = 3 / 16 ∧
      3 / 16 * (1 - Real.exp (-(24 / 125 * (125 / 24 * Real.log (15 / 7))))) = (1 / 10 : ℝ)) ∧
    ((1 / 5 : ℝ) * ((9 / 10 * (1 / 5)) / ((1 - 9 / 10) * (2 * (1 / 5) ^ 2) + 9 / 10 * (1 / 5))) =
        9 / 47 ∧
      9 / 47 * (1 - Real.exp (-(47 / 250 * (250 / 47 * Real.log (90 / 43))))) = (1 / 10 : ℝ)) ∧
    ((1 / 10 : ℝ) * (1 / 5) / (17 / 1000 + 1 / 20 + 3 * ((1 / 10) * (1 / 5))) = 20 / 127 ∧
      (1 / 10 : ℝ) < 20 / 127 ∧
      (1 / 10 : ℝ) * (1 / 5) / (17 / 1000 + 1 / 20 + 2 * ((1 / 10) * (1 / 5))) = 20 / 107 ∧
      (1 / 10 : ℝ) < 20 / 107) ∧
    (∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      labelDisagreement ![r / 2, r / 2, 1 - r] ![r / 2, r / 2, 1 - r] = 2 * r - 3 / 2 * r ^ 2 ∧
      2 * r - 3 / 2 * r ^ 2 ≤ 2 / 3 ∧ (1 / 2 ≤ r → 1 / 2 ≤ 2 * r - 3 / 2 * r ^ 2)) ∧
    (∀ ε : ℝ, ε < 1 / 6 → 2 / 3 < 1 - 2 * ε ∧ 2 * ε < 1 / 2) ∧
    (∀ (m β a wf t : ℝ), a ≠ 0 →
      coholdRow m β 0 0 (fun _ : Fin 3 ↦ a) ![wf, 0, 0] t =
        ![wf * (2 / 3 + Real.exp (-(m * ((1 - β) * (3 * a ^ 2)) * t)) / 3),
          wf * (-1 / 3 + Real.exp (-(m * ((1 - β) * (3 * a ^ 2)) * t)) / 3),
          wf * (-1 / 3 + Real.exp (-(m * ((1 - β) * (3 * a ^ 2)) * t)) / 3)]) ∧
    ((17 / 1000 : ℝ) + 1 / 20 + 3 * (3 / 16) * (1 / 5) + 2 / 3 * (1 / 10) * (1 / 5) =
        1157 / 6000 ∧
      (1 / 10 : ℝ) * (1 / 5) * (2 / 3) / (1157 / 6000) = 80 / 1157 ∧ (80 / 1157 : ℝ) < 1 / 10 ∧
      (3 / 80 : ℝ) / (1157 / 6000) = 225 / 1157 ∧ (1 / 10 : ℝ) < 225 / 1157) := by
  have hexp : ∀ c x : ℝ, 0 < x → c ≠ 0 → Real.exp (-(c * (1 / c * Real.log x))) = 1 / x := by
    intro c x hx hc
    rw [show -(c * (1 / c * Real.log x)) = -Real.log x by field_simp, Real.exp_neg,
      Real.exp_log hx, one_div]
  refine ⟨⟨by norm_num, by norm_num, ?_⟩, ⟨by norm_num, ?_⟩, ⟨by norm_num, by norm_num,
    by norm_num, by norm_num⟩, fun r h0 h1 ↦ ⟨?_, by nlinarith [sq_nonneg (r - 2 / 3)],
    fun h ↦ by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)]⟩,
    fun ε h ↦ ⟨by linarith, by linarith⟩, fun m β a wf t ha ↦ ?_, ⟨by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩⟩
  · rw [show (125 / 24 : ℝ) = 1 / (24 / 125) by norm_num, hexp _ _ (by norm_num) (by norm_num)]
    norm_num
  · rw [show (250 / 47 : ℝ) = 1 / (47 / 250) by norm_num, hexp _ _ (by norm_num) (by norm_num)]
    norm_num
  · simp only [labelDisagreement, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  · have hA : (∑ l : Fin 3, (fun _ : Fin 3 ↦ a) l ^ 2) = 3 * a ^ 2 := by
      simp
    have hS : (∑ l : Fin 3, (fun _ : Fin 3 ↦ a) l * (![wf, 0, 0] : Fin 3 → ℝ) l) = a * wf := by
      simp [Fin.sum_univ_three]
    funext j
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
    fin_cases j <;>
      (simp only [coholdRow, hA, hS]; simp [mul_zero, zero_mul, add_zero]
       first | (field_simp; ring) | field_simp)

/-- 10.14 clause 9 (neither change); ORDER O30. Every part moving: each view's record is its run's
on the mind's own noise, whatever further formation of other wholes the history held. Admission-and-
adapter: a family of experiments on the mind's own noise, one for each view. Own conditions: the
concepts c(ι) under a declared priority, their record labels, the missing label o, an awareness
level α and a deadline H; a parent P with first tie priority (P before every concept) that is
already aware at the read's start on almost every draw of every view. Supplied step: none.
Conclusion: on almost every draw of every view the parent holds the exclusive first label at time
zero, so the first record is (P,0); each view's record law is the point mass at (P,0); hence for
every pair of views and every tolerance Δ ≥ 0 the paired disagreement 𝒟_Δ is zero, exactly; the
label-only read gives 𝒟=0 and 𝒳=0; and a noninjective physical map gives identical experiments
for two views it identifies (their records' laws, a function of the map's value, are equal), so
the excess 𝒳 between them is zero at any training state. -/
@[clause "10.14" 9]
theorem result_10_14_clause_9 {V : Type*} (Ev : V → StateExperiment Ω N n T Λ J) {ι L : Type*}
    [LinearOrder ι] [MeasurableSpace L] [MeasurableSingletonClass L] (c : ι → Fin N)
    (lab : ι → L) (o : L) (α : ℝ) (H : ℝ≥0) (P : ι) (hP : ∀ ℓ, P ≤ ℓ)
    (aware : ∀ v, ∀ᵐ z ∂(Ev v).own.data.toPhysicalNoiseData.μ,
      α ≤ mindActivity (((Ev v).own.data.toPhysicalNoiseData.globalData z).state 0) (c P)) :
    let record := fun v z ↦ firstRecord lab o
      (fun k ↦ awarenessTime (Ev v).own.data.toPhysicalNoiseData (c k) α z) (H : ℝ≥0∞)
    (∀ v, ∀ᵐ z ∂(Ev v).own.data.toPhysicalNoiseData.μ,
      exclusiveFirst (fun k ↦ awarenessTime (Ev v).own.data.toPhysicalNoiseData (c k) α z)
        (H : ℝ≥0∞) P ∧
      awarenessTime (Ev v).own.data.toPhysicalNoiseData (c P) α z = 0 ∧
      record v z = (lab P, 0)) ∧
    (∀ v, (Ev v).own.data.toPhysicalNoiseData.μ.map (record v) = Measure.dirac (lab P, 0)) ∧
    (∀ v v' {Δ : ℝ}, 0 ≤ Δ →
      (((Ev v).own.data.toPhysicalNoiseData.μ.map (record v)).prod
        ((Ev v').own.data.toPhysicalNoiseData.μ.map (record v'))).real
          {p : (L × ℝ) × (L × ℝ) | recordsDiffer o Δ p.1 p.2} = 0) ∧
    (∀ {L' : Type} [Fintype L'] [DecidableEq L'] (Q : L'),
      labelDisagreement (Pi.single Q (1 : ℝ)) (Pi.single Q 1) = 0 ∧
      labelDisagreement (Pi.single Q (1 : ℝ)) (Pi.single Q 1) -
        (labelDisagreement (Pi.single Q (1 : ℝ)) (Pi.single Q 1) +
          labelDisagreement (Pi.single Q (1 : ℝ)) (Pi.single Q 1)) / 2 = 0) ∧
    (∀ {Z U L' : Type} [Fintype L'] (φ : Z → U) (p : U → L' → ℝ) (z z' : Z), φ z = φ z' →
      labelDisagreement (p (φ z)) (p (φ z')) -
        (labelDisagreement (p (φ z)) (p (φ z)) + labelDisagreement (p (φ z')) (p (φ z'))) / 2 =
          0) := by
  intro record
  have hparent : ∀ v, ∀ᵐ z ∂(Ev v).own.data.toPhysicalNoiseData.μ,
      exclusiveFirst (fun k ↦ awarenessTime (Ev v).own.data.toPhysicalNoiseData (c k) α z)
        (H : ℝ≥0∞) P ∧
      awarenessTime (Ev v).own.data.toPhysicalNoiseData (c P) α z = 0 ∧
      record v z = (lab P, 0) := by
    intro v
    filter_upwards [aware v] with z hz
    set S := (Ev v).own.data.toPhysicalNoiseData
    set τ := fun k ↦ awarenessTime S (c k) α z
    have h0 : τ P = 0 := by
      have h := awarenessTime_le_iff S (c P) α z 0
      simp only [ENNReal.coe_zero, nonpos_iff_eq_zero, NNReal.coe_zero, Icc_self,
        mem_singleton_iff, exists_eq_left] at h
      exact h.2 hz
    have hex : exclusiveFirst τ (H : ℝ≥0∞) P := by
      refine ⟨by rw [h0]; exact zero_le, fun ℓ hℓ ↦ ?_⟩
      have hPℓ : P < ℓ := lt_of_le_of_ne (hP ℓ) (Ne.symm hℓ)
      rcases eq_or_lt_of_le (zero_le : 0 ≤ τ ℓ) with h | h
      · exact Or.inr ⟨by rw [h0, ← h], hPℓ⟩
      · exact Or.inl (by rw [h0]; exact h)
    refine ⟨hex, h0, ?_⟩
    change firstRecord lab o τ H = (lab P, 0)
    rw [firstRecord_of_exclusive lab o τ H hex, h0, ENNReal.toReal_zero]
  have hlaw : ∀ v, (Ev v).own.data.toPhysicalNoiseData.μ.map (record v) =
      Measure.dirac (lab P, 0) := by
    intro v
    have : IsProbabilityMeasure (Ev v).own.data.toPhysicalNoiseData.μ := (Ev v).ground.probability
    rw [Measure.map_congr ((hparent v).mono fun z hz ↦ hz.2.2), Measure.map_const, measure_univ,
      one_smul]
  refine ⟨hparent, hlaw, fun v v' Δ hΔ ↦ ?_, fun Q ↦ ⟨?_, by ring⟩,
    fun φ p z z' h ↦ by rw [h]; ring⟩
  · rw [hlaw v, hlaw v']; exact dirac_records_agree o hΔ _
  · simp only [labelDisagreement]
    rw [Finset.sum_eq_single Q (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp

/-- 10.14 clause 10 (the continuing noisy learner); ORDER O30, restated O31 on the mind's own noise.
Every part moving: each probe's record is the first record of the mind's run on its own noise
(`StateExperiment.own`), at its full learning and general admitted loading; its protection is
CC1.9's corridor on its full-learning reference. Admission-and-adapter: two learning applications on
the mind's own noise (the probes), each truncation containing its corridor (`Contained`), the input
known within its bound (ε_u=0), the deadline H within each corridor's horizon, each probe's corridor
failure at most ε. Own conditions: the concepts c(ι) under a declared priority, their record labels
(never the missing label o), an awareness level α, a latency tolerance Δ. Supplied step: none.
Conclusion: (the certificates) for each probe, almost surely on its corridor event, every
deterministic full-reference first-label/latency certificate (concept i above α+𝓔_H at t₊ ≤ H, every
rival below α−𝓔_H on [0,t₊], i below α−𝓔_H on [0,t₋)) gives the exclusive first label i on the
mind's run and its record (i,t) with t in [t₋,t₊], and a nonarrival certificate (every concept below
α−𝓔_H on [0,H]) gives the missing record, every certificate of a finite family holding on the
probe's one event; (the pair) for the two independent probes, under the product of their laws, with
each probe's records on the mind's run almost surely in a set R, R′ on its corridor event: if every
record of R differs from every record of R′ (CC5.1: labels differ, missing versus present included,
or the same label more than Δ apart) the disagreement 𝒟_Δ is at least 1−2ε, and if every pair agrees
it is at most 2ε; and (the brackets) labels i ≠ j, or one label with brackets separated by more than
Δ, give records that differ, one label whose largest bracket separation is at most Δ gives records
that agree, a missing record differs from a present one and two missing records agree. -/
@[clause "10.14" 10]
theorem result_10_14_clause_10 (S S' : StateLearning Ω N n T Λ J) (hC : S.Contained)
    (hεu : S.control.εu = 0) (hC' : S'.Contained) (hεu' : S'.control.εu = 0) {ι L : Type*}
    [LinearOrder ι] (c : ι → Fin N) (lab : ι → L) (o : L) (hlab : ∀ k, lab k ≠ o) (α Δ : ℝ)
    {H : ℝ≥0} (hH : H ≤ S.horizon) (hH' : H ≤ S'.horizon) {ε : ℝ}
    (hε : S.run.control.failure ≤ ε) (hε' : S'.run.control.failure ≤ ε) :
    let record := fun (Q : StateLearning Ω N n T Λ J) z ↦ firstRecord lab o
      (fun k ↦ awarenessTime Q.experiment.own.data.toPhysicalNoiseData (c k) α z) H
    (∀ Q ∈ ({S, S'} : Set (StateLearning Ω N n T Λ J)), ∀ᵐ z ∂Q.run.data.μ, z ∈ Q.run.good →
      (∀ (i : ι) (tm tp : ℝ≥0), tm ≤ tp → tp ≤ H →
        α + Q.run.control.error < Q.run.refCoordinate z (.inr (.inl (c i))) tp →
        (∀ ℓ, ℓ ≠ i → ∀ s ∈ Icc 0 (tp : ℝ),
          Q.run.refCoordinate z (.inr (.inl (c ℓ))) s < α - Q.run.control.error) →
        (∀ s ∈ Ico 0 (tm : ℝ),
          Q.run.refCoordinate z (.inr (.inl (c i))) s < α - Q.run.control.error) →
        exclusiveFirst
          (fun k ↦ awarenessTime Q.experiment.own.data.toPhysicalNoiseData (c k) α z) H i ∧
        ∃ t ∈ Icc (tm : ℝ) tp, record Q z = (lab i, t)) ∧
      ((∀ k, ∀ s ∈ Icc 0 (H : ℝ),
          Q.run.refCoordinate z (.inr (.inl (c k))) s < α - Q.run.control.error) →
        record Q z = (o, 0))) ∧
    (∀ R R' : Set (L × ℝ),
      (∀ᵐ z ∂S.run.data.μ, z ∈ S.run.good → record S z ∈ R) →
      (∀ᵐ z ∂S'.run.data.μ, z ∈ S'.run.good → record S' z ∈ R') →
      ((∀ r ∈ R, ∀ r' ∈ R', recordsDiffer o Δ r r') →
        1 - 2 * ε ≤ (S.run.data.μ.prod S'.run.data.μ).real
          {p | recordsDiffer o Δ (record S p.1) (record S' p.2)}) ∧
      ((∀ r ∈ R, ∀ r' ∈ R', ¬ recordsDiffer o Δ r r') →
        (S.run.data.μ.prod S'.run.data.μ).real
          {p | recordsDiffer o Δ (record S p.1) (record S' p.2)} ≤ 2 * ε)) ∧
    (∀ (i j : ι) (tm tp sm sp : ℝ),
      ((lab i ≠ lab j ∨ Δ < tm - sp ∨ Δ < sm - tp) →
        ∀ t ∈ Icc tm tp, ∀ s ∈ Icc sm sp, recordsDiffer o Δ (lab i, t) (lab j, s)) ∧
      ((lab i = lab j ∧ tp - sm ≤ Δ ∧ sp - tm ≤ Δ) →
        ∀ t ∈ Icc tm tp, ∀ s ∈ Icc sm sp, ¬ recordsDiffer o Δ (lab i, t) (lab j, s)) ∧
      (∀ s, recordsDiffer o Δ (o, 0) (lab j, s) ∧ recordsDiffer o Δ (lab j, s) (o, 0))) ∧
    ¬ recordsDiffer o Δ (o, 0) (o, 0) := by
  intro record
  refine ⟨fun Q hQ ↦ ?_, fun R R' hR hR' ↦ ?_, fun i j tm tp sm sp ↦ ?_,
    fun h ↦ h (Or.inl ⟨rfl, rfl⟩)⟩
  · rcases hQ with rfl | hQ
    · exact Q.own_record_certificates hC hεu c lab o α hH
    · rw [Set.mem_singleton_iff] at hQ
      subst hQ
      exact Q.own_record_certificates hC' hεu' c lab o α hH'
  · obtain ⟨hm, hp, -⟩ := learningRun_good_spec S.run
    obtain ⟨hm', hp', -⟩ := learningRun_good_spec S'.run
    exact protected_pair_ae S.run.data.μ S'.run.data.μ hm hm'
      (show 1 - ε ≤ S.run.data.μ.real S.run.good by linarith)
      (show 1 - ε ≤ S'.run.data.μ.real S'.run.good by linarith)
      (record S) (record S') R R' hR hR' (recordsDiffer o Δ)
  · obtain ⟨h1, h2, h3, -⟩ := bracket_records o Δ (hlab i) (hlab j) tm tp sm sp
    exact ⟨h1, h2, h3⟩

/-! ### 10.15 -/

/-- 10.15 clause 1 ((CC6.1)); ORDER O28. Every part moving: the history is the full deterministic
reference, its coefficients evaluated on the complete reference with III, D4 and native modes.
Admission-and-adapter: an experiment on the mind's own noise and a verified continuing reference of
its drift on a horizon H. Own conditions: a receiver i and 0 ≤ t ≤ H. Supplied step: none.
Conclusion: every II drift of row i is 𝐝_k−(𝐋w_i)_k with the full row coefficients
𝐋=M{(1−β)𝐂𝐱^T+βx_iId} and 𝐝=M𝐂{(1−β)e_i+βx_i}; the row's propagator to t exists, is continuous and
unique, and w_i(t)=𝐔(0)w_i(0)+∫_0^t𝐔(z)𝐝(z)dz (RC1's complete row formula), every trace
r_j(λ,t)=e^{−λt}r_j(λ,0)+λ∫_0^te^{−λ(t−z)}x_j(z)dz. -/
@[clause "10.15" 1]
theorem result_10_15_clause_1 (E : StateExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference E.own.data.toPhysicalNoiseData.data H) (i : Fin N) {t : ℝ}
    (ht0 : 0 ≤ t) (htH : t ≤ H) :
    (∀ s k, assembledDrift E.own.data.toPhysicalNoiseData.data (R.input s) (R.mode s)
        (R.path.IccExtend H.coe_nonneg s) (.inl (i, k)) =
      R.rowForcing i s k - mvec (R.rowLoss i s) (R.row i s) k) ∧
    (∃ U : ℝ → Fin N → Fin N → ℝ, Continuous U ∧
      (∀ z ∈ Icc 0 t, ∀ a c, U z a c = idm a c - ∫ s in z..t, mmul (U s) (R.rowLoss i s) a c) ∧
      (∀ U' : ℝ → Fin N → Fin N → ℝ, ContinuousOn U' (Icc 0 t) →
        (∀ z ∈ Icc 0 t, ∀ a c,
          U' z a c = idm a c - ∫ s in z..t, mmul (U' s) (R.rowLoss i s) a c) →
        ∀ z ∈ Icc 0 t, U' z = U z) ∧
      ∀ k, R.row i t k =
        mvec (U 0) (R.row i 0) k + ∫ z in (0:ℝ)..t, mvec (U z) (R.rowForcing i z) k) ∧
    (∀ (j : Fin N) (l : Λ), mindTrace (R.path.IccExtend H.coe_nonneg t) j l =
      Real.exp (-E.own.data.toPhysicalNoiseData.data.rate l * t) *
          mindTrace (R.path.IccExtend H.coe_nonneg 0) j l +
        E.own.data.toPhysicalNoiseData.data.rate l * ∫ z in (0:ℝ)..t,
          Real.exp (-E.own.data.toPhysicalNoiseData.data.rate l * (t - z)) *
            mindActivity (R.path.IccExtend H.coe_nonneg z) j) :=
  result_RC1_clause_1_general E.own R i ht0 htH

/-- 10.15 clause 3 (the deadline-sensitive support threshold); ORDER O30. Held, by its own
conditions, for the threshold: the noise-free held-target probe of duration H from a common start
x⁰<α with fixed feature and pool inputs; for the varying-target test, a full reference: any
continuation solving I's noise-free equation x(t)=x(0)+∫ν(𝒯−x) on [0,H] with an interval-integrable
moving complete target 𝒯 (both writers in it). Admission-free: reals. Own conditions: ν, H>0.
Supplied step: none. Conclusion: with 𝒯_req=(α−x⁰e^{−νH})/(1−e^{−νH}), the held probe arrives by H
(some time in [0,H] at or above α) exactly when its endpoint does, exactly when 𝒯 ≥ 𝒯_req; on a
positive branch 𝒯=𝒥/𝒫−g this is 𝒥 ≥ θ_H𝒫 with θ_H=g+𝒯_req, and θ_H ≥ 1 admits no finite useful
input with 𝒥<𝒫; under the full reference with varying targets the exact replacement is
max_{0≤t≤H}{e^{−νt}x⁰+ν∫_0^te^{−ν(t−s)}𝒯(s)ds} ≥ α, exactly arrival by H, and the infimum of the
same convolution over a later holding interval [H₀,H₁] ⊆ [0,H] at least α is exactly retention
there. -/
@[clause "10.15" 3]
theorem result_10_15_clause_3 {ν H x0 α : ℝ} (hν : 0 < ν) (hH : 0 < H) (h0 : x0 < α) :
    let Treq := (α - x0 * Real.exp (-ν * H)) / (1 - Real.exp (-ν * H))
    (∀ Tg, (∃ t ∈ Icc 0 H, α ≤ referenceActivity ν Tg x0 t) ↔ α ≤ referenceActivity ν Tg x0 H) ∧
    (∀ Tg, α ≤ referenceActivity ν Tg x0 H ↔ Treq ≤ Tg) ∧
    (∀ Jv P g, 0 < P → (Treq ≤ Jv / P - g ↔ (g + Treq) * P ≤ Jv)) ∧
    (∀ Jv P g, 0 < P → Jv < P → 1 ≤ g + Treq → ¬ (g + Treq) * P ≤ Jv) ∧
    (∀ x Tg : ℝ → ℝ, ContinuousOn x (Icc 0 H) → IntervalIntegrable Tg volume 0 H →
      (∀ t ∈ Icc 0 H, x t = x 0 + ∫ w in (0:ℝ)..t, ν * (Tg w - x w)) →
      ((∃ t ∈ Icc 0 H, α ≤ x t) ↔ α ≤ sSup ((fun t ↦ Real.exp (-(ν * t)) * x 0 +
          ν * ∫ s in (0:ℝ)..t, Real.exp (-(ν * (t - s))) * Tg s) '' Icc 0 H)) ∧
      ∀ H0 H1 : ℝ, H0 ≤ H1 → Icc H0 H1 ⊆ Icc 0 H →
        ((∀ t ∈ Icc H0 H1, α ≤ x t) ↔ α ≤ sInf ((fun t ↦ Real.exp (-(ν * t)) * x 0 +
          ν * ∫ s in (0:ℝ)..t, Real.exp (-(ν * (t - s))) * Tg s) '' Icc H0 H1))) := by
  intro Treq
  have he : Real.exp (-ν * H) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have he0 := Real.exp_pos (-ν * H)
  have hend : ∀ Tg, α ≤ referenceActivity ν Tg x0 H ↔ Treq ≤ Tg := by
    intro Tg
    simp only [Treq, referenceActivity]
    rw [div_le_iff₀ (by linarith)]
    constructor <;> intro h <;> nlinarith
  refine ⟨fun Tg ↦ ⟨fun ⟨t, ht, h⟩ ↦ ?_, fun h ↦ ⟨H, ⟨hH.le, le_rfl⟩, h⟩⟩, hend,
    fun Jv P g hP ↦ ?_, fun Jv P g hP hJ hθ h ↦ ?_,
    fun x Tg hx hT heq ↦ varying_target_reads hH.le x Tg hx hT heq α⟩
  · rcases le_total x0 Tg with hx | hx
    · exact h.trans (referenceActivity_time_mono hν.le hx ht.2)
    · exfalso
      have : referenceActivity ν Tg x0 t ≤ x0 := by
        unfold referenceActivity
        have : Real.exp (-ν * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1])
        nlinarith [Real.exp_pos (-ν * t)]
      linarith
  · rw [le_sub_iff_add_le, le_div_iff₀ hP]
    constructor <;> intro h <;> linarith
  · nlinarith

set_option linter.flexible false in
/-- 10.15 clause 4 ((CC6.3)–(CC6.4) and the retained member); ORDER O28. Every part held, by the
comparison's own conditions: CT1's constant gain m, no primary delivery, q=0 throughout, P,A
coholding at a with B,Q absent and zero drives (the held row is 10.16 clause 1). Admission-free:
reals and the held row. Own conditions: as displayed. Supplied step: none. Conclusion: from the
clique at w₀ (all nine links, Q unused) the parent's row is w_++(w₀−w_∞)e^{−λ₊d} on P,A, w₀e^{−λ_bd}
on B and zero on Q, and B's row is w₀e^{−λ_pd} on P,A and w₀ on itself (λ_b=βma, λ_p=2(1−β)ma²,
λ₊=λ_b+λ_p, w_∞=βa/(2(1−β)a+β)): the active receivers' absent-sender links decay by binding and the
inactive B row loses its predictors by prediction, no writer suppressed; on the held B cue the
parent passes at θ_H∈(0,1/2) exactly while d ≤ d_c=λ_b⁻¹log((1−2θ_H)J₀/(θ_HH₀)) (J₀=w₀h, H₀=σ+U+w₀h,
pool H₀+2J₀e^{−λ_bd}), so rejection is d>d_c and with blocks of length ℓ the first rejected block is
1+⌊d_c/ℓ⌋ (d_c ≥ 0); and on the unchanged A probe (useful input w₊(d)h, pool
K+{2w₊(d)+w₀e^{−λ_pd}}h, K=σ+U>0, h>0) the useful share strictly increases in d ≥ 0 when
0<w₀<w_∞, λ₊>0 and λ_p ≥ 0 (w₊ increases from w₀<w_∞ while the last competing coefficient
decreases), so a strict initial acceptance of A (share above θ at d=0) is retained at every d ≥ 0
in this comparison. -/
@[clause "10.15" 4]
theorem result_10_15_clause_4 :
    (∀ m β a w0 d : ℝ, a ≠ 0 → (1 - β) * (2 * a ^ 2) + β * a ≠ 0 →
      coholdRow m β 0 a ![a, a, 0, 0] ![w0, w0, w0, 0] d =
        ![β * a / (2 * (1 - β) * a + β) + (w0 - β * a / (2 * (1 - β) * a + β)) *
            Real.exp (-(m * ((1 - β) * (2 * a ^ 2) + β * a) * d)),
          β * a / (2 * (1 - β) * a + β) + (w0 - β * a / (2 * (1 - β) * a + β)) *
            Real.exp (-(m * ((1 - β) * (2 * a ^ 2) + β * a) * d)),
          w0 * Real.exp (-(m * β * a * d)), 0]) ∧
    (∀ m β a w0 d : ℝ, a ≠ 0 → 1 - β ≠ 0 →
      coholdRow m β 0 0 ![a, a, 0, 0] ![w0, w0, w0, 0] d =
        ![w0 * Real.exp (-(m * ((1 - β) * (2 * a ^ 2)) * d)),
          w0 * Real.exp (-(m * ((1 - β) * (2 * a ^ 2)) * d)), w0, 0]) ∧
    (∀ θ J0 H0 lam d : ℝ, 0 < θ → θ < 1 / 2 → 0 < J0 → 0 < H0 → 0 < lam →
      (θ * (H0 + 2 * J0 * Real.exp (-(lam * d))) ≤ J0 * Real.exp (-(lam * d)) ↔
        d ≤ Real.log ((1 - 2 * θ) * J0 / (θ * H0)) / lam)) ∧
    (∀ dc ℓ : ℝ, 0 ≤ dc → 0 < ℓ → ∀ k : ℕ, dc < k * ℓ ↔ ⌊dc / ℓ⌋₊ + 1 ≤ k) ∧
    (∀ m β a w0 h K : ℝ, 0 < m * ((1 - β) * (2 * a ^ 2) + β * a) →
      0 ≤ m * ((1 - β) * (2 * a ^ 2)) → 0 < w0 → w0 < β * a / (2 * (1 - β) * a + β) → 0 < h →
      0 < K →
      let share := fun d : ℝ ↦ (β * a / (2 * (1 - β) * a + β) +
          (w0 - β * a / (2 * (1 - β) * a + β)) *
            Real.exp (-(m * ((1 - β) * (2 * a ^ 2) + β * a) * d))) * h /
        (K + (2 * (β * a / (2 * (1 - β) * a + β) + (w0 - β * a / (2 * (1 - β) * a + β)) *
            Real.exp (-(m * ((1 - β) * (2 * a ^ 2) + β * a) * d))) +
          w0 * Real.exp (-(m * ((1 - β) * (2 * a ^ 2)) * d))) * h)
      StrictMonoOn share (Ici 0) ∧ ∀ θ : ℝ, θ < share 0 → ∀ d, 0 ≤ d → θ < share d) := by
  refine ⟨fun m β a w0 d ha hd ↦ ?_, fun m β a w0 d ha hβ ↦ ?_,
    fun θ J0 H0 lam d hθ hθ2 hJ hH hl ↦ ?_, fun dc ℓ h0 hℓ k ↦ lt_mul_iff_floor_succ_le h0 hℓ k,
    fun m β a w0 h K hl hlp hw0 hw hh hK ↦ ?_⟩
  · have hA : (∑ l : Fin 4, (![a, a, 0, 0] : Fin 4 → ℝ) l ^ 2) = 2 * a ^ 2 := by
      simp [Fin.sum_univ_four]; ring
    have hS : (∑ l : Fin 4, (![a, a, 0, 0] : Fin 4 → ℝ) l * (![w0, w0, w0, 0] : Fin 4 → ℝ) l) =
        2 * a * w0 := by simp [Fin.sum_univ_four]; ring
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
    have hd2 : 2 * (1 - β) * a + β ≠ 0 := by
      intro h; apply hd; linear_combination a * h
    funext j
    fin_cases j <;> simp only [coholdRow, hA, hS] <;> simp <;> field_simp <;> ring
  · have hA : (∑ l : Fin 4, (![a, a, 0, 0] : Fin 4 → ℝ) l ^ 2) = 2 * a ^ 2 := by
      simp [Fin.sum_univ_four]; ring
    have hS : (∑ l : Fin 4, (![a, a, 0, 0] : Fin 4 → ℝ) l * (![w0, w0, w0, 0] : Fin 4 → ℝ) l) =
        2 * a * w0 := by simp [Fin.sum_univ_four]; ring
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
    funext j
    fin_cases j <;> simp only [coholdRow, hA, hS] <;> simp <;> field_simp <;> ring
  · have he := Real.exp_pos (-(lam * d))
    have h12 : 0 < 1 - 2 * θ := by linarith
    have hr : 0 < θ * H0 / ((1 - 2 * θ) * J0) := div_pos (mul_pos hθ hH) (mul_pos h12 hJ)
    have step1 : θ * (H0 + 2 * J0 * Real.exp (-(lam * d))) ≤ J0 * Real.exp (-(lam * d)) ↔
        θ * H0 / ((1 - 2 * θ) * J0) ≤ Real.exp (-(lam * d)) := by
      rw [div_le_iff₀ (mul_pos h12 hJ)]; constructor <;> intro h <;> nlinarith
    rw [step1, ← Real.log_le_iff_le_exp hr, le_div_iff₀ hl,
      show θ * H0 / ((1 - 2 * θ) * J0) = ((1 - 2 * θ) * J0 / (θ * H0))⁻¹ by rw [inv_div],
      Real.log_inv]
    constructor <;> intro h <;> linarith
  · intro share
    have hmono : StrictMonoOn share (Ici 0) := shedding_share_strictMono
      (lp := m * ((1 - β) * (2 * a ^ 2))) (lplus := m * ((1 - β) * (2 * a ^ 2) + β * a))
      (winf := β * a / (2 * (1 - β) * a + β)) hlp hl hw0 hw hh hK
    exact ⟨hmono, fun θ hθ d hd ↦
      hθ.trans_le (hmono.monotoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hd) hd)⟩

/-- 10.15 clause 5 ((CC6.5)–(CC6.6)); ORDER O28. Every part held, by the comparison's own
conditions: CT1's constant gain m, zero block drives, activity and presence a on the coholding group
and zero elsewhere, no primary delivery, q=0 throughout, the calendar fixed (each row is 10.16
clause 1's held row over its block). Admission-free: reals and the held rows. Own conditions: a ≠ 0
and the active damping nonzero; for the signs 0<k=rs<r<1, w₀>0 and w_∞>w₀/2. Supplied step: none.
Conclusion: alternating blocks of length ℓ coholding {P,A} then {Q,B} from the clique {P,A,B} at w₀
(Q unused) give after n cycles exactly the bank listed in full: every P,A entry p_n=w_∞+(w₀−w_∞)k^n;
Q's incoming B,Q entries q_n=w_∞(1−k^n); P,A's incoming B entries c_n=(w₀/2)(r^n+k^n) and incoming Q
entries −d_n, d_n=(w₀/2)(r^n−k^n); B's incoming P,A entries w₀k^n, self q_n+c_n, incoming Q q_n−d_n;
Q's incoming P,A entries 0 (r=e^{−βmaℓ}, s=e^{−2(1−β)ma²ℓ}, w_∞=βa/(2(1−β)a+β)): the negative P,Q
link is written by prediction, not installed; for n ≥ 1, d_n>0 and q_n−d_n>0; and (CC6.6): on the
held cues at feature activity h ≥ 0 with pools K₀ plus every receiver's positive raw input
(positive-part transform), for mβaℓ, 2(1−β)ma²ℓ ≥ 0, w₀ ≥ 0, w_∞ ≥ w₀/2, the four reads on the
bank after n cycles (P accepts the A cue, P rejects the B cue, Q accepts the B cue, B returns on
the Q cue, at the required share θ_H) are exactly p_nh ≥ θ_H𝒫_A(n), c_nh<θ_H𝒫_B(n),
q_nh ≥ θ_H𝒫_B(n), (q_n−d_n)h ≥ θ_H𝒫_Q(n) with 𝒫_A(n)=K₀+(2p_n+w₀k^n)h, 𝒫_B(n)=K₀+(3c_n+2q_n)h,
𝒫_Q(n)=K₀+(2q_n−d_n)h (P's and A's negative Q links clipped), so the exact first split-and-return
cycle n_split=min{n ≥ 1: the four tests} is the least cycle n ≥ 1 whose bank passes the four reads
(none if the set is empty). -/
@[clause "10.15" 5]
theorem result_10_15_clause_5 {m β a ℓ w0 : ℝ} (ha : a ≠ 0)
    (hd1 : (1 - β) * (2 * a ^ 2) + β * a ≠ 0) :
    let r := Real.exp (-(m * β * a * ℓ))
    let s := Real.exp (-(m * ((1 - β) * (2 * a ^ 2)) * ℓ))
    (∀ n : ℕ, (splitCycle m β a ℓ)^[n]
        ![![w0, w0, w0, 0], ![w0, w0, w0, 0], ![w0, w0, w0, 0], ![0, 0, 0, 0]] =
      splitBank β a w0 r s n) ∧
    (∀ (n : ℕ) (r' k winf : ℝ), 1 ≤ n → 0 < w0 → 0 ≤ k → k < r' → r' < 1 → w0 / 2 < winf →
      0 < w0 / 2 * (r' ^ n - k ^ n) ∧ 0 < winf * (1 - k ^ n) - w0 / 2 * (r' ^ n - k ^ n)) ∧
    (∀ θ K0 h : ℝ, 0 ≤ h → 0 ≤ w0 → w0 / 2 ≤ β * a / (2 * (1 - β) * a + β) →
      0 ≤ m * β * a * ℓ → 0 ≤ m * ((1 - β) * (2 * a ^ 2)) * ℓ →
      (∀ n : ℕ, splitReads θ K0 h ((splitCycle m β a ℓ)^[n]
          ![![w0, w0, w0, 0], ![w0, w0, w0, 0], ![w0, w0, w0, 0], ![0, 0, 0, 0]]) ↔
        splitTests θ K0 h w0 (β * a / (2 * (1 - β) * a + β)) r (r * s) n) ∧
      ∀ n : ℕ, IsLeast {n : ℕ | 1 ≤ n ∧ splitReads θ K0 h ((splitCycle m β a ℓ)^[n]
          ![![w0, w0, w0, 0], ![w0, w0, w0, 0], ![w0, w0, w0, 0], ![0, 0, 0, 0]])} n ↔
        IsLeast {n : ℕ | 1 ≤ n ∧
          splitTests θ K0 h w0 (β * a / (2 * (1 - β) * a + β)) r (r * s) n} n) := by
  intro r s
  refine ⟨fun n ↦ splitCycle_iterate ha hd1 rfl rfl w0 n,
    fun n r' k winf hn hw0 hk0 hkr hr1 hwin ↦ ?_, fun θ K0 h hh hw0 hwinf hb hp ↦ ?_⟩
  swap
  · have hr1 : r ≤ 1 := by
      change Real.exp (-(m * β * a * ℓ)) ≤ 1
      exact Real.exp_le_one_iff.2 (by linarith)
    have hs1 : s ≤ 1 := by
      change Real.exp (-(m * ((1 - β) * (2 * a ^ 2)) * ℓ)) ≤ 1
      exact Real.exp_le_one_iff.2 (by linarith)
    have hiff := fun n ↦ splitReads_iff ha hd1 (rfl : Real.exp (-(m * β * a * ℓ)) = r)
      (rfl : Real.exp (-(m * ((1 - β) * (2 * a ^ 2)) * ℓ)) = s) (θ := θ) (K0 := K0) hh hw0
      hwinf hr1 hs1 n
    have hset : {n : ℕ | 1 ≤ n ∧ splitReads θ K0 h ((splitCycle m β a ℓ)^[n]
        ![![w0, w0, w0, 0], ![w0, w0, w0, 0], ![w0, w0, w0, 0], ![0, 0, 0, 0]])} =
        {n : ℕ | 1 ≤ n ∧ splitTests θ K0 h w0 (β * a / (2 * (1 - β) * a + β)) r (r * s) n} :=
      Set.ext fun n ↦ and_congr_right fun _ ↦ hiff n
    exact ⟨hiff, fun n ↦ by rw [hset]⟩
  have hn0 : n ≠ 0 := by omega
  have hrk : k ^ n < r' ^ n := pow_lt_pow_left₀ hkr hk0 hn0
  have hr1n : r' ^ n < 1 := pow_lt_one₀ (hk0.trans hkr.le) hr1 hn0
  have hk1 : k ^ n < 1 := hrk.trans hr1n
  refine ⟨by nlinarith, ?_⟩
  have h1 : w0 / 2 * (r' ^ n - k ^ n) < w0 / 2 * (1 - k ^ n) := by nlinarith
  have h2 : w0 / 2 * (1 - k ^ n) < winf * (1 - k ^ n) := by nlinarith
  linarith

/-- 10.15 clause 6 ((CC6.7), the finite count); ORDER O30. Held, by the comparison's own conditions
(clause 5's bank on the held cues: feature activity h, pool K₀=σ+U plus the bank's charges).
Admission-free: reals. Own conditions: w₀,h,K₀>0, 0<θ_H<1/2, 0 ≤ k<r<1, w₀<w_∞; for finiteness the
initial parent acceptance w₀h>θ_H(K₀+3w₀h) and L_Q=(1−2θ_H)w_∞h−θ_HK₀>0. Supplied step: none.
Conclusion: with 𝒫_B(n)=K₀+(3c_n+2q_n)h and 𝒫_Q(n)=K₀+(2q_n−d_n)h, the new whole's two margins are
at least L_Q−h{(1−2θ_H)w_∞+3θ_Hw₀}r^n and L_Q−h{(1−2θ_H)w_∞+(1−θ_H)w₀/2}r^n (whatever the sign of
L_Q); once r^n ≤ ζ_*=min{1/2,θ_HK₀/(2w₀h),L_Q/(2C_*)} (C_* the larger coefficient) both are at
least L_Q/2 and the parent's B margin c_nh<θ_H𝒫_B(n) holds; every n ≥ ⌈log(1/ζ_*)/(−log r)⌉ has
r^n ≤ ζ_*; and, with the initial parent acceptance and L_Q>0, the parent accepts the A cue and its
return at every cycle (p_nh ≥ θ_H𝒫_A(n), its share rising from the accepted initial share), every
n ≥ ⌈log(1/ζ_*)/(−log r)⌉ passes all four tests of (CC6.6), so (CC6.6) is finite: some n ≥ 1, at
most max(1,⌈log(1/ζ_*)/(−log r)⌉), passes them, its comparison taking 2n coholding blocks of length
ℓ (duration 2nℓ). -/
@[clause "10.15" 6]
theorem result_10_15_clause_6 {w0 winf h K0 θ r k : ℝ} (hw0 : 0 < w0) (hh : 0 < h)
    (hK : 0 < K0) (hθ : 0 < θ) (hθ2 : θ < 1 / 2) (hk0 : 0 ≤ k) (hkr : k < r) (hr1 : r < 1)
    (hwin : w0 < winf) :
    let q := fun n : ℕ ↦ winf * (1 - k ^ n)
    let c := fun n : ℕ ↦ w0 / 2 * (r ^ n + k ^ n)
    let d := fun n : ℕ ↦ w0 / 2 * (r ^ n - k ^ n)
    let LQ := (1 - 2 * θ) * winf * h - θ * K0
    let C1 := h * ((1 - 2 * θ) * winf + 3 * θ * w0)
    let C2 := h * ((1 - 2 * θ) * winf + (1 - θ) * w0 / 2)
    (∀ n : ℕ, LQ - C1 * r ^ n ≤ q n * h - θ * (K0 + (3 * c n + 2 * q n) * h) ∧
      LQ - C2 * r ^ n ≤ (q n - d n) * h - θ * (K0 + (2 * q n - d n) * h)) ∧
    (∀ n : ℕ, r ^ n ≤ min (1 / 2) (min (θ * K0 / (2 * w0 * h)) (LQ / (2 * max C1 C2))) →
      LQ / 2 ≤ q n * h - θ * (K0 + (3 * c n + 2 * q n) * h) ∧
      LQ / 2 ≤ (q n - d n) * h - θ * (K0 + (2 * q n - d n) * h) ∧
      c n * h < θ * (K0 + (3 * c n + 2 * q n) * h)) ∧
    (∀ (ζ : ℝ) (n : ℕ), 0 < ζ → ⌈Real.log (1 / ζ) / (-Real.log r)⌉₊ ≤ n → r ^ n ≤ ζ) ∧
    (θ * (K0 + 3 * w0 * h) < w0 * h → 0 < LQ →
      (∀ n : ℕ, θ * (K0 + (2 * (winf + (w0 - winf) * k ^ n) + w0 * k ^ n) * h) ≤
        (winf + (w0 - winf) * k ^ n) * h) ∧
      (∀ n : ℕ, ⌈Real.log (1 / min (1 / 2) (min (θ * K0 / (2 * w0 * h))
          (LQ / (2 * max C1 C2)))) / (-Real.log r)⌉₊ ≤ n → splitTests θ K0 h w0 winf r k n) ∧
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ max 1 ⌈Real.log (1 / min (1 / 2) (min (θ * K0 / (2 * w0 * h))
          (LQ / (2 * max C1 C2)))) / (-Real.log r)⌉₊ ∧ splitTests θ K0 h w0 winf r k n) := by
  intro q c d LQ C1 C2
  have hr0 : 0 < r := hk0.trans_lt hkr
  have hkn : ∀ n : ℕ, k ^ n ≤ r ^ n := fun n ↦ pow_le_pow_left₀ hk0 hkr.le n
  have hk1 : ∀ n : ℕ, k ^ n ≤ 1 := fun n ↦ pow_le_one₀ hk0 (hkr.trans hr1).le
  have hrn0 : ∀ n : ℕ, 0 ≤ r ^ n := fun n ↦ pow_nonneg hr0.le n
  have hkn0 : ∀ n : ℕ, 0 ≤ k ^ n := fun n ↦ pow_nonneg hk0 n
  have h12 : 0 < 1 - 2 * θ := by linarith
  have hwin0 : 0 < winf := hw0.trans hwin
  have hcle : ∀ n : ℕ, c n ≤ w0 * r ^ n := fun n ↦ by
    change w0 / 2 * (r ^ n + k ^ n) ≤ w0 * r ^ n
    have := mul_le_mul_of_nonneg_left (add_le_add_left (hkn n) (r ^ n))
      (by positivity : (0:ℝ) ≤ w0 / 2)
    linarith
  have hdle : ∀ n : ℕ, d n ≤ w0 / 2 * r ^ n := fun n ↦ by
    change w0 / 2 * (r ^ n - k ^ n) ≤ w0 / 2 * r ^ n
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (hkn0 n)) (by positivity)
  have hm1 : ∀ n : ℕ, LQ - C1 * r ^ n ≤ q n * h - θ * (K0 + (3 * c n + 2 * q n) * h) := by
    intro n
    have e : q n * h - θ * (K0 + (3 * c n + 2 * q n) * h) =
        LQ - (1 - 2 * θ) * winf * h * k ^ n - 3 * θ * h * c n := by
      simp only [q, LQ]; ring
    rw [e]
    have t1 : (1 - 2 * θ) * winf * h * k ^ n ≤ (1 - 2 * θ) * winf * h * r ^ n :=
      mul_le_mul_of_nonneg_left (hkn n) (by positivity)
    have t2 : 3 * θ * h * c n ≤ 3 * θ * h * (w0 * r ^ n) :=
      mul_le_mul_of_nonneg_left (hcle n) (by positivity)
    have e1 : C1 * r ^ n = (1 - 2 * θ) * winf * h * r ^ n + 3 * θ * h * (w0 * r ^ n) := by
      simp only [C1]; ring
    linarith
  have hm2 : ∀ n : ℕ, LQ - C2 * r ^ n ≤ (q n - d n) * h - θ * (K0 + (2 * q n - d n) * h) := by
    intro n
    have e : (q n - d n) * h - θ * (K0 + (2 * q n - d n) * h) =
        LQ - (1 - 2 * θ) * winf * h * k ^ n - (1 - θ) * h * d n := by
      simp only [q, LQ]; ring
    rw [e]
    have t1 : (1 - 2 * θ) * winf * h * k ^ n ≤ (1 - 2 * θ) * winf * h * r ^ n :=
      mul_le_mul_of_nonneg_left (hkn n) (by positivity)
    have t2 : (1 - θ) * h * d n ≤ (1 - θ) * h * (w0 / 2 * r ^ n) :=
      mul_le_mul_of_nonneg_left (hdle n) (by nlinarith)
    have e2 : C2 * r ^ n = (1 - 2 * θ) * winf * h * r ^ n + (1 - θ) * h * (w0 / 2 * r ^ n) := by
      simp only [C2]; ring
    linarith
  have hsec : ∀ n : ℕ,
      r ^ n ≤ min (1 / 2) (min (θ * K0 / (2 * w0 * h)) (LQ / (2 * max C1 C2))) →
      LQ / 2 ≤ q n * h - θ * (K0 + (3 * c n + 2 * q n) * h) ∧
      LQ / 2 ≤ (q n - d n) * h - θ * (K0 + (2 * q n - d n) * h) ∧
      c n * h < θ * (K0 + (3 * c n + 2 * q n) * h) := by
    intro n hn
    have hC1 : 0 < C1 := by simp only [C1]; positivity
    have hC2 : 0 < C2 := by
      have h1θ : 0 < 1 - θ := by linarith
      have := mul_pos h1θ hw0
      exact mul_pos hh (add_pos (mul_pos h12 hwin0) (by linarith))
    have hCm : 0 < max C1 C2 := lt_max_of_lt_left hC1
    have hz3 : r ^ n ≤ LQ / (2 * max C1 C2) :=
      (hn.trans (min_le_right _ _)).trans (min_le_right _ _)
    have hz2 : r ^ n ≤ θ * K0 / (2 * w0 * h) :=
      (hn.trans (min_le_right _ _)).trans (min_le_left _ _)
    have hb : max C1 C2 * r ^ n ≤ LQ / 2 := by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < 2 * max C1 C2)] at hz3; nlinarith
    have hb1 : C1 * r ^ n ≤ LQ / 2 := le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (hrn0 n)) hb
    have hb2 : C2 * r ^ n ≤ LQ / 2 := le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (hrn0 n)) hb
    refine ⟨by linarith [hm1 n], by linarith [hm2 n], ?_⟩
    have hc : c n * h ≤ θ * K0 / 2 := by
      have := mul_le_mul_of_nonneg_right ((hcle n).trans (mul_le_mul_of_nonneg_left hz2 hw0.le))
        hh.le
      have e : w0 * (θ * K0 / (2 * w0 * h)) * h = θ * K0 / 2 := by field_simp
      linarith
    have hq0 : 0 ≤ q n := by simp only [q]; nlinarith [hk1 n]
    have hc0 : 0 ≤ c n := by simp only [c]; nlinarith [hrn0 n, hkn0 n]
    have hX : 0 ≤ θ * ((3 * c n + 2 * q n) * h) :=
      mul_nonneg hθ.le (mul_nonneg (by linarith) hh.le)
    have e : θ * (K0 + (3 * c n + 2 * q n) * h) = θ * K0 + θ * ((3 * c n + 2 * q n) * h) := by
      ring
    have : 0 < θ * K0 := mul_pos hθ hK
    linarith
  have hthird : ∀ (ζ : ℝ) (n : ℕ), 0 < ζ → ⌈Real.log (1 / ζ) / (-Real.log r)⌉₊ ≤ n →
      r ^ n ≤ ζ := by
    intro ζ n hζ hn
    have hlr : Real.log r < 0 := Real.log_neg hr0 hr1
    rw [Nat.ceil_le, div_le_iff₀ (by linarith), one_div, Real.log_inv] at hn
    rw [← Real.log_le_log_iff (pow_pos hr0 n) hζ, Real.log_pow]
    linarith
  refine ⟨fun n ↦ ⟨hm1 n, hm2 n⟩, hsec, hthird, fun hacc hLQ ↦ ?_⟩
  have hA : ∀ n : ℕ, θ * (K0 + (2 * (winf + (w0 - winf) * k ^ n) + w0 * k ^ n) * h) ≤
      (winf + (w0 - winf) * k ^ n) * h := by
    intro n
    have hp : w0 ≤ winf + (w0 - winf) * k ^ n := by nlinarith [hk1 n]
    have hkw : w0 * k ^ n ≤ w0 := by nlinarith [hk1 n, hkn0 n]
    have e1 : 0 ≤ (1 - 2 * θ) * ((winf + (w0 - winf) * k ^ n) - w0) * h :=
      mul_nonneg (mul_nonneg h12.le (sub_nonneg.2 hp)) hh.le
    have e2 : 0 ≤ θ * (w0 - w0 * k ^ n) * h :=
      mul_nonneg (mul_nonneg hθ.le (sub_nonneg.2 hkw)) hh.le
    linarith
  have hζ : 0 < min (1 / 2) (min (θ * K0 / (2 * w0 * h)) (LQ / (2 * max C1 C2))) := by
    have hC1 : 0 < C1 := by simp only [C1]; positivity
    exact lt_min (by norm_num) (lt_min (by positivity)
      (div_pos hLQ (mul_pos two_pos (lt_max_of_lt_left hC1))))
  have htests : ∀ n : ℕ, ⌈Real.log (1 / min (1 / 2) (min (θ * K0 / (2 * w0 * h))
      (LQ / (2 * max C1 C2)))) / (-Real.log r)⌉₊ ≤ n → splitTests θ K0 h w0 winf r k n := by
    intro n hn
    obtain ⟨h1, h2, h3⟩ := hsec n (hthird _ n hζ hn)
    simp only [q, c, d] at h1 h2 h3
    exact ⟨hA n, h3, by linarith, by linarith⟩
  exact ⟨hA, htests, _, le_max_left _ _, le_rfl, htests _ (le_max_right _ _)⟩

/-- 10.15 clause 7 (the evaluated split); ORDER O28. Held, by the comparison's own conditions:
clause 5's alternating calendar with a=h=1/5, β=9/10, w₀=1/10, σ=17/1000, U=1/20 (K₀=67/1000), the
held cues and θ_H=7/50. Admission-free: reals. Own conditions: a gain and block length with
mℓ=250log(100/99). Supplied step: none. Conclusion: r=e^{−βmaℓ}=(99/100)^45 and
s=e^{−2(1−β)ma²ℓ}=(99/100)^2, so k=(99/100)^47; w_∞=9/47; the initial parent share 20/127 and the
limiting Q share w_∞h/(K₀+2w_∞h) exceed 7/50; exact rational substitution in (CC6.6)'s four tests
fails at cycle one and passes at cycle two (the first comparison split); ζ_*=469/2000 and the
sufficient count ⌈log(1/ζ_*)/(−log r)⌉ is 4; and at that count the parent's B share is below
θ_H/2=7/100<g. -/
@[clause "10.15" 7]
theorem result_10_15_clause_7 (m ℓ : ℝ) (hml : m * ℓ = 250 * Real.log (100 / 99)) :
    let w0 : ℝ := 1 / 10
    let winf : ℝ := 9 / 47
    let h : ℝ := 1 / 5
    let K0 : ℝ := 67 / 1000
    let θ : ℝ := 7 / 50
    let r : ℝ := (99 / 100) ^ 45
    let k : ℝ := (99 / 100) ^ 47
    let p := fun n : ℕ ↦ winf + (w0 - winf) * k ^ n
    let q := fun n : ℕ ↦ winf * (1 - k ^ n)
    let c := fun n : ℕ ↦ w0 / 2 * (r ^ n + k ^ n)
    let d := fun n : ℕ ↦ w0 / 2 * (r ^ n - k ^ n)
    let tests := fun n : ℕ ↦ θ * (K0 + (2 * p n + w0 * k ^ n) * h) ≤ p n * h ∧
      c n * h < θ * (K0 + (3 * c n + 2 * q n) * h) ∧
      θ * (K0 + (3 * c n + 2 * q n) * h) ≤ q n * h ∧
      θ * (K0 + (2 * q n - d n) * h) ≤ (q n - d n) * h
    let LQ := (1 - 2 * θ) * winf * h - θ * K0
    let C1 := h * ((1 - 2 * θ) * winf + 3 * θ * w0)
    let C2 := h * ((1 - 2 * θ) * winf + (1 - θ) * w0 / 2)
    Real.exp (-(m * (9 / 10) * (1 / 5) * ℓ)) = r ∧
    Real.exp (-(m * ((1 - 9 / 10) * (2 * (1 / 5) ^ 2)) * ℓ)) = (99 / 100) ^ 2 ∧
    r * (99 / 100) ^ 2 = k ∧
    (9 / 10 : ℝ) * (1 / 5) / (2 * (1 - 9 / 10) * (1 / 5) + 9 / 10) = winf ∧
    θ < w0 * h / (K0 + 3 * (w0 * h)) ∧ θ < winf * h / (K0 + 2 * (winf * h)) ∧
    ¬ tests 1 ∧ tests 2 ∧
    min (1 / 2) (min (θ * K0 / (2 * w0 * h)) (LQ / (2 * max C1 C2))) = 469 / 2000 ∧
    ⌈Real.log (1 / (469 / 2000)) / (-Real.log r)⌉₊ = 4 ∧
    c 4 * h / (K0 + (3 * c 4 + 2 * q 4) * h) < θ / 2 := by
  intro w0 winf h K0 θ r k p q c d tests LQ C1 C2
  have hl : Real.log (99 / 100) = -Real.log (100 / 99) := by
    rw [← Real.log_inv, inv_div]
  have h1 : (0 : ℝ) < Real.log (100 / 99) := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, by simp only [r, k]; ring, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_,
    ?_⟩
  · rw [show -(m * (9 / 10) * (1 / 5) * ℓ) = ((45 : ℕ) : ℝ) * Real.log (99 / 100) by
      rw [hl]; push_cast; linear_combination (-(9 / 50)) * hml, Real.exp_nat_mul,
      Real.exp_log (by norm_num)]
  · rw [show -(m * ((1 - 9 / 10) * (2 * (1 / 5) ^ 2)) * ℓ) = ((2 : ℕ) : ℝ) * Real.log (99 / 100) by
      rw [hl]; push_cast; linear_combination (-(1 / 125)) * hml, Real.exp_nat_mul,
      Real.exp_log (by norm_num)]
  · simp only [tests, p, q, c, d, r, k, w0, winf, h, K0, θ]
    norm_num
  · simp only [tests, p, q, c, d, r, k, w0, winf, h, K0, θ]
    norm_num
  · simp only [LQ, C1, C2, w0, winf, h, K0, θ]
    norm_num [min_def, max_def]
  · have hr : -Real.log r = 45 * Real.log (100 / 99) := by
      simp only [r]; rw [Real.log_pow, hl]; push_cast; ring
    have hlo : 135 * Real.log (100 / 99) < Real.log (2000 / 469) := by
      rw [show (135 : ℝ) * Real.log (100 / 99) = Real.log ((100 / 99) ^ 135) by
        rw [Real.log_pow]; push_cast; ring]
      exact Real.log_lt_log (by positivity) (by norm_num)
    have hhi : Real.log (2000 / 469) ≤ 180 * Real.log (100 / 99) := by
      rw [show (180 : ℝ) * Real.log (100 / 99) = Real.log ((100 / 99) ^ 180) by
        rw [Real.log_pow]; push_cast; ring]
      exact Real.log_le_log (by norm_num) (by norm_num)
    rw [hr, Nat.ceil_eq_iff (by norm_num), one_div, inv_div]
    constructor
    · rw [lt_div_iff₀ (by positivity)]; push_cast; linarith
    · rw [div_le_iff₀ (by positivity)]; push_cast; linarith
  · simp only [q, c, r, k, w0, winf, h, K0, θ]
    norm_num

/-- 10.15 clause 8 ((CC6.8) and its evaluated banks); ORDER O28. Held, by its own conditions:
11.14's symmetric test applied to the complete post-history bank (N contents, equal pair relation
w>0 with diagonals, cue input ℐ ≥ 0, complete outside load ℋ>0); the banks are CT1's (constant gain,
no primary delivery, unqualified focus). Admission-free: reals and the comparison's solutions at a
rate ν>0. Own conditions: SF3's bistability and 1 ≤ m_* ≤ N, x_need>0. Supplied step: none; 11.14's
characterization. Conclusion: subcritical sparse launches return to zero and sufficient ones recruit
exactly under (m_*−1)x_need/N<y₋<m_*x_need/N and y₊>x_need, with the rise from x⁰ toward a held
target 𝒯_rise>x_need reaching x_need at ν⁻¹log((𝒯_rise−x⁰)/(𝒯_rise−x_need)); the acquired bank
w=3/50 gives two seeds at 1/50 the useful share 0.0024/0.0242<g (every target zero), and from that
bank the further dose mΔt=(125/24)log(51/35) of three-content coholding at 1/5 raises it to 1/10
(the bank w=1/10 recruits with two seeds, 10.11 clause 6). -/
@[clause "10.15" 8]
theorem result_10_15_clause_8 {ν I W Hx g need : ℝ} {M mstar : ℕ} (hν : 0 < ν) (hM : 1 ≤ M)
    (hI : 0 ≤ I) (hW : 0 < W) (hH : 0 < Hx) (hn : 0 < need) (hD0 : 0 < symD0 M I Hx g)
    (hD1 : symD1 M I W Hx g < 0)
    (hdisc : 4 * ((M : ℝ) ^ 2 * W) * symD0 M I Hx g < symD1 M I W Hx g ^ 2)
    (hm1 : 1 ≤ mstar) (hmM : mstar ≤ M) :
    ((((mstar : ℝ) - 1) * need / M < symRootLow M I W Hx g ∧
      symRootLow M I W Hx g < mstar * need / M ∧ need < symRootHigh M I W Hx g) ↔
    ((∀ m : ℕ, 1 ≤ m → m < mstar → ∀ S : Finset (Fin M), S.card = m →
        ∀ x : Fin M → ℝ → ℝ, SymSystemSolution ν I W Hx g x →
          (∀ j, x j 0 = sparseLaunch S need j) → ∀ j, Tendsto (x j) atTop (𝓝 0)) ∧
     (∀ m : ℕ, mstar ≤ m → m ≤ M → ∀ S : Finset (Fin M), S.card = m →
        ∀ x : Fin M → ℝ → ℝ, SymSystemSolution ν I W Hx g x →
          (∀ j, x j 0 = sparseLaunch S need j) → ∃ T, ∀ t, T ≤ t → ∀ j, need < x j t))) ∧
    (∀ Trise x0, x0 < need → need < Trise →
      referenceActivity ν Trise x0 (passageTime ν Trise x0 need) = need) ∧
    ((3 / 50 : ℝ) * (2 * (1 / 50)) / (17 / 1000 + 3 * ((3 / 50) * (2 * (1 / 50)))) =
        24 / 242 ∧ (24 / 242 : ℝ) < 1 / 10) ∧
    3 / 16 + (3 / 50 - 3 / 16) * Real.exp (-(24 / 125 * (125 / 24 * Real.log (51 / 35)))) =
      (1 / 10 : ℝ) := by
  refine ⟨(sym_launch_characterization hν hM hI hW hH hn hD0 hD1 hdisc hm1 hmM).2,
    fun Trise x0 h0 h1 ↦ referenceActivity_at_passage hν h0 h1, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [show -(24 / 125 * (125 / 24 * Real.log (51 / 35))) = -Real.log (51 / 35) by ring,
    Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-- 10.15 clause 9 (the five-content preparation's numbers); ORDER O28. Held, by its own conditions:
CT1's coholding comparison at activity 1/5, β=9/10, zero drives, constant gain (the held row is
10.16 clause 1), the probe pulse and blank read as declared. Admission-free: reals. Own conditions:
as displayed. Supplied step: none. Conclusion: five coholding contents have limiting link 9/50 and
damping m/5, and the dose mt=5log(9/4) gives 1/10; the probe's initial mean 1/125 has target
4/37−1/10=3/370>1/125; the mean quadratic (N=5, w=1/10, ℋ=17/1000) is negative at 1/125 and at 1/50,
so the start lies above the separating root and the upper root exceeds 1/50; and a singleton
coholding at a_s has self-relation limit βa_s/(β+(1−β)a_s). -/
@[clause "10.15" 9]
theorem result_10_15_clause_9 :
    ((1 / 5 : ℝ) * ((9 / 10 * (1 / 5)) / ((1 - 9 / 10) * (5 * (1 / 5) ^ 2) + 9 / 10 * (1 / 5))) =
        9 / 50 ∧
      (1 - 9 / 10 : ℝ) * (5 * (1 / 5) ^ 2) + 9 / 10 * (1 / 5) = 1 / 5 ∧
      9 / 50 * (1 - Real.exp (-(1 / 5 * (5 * Real.log (9 / 4))))) = (1 / 10 : ℝ)) ∧
    (2 * (1 / 50 : ℝ)) / 5 = 1 / 125 ∧
    max ((1 / 10 : ℝ) * (2 * (1 / 50)) / (17 / 1000 + 5 * ((1 / 10) * (2 * (1 / 50)))) - 1 / 10) 0 =
      3 / 370 ∧ (1 / 125 : ℝ) < 3 / 370 ∧
    ((5 : ℝ) ^ 2 * (1 / 10) * (1 / 125) ^ 2 + symD1 5 0 (1 / 10) (17 / 1000) (1 / 10) * (1 / 125) +
        symD0 5 0 (17 / 1000) (1 / 10) < 0 ∧
      (5 : ℝ) ^ 2 * (1 / 10) * (1 / 50) ^ 2 + symD1 5 0 (1 / 10) (17 / 1000) (1 / 10) * (1 / 50) +
        symD0 5 0 (17 / 1000) (1 / 10) < 0) ∧
    (∀ β as : ℝ, 0 < β → 0 < as → as * ((β * as) / ((1 - β) * as ^ 2 + β * as)) =
      β * as / (β + (1 - β) * as)) := by
  refine ⟨⟨by norm_num, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num,
    ⟨by simp only [symD0, symD1]; norm_num, by simp only [symD0, symD1]; norm_num⟩,
    fun β as hβ has ↦ ?_⟩
  · rw [show -(1 / 5 * (5 * Real.log (9 / 4))) = -Real.log (9 / 4) by ring, Real.exp_neg,
      Real.exp_log (by norm_num)]
    norm_num
  · have h1 : (1 - β) * as ^ 2 + β * as = as * (β + (1 - β) * as) := by ring
    have h2 : 0 < β + (1 - β) * as ∨ β + (1 - β) * as < 0 ∨ β + (1 - β) * as = 0 := by
      rcases lt_trichotomy (β + (1 - β) * as) 0 with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    rw [h1]
    rcases h2 with h | h | h
    · field_simp
    · have : β + (1 - β) * as ≠ 0 := h.ne
      field_simp
    · rw [h]; simp

/-- 10.15 clause 11 (full learning and noise); ORDER O28. Every part moving: the references are the
full deterministic continuations with II–III, all features and D4 moving. Admission-and-adapter: a
learning application on the mind's own noise, the truncation containing the corridor and the input
known within its bound. Own conditions: a whole i, an awareness level α and a membership confidence
ϱ with ε_H ≤ 1−ϱ. Supplied step: none. Conclusion: if every draw's reference hits above α+𝓔_H in
[0,H] the actual arrival chance is at least 1−ε_H ≥ ϱ (accept); if every draw's reference stays
below α−𝓔_H throughout [0,H] the arrival chance is at most ε_H ≤ 1−ϱ (a certified reject); a
retained read needs the same shifted bar on the infimum (10.10 clause 9). These prove the actual
inequalities of (CC6.2) on the probe. -/
@[clause "10.15" 11]
theorem result_10_15_clause_11 (S : StateLearning Ω N n T Λ J) (hC : S.Contained)
    (hεu : S.control.εu = 0) (i : Fin N) (α ϱ : ℝ) (hϱ : S.run.control.failure ≤ 1 - ϱ) :
    ((∀ z ∈ S.run.good, ∃ t ∈ Icc 0 (S.horizon : ℝ),
        α + S.run.control.error < S.run.refCoordinate z (.inr (.inl i)) t) →
      ϱ ≤ S.run.data.μ.real {z | ∃ t ∈ Icc 0 (S.horizon : ℝ),
        α < S.run.coordinate z (.inr (.inl i)) t}) ∧
    ((∀ z ∈ S.run.good, ∀ t ∈ Icc 0 (S.horizon : ℝ),
        S.run.refCoordinate z (.inr (.inl i)) t < α - S.run.control.error) →
      S.run.data.μ.real {z | ∃ t ∈ Icc 0 (S.horizon : ℝ),
        α ≤ S.run.coordinate z (.inr (.inl i)) t} ≤ 1 - ϱ) := by
  have : IsProbabilityMeasure S.run.data.μ := S.experiment.ground.probability
  obtain ⟨hm, hp, -, htube⟩ := S.own_tube hC hεu
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine le_trans (by linarith) (le_trans hp (measureReal_mono fun z hz ↦ ?_))
    obtain ⟨t, ht, hr⟩ := h z hz
    have := abs_le.mp ((htube z hz t ht).2 (.inr (.inl i)))
    exact ⟨t, ht, by linarith⟩
  · have hsub : {z | ∃ t ∈ Icc 0 (S.horizon : ℝ), α ≤ S.run.coordinate z (.inr (.inl i)) t} ⊆
        S.run.goodᶜ := by
      intro z ⟨t, ht, hx⟩ hz
      have := abs_le.mp ((htube z hz t ht).2 (.inr (.inl i)))
      linarith [h z hz t ht]
    calc _ ≤ S.run.data.μ.real S.run.goodᶜ := measureReal_mono hsub
      _ = 1 - S.run.data.μ.real S.run.good := probReal_compl_eq_one_sub hm
      _ ≤ 1 - ϱ := by linarith

/-! ### 10.16 -/

/-- 10.16 clause 1 ((C1) and its Derivation's two links); ORDER O28. Every part held, each a named
hypothesis: gain held (`gain_held`: the write gain M is the constant m), value and attention held
(`drive_held`: on the comparison the receiver's drive D(u_i,q_i,v_i) is the fixed U, no primary
delivery and no qualifying focus during formation), acts held (the input u is the declared
presentation, fixed). Admission: an admitted instance I (0<β<1, positive gain). Own conditions: a
receiver i, a coholding vector a with ‖a‖²>0 and a_i ≥ 0, and a noise-free comparison path s(t)
whose activities and presences both equal a (`held_coholding`) and whose row i follows II's complete
drift (`hrow`, both writers). Supplied step: none; a noise-free comparison, not the actual run.
Conclusion, with ζ=1−β, d_i=ζ‖a‖²+βa_i and k_i=(ζU+βa_i)/d_i: the row is exactly
w_i(t)=e^{−mβa_it}Q_aw_i(0)+e^{−md_it}P_aw_i(0)+(1−e^{−md_it})k_ia (`coholdRow`; P_a the projection
on a, Q_a=I−P_a), the only solution from w_i(0); from a zero row W_ij(t)=a_jk_i(1−e^{−md_it}); and
an unfed receiver (U=0) with a_i>0 has k_i=βa_i/(ζ‖a‖²+βa_i)>0, so from a zero row its link from
every co-active member (a_j>0) is positive at every t>0, the prediction writer's price ζ‖a‖² in the
denominator of its limit a_jk_i. -/
theorem result_10_16_clause_1 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : ℝ → MindState (Fin N) n T Λ) (i : Fin N) {m U : ℝ} (a : Fin N → ℝ)
    (hA : 0 < ∑ l, a l ^ 2) (hai : 0 ≤ a i) (gain_held : ∀ z, I.gain z = m)
    (drive_held : ∀ t, I.drive (u i) (q i) (mindValue (s t) i) = U)
    (held_coholding : ∀ t j, mindActivity (s t) j = a j ∧
      I.presence (mindTrace (s t) j) = a j)
    (hrow : ∀ t, HasDerivAt (fun t ↦ mindRelation (s t) i)
      (fun j ↦ assembledDrift I.drift u q (s t) (.inl (i, j))) t) :
    let d := (1 - I.β) * ∑ l, a l ^ 2 + I.β * a i
    let k := ((1 - I.β) * U + I.β * a i) / d
    (∀ t, mindRelation (s t) i = coholdRow m I.β U (a i) a (mindRelation (s 0) i) t) ∧
    (mindRelation (s 0) i = 0 → ∀ t j,
      mindRelation (s t) i j = a j * k * (1 - Real.exp (-(m * d * t)))) ∧
    (U = 0 → 0 < a i → mindRelation (s 0) i = 0 → 0 < k ∧
      ∀ t j, 0 < t → 0 < a j → 0 < mindRelation (s t) i j) := by
  intro d k
  have hd : 0 < d := by
    have := A.binding_lt_one; have := A.binding_positive
    have : 0 ≤ I.β * a i := mul_nonneg A.binding_positive.le hai
    simp only [d]; nlinarith
  have hm : 0 < m := by rw [← gain_held 0]; exact A.gain_positive 0 le_rfl
  have hsol : (fun t ↦ mindRelation (s t) i) = coholdRow m I.β U (a i) a (mindRelation (s 0) i) :=
    coholdRow_unique m I.β U (a i) a (mindRelation (s 0) i) hA hd.ne' _ (fun t ↦ by
      have h := hrow t
      rwa [relationDrift_held I.drift u q (s t) i a (by simp only [currentGain]; exact gain_held _)
        (drive_held t) (fun j ↦ (held_coholding t j).1) (fun j ↦ (held_coholding t j).2)] at h) rfl
  have hall : ∀ t, mindRelation (s t) i = coholdRow m I.β U (a i) a (mindRelation (s 0) i) t :=
    fun t ↦ congrFun hsol t
  have hzero : mindRelation (s 0) i = 0 → ∀ t j,
      mindRelation (s t) i j = a j * k * (1 - Real.exp (-(m * d * t))) := by
    intro h0 t j
    rw [hall t, h0]
    simp only [coholdRow, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_div, zero_mul,
      sub_zero, add_zero, zero_add]
    simp only [d, k]
    ring
  refine ⟨hall, hzero, fun hU hai' h0 ↦ ⟨?_, fun t j ht haj ↦ ?_⟩⟩
  · simp only [k, hU, mul_zero, zero_add]
    exact div_pos (mul_pos A.binding_positive hai') hd
  · rw [hzero h0 t j]
    have hk : 0 < k := by
      simp only [k, hU, mul_zero, zero_add]
      exact div_pos (mul_pos A.binding_positive hai') hd
    have he : Real.exp (-(m * d * t)) < 1 := Real.exp_lt_one_iff.mpr (by
      have := mul_pos (mul_pos hm hd) ht; linarith)
    exact mul_pos (mul_pos haj hk) (by linarith)

/-- 10.16 clause 2 ((C2)); ORDER O28. Every part held, by the comparison's own conditions (10.16
clause 1's: constant gain, the receiver's drive fixed, activity and presence a, the presentation
fixed). Admission-free: reals, from clause 1's zero-start row W_ij(t)=W^∞_ij(1−e^{−md_it}). Own
conditions: m, d_i, ℓ>0, a required level with an entry allowance 0 ≤ l_ij+ε_W<W^∞_ij. Supplied
step: none. Conclusion: n consecutive presentations of length ℓ reach l_ij+ε_W on the edge exactly
from ⌈log(W^∞/(W^∞−l−ε_W))/(md_iℓ)⌉ (the full row equation solved, not a binding-only
approximation), so the maximum over the required edges is a sufficient count; and with K_∞ ≥
max|W^∞_ij| and every nonzero row's d_i ≥ d_min>0, n ≥ ⌈log₊(K_∞/δ)/(md_minℓ)⌉ puts every entry
within δ of W^∞. -/
theorem result_10_16_clause_2 {m d ℓ Winf L : ℝ} (hm : 0 < m) (hd : 0 < d) (hℓ : 0 < ℓ)
    (hL0 : 0 ≤ L) (hL : L < Winf) :
    (∀ k : ℕ, L ≤ Winf * (1 - Real.exp (-(m * d * ℓ * k))) ↔
      ⌈Real.log (Winf / (Winf - L)) / (m * d * ℓ)⌉₊ ≤ k) ∧
    (∀ {ι : Type} (W : ι → ℝ) (dd : ι → ℝ) {K δ dmin : ℝ}, 0 < δ → 0 < dmin →
      (∀ e, |W e| ≤ K) → (∀ e, dmin ≤ dd e) → ∀ k : ℕ,
      ⌈max 0 (Real.log (K / δ)) / (m * dmin * ℓ)⌉₊ ≤ k →
      ∀ e, |W e * (1 - Real.exp (-(m * dd e * ℓ * k))) - W e| ≤ δ) := by
  refine ⟨fun k ↦ link_level_count (mul_pos (mul_pos hm hd) hℓ) hL0 hL k,
    fun W dd K δ dmin hδ hdmin hW hdd k hk e ↦ ?_⟩
  have hK : 0 ≤ K := (abs_nonneg _).trans (hW e)
  have hc := certified_count hK hδ (mul_pos (mul_pos hm hdmin) hℓ) k hk
  rw [show W e * (1 - Real.exp (-(m * dd e * ℓ * k))) - W e =
    -(W e * Real.exp (-(m * dd e * ℓ * k))) by ring, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-(m * dd e * ℓ * k)) ≤ Real.exp (-(m * dmin * ℓ * k)) := by
    apply Real.exp_le_exp.2
    have : m * dmin * ℓ * k ≤ m * dd e * ℓ * k := by
      have := hdd e
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left this hm.le) hℓ.le) hk0
      linarith
    linarith
  calc |W e| * Real.exp (-(m * dd e * ℓ * k)) ≤ K * Real.exp (-(m * dmin * ℓ * k)) :=
        mul_le_mul (hW e) hexp (Real.exp_pos _).le hK
    _ ≤ δ := by
        rw [show m * dmin * ℓ * k = m * dmin * ℓ * (k : ℝ) from rfl] at hc
        exact hc

/-- 10.16 clause 8 (repetition is insufficient); ORDER O30. The blank's drifts are identities at
every state of every admitted instance (no hold used). Admission: an admitted instance I. Own
conditions: an unfed blank h (zero activity, traces, incoming row and outgoing column, zero input
and focus, u_h=q_h=0); for the comparison, a noise-free path of I–III and D4's complete drift on
[0,T] (the zero-innovation comparison) under nonnegative inputs bounded by U, binary modes,
nonnegative traces, presentations that never feed or focus h (member-only presentations) and a
basal residue with ψ(𝓡(0)) ≤ gσ; for the candidates, a recruitment read on a probability space and,
for every pair of the M+1 unused candidates, a measure-preserving relabelling of the sample space
carrying the recruited set to its image under the pair's swap (permutation invariance). Supplied
step: none. Conclusion: at the blank every II drift of h's row and of h's column vanishes (both
forcing terms of the row, the sender presence of the column), its D4 trace drift and every III value
drift vanish, its transformed input is ψ(𝓡(0)) and its activity drift is ν[ψ(𝓡(0))/𝒫−g]₊, zero when
ψ(𝓡(0)) ≤ g𝒫; along the comparison path starting at the blank, h's activity, traces, row and column
stay zero at every time of [0,T], whatever the member-only presentations (the blank coordinates
solve an equation, Lipschitz on the bounded physical states the path visits, of which zero is the
solution from zero); and permutation invariance makes the events "a is the unique recruited
candidate" pairwise disjoint and equiprobable, each of chance at most 1/(M+1). -/
theorem result_10_16_clause_8 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (h : Fin N) (hx : mindActivity s h = 0)
    (hr : ∀ l, mindTrace s h l = 0) (hrow : ∀ j, mindRelation s h j = 0)
    (hcol : ∀ j, mindRelation s j h = 0) (hu : u h = 0) (hq : q h = 0) :
    (∀ j, assembledDrift I.drift u q s (.inl (h, j)) = 0) ∧
    (∀ j, assembledDrift I.drift u q s (.inl (j, h)) = 0) ∧
    (∀ l, assembledDrift I.drift u q s (.inr (.inr (.inr (h, l)))) = 0) ∧
    (∀ b a, assembledDrift I.drift u q s (.inr (.inr (.inl (h, b, a)))) = 0) ∧
    assembledInputs I.drift u q s h = I.transform.ψ (I.residue (fun _ ↦ 0)) ∧
    assembledDrift I.drift u q s (.inr (.inl h)) = I.activity.ν *
      max (I.transform.ψ (I.residue (fun _ ↦ 0)) /
        pool I.activity.σ (assembledInputs I.drift u q s) - I.activity.g) 0 ∧
    (I.transform.ψ (I.residue (fun _ ↦ 0)) ≤
        I.activity.g * pool I.activity.σ (assembledInputs I.drift u q s) →
      assembledDrift I.drift u q s (.inr (.inl h)) = 0) ∧
    (∀ (sp : ℝ → MindState (Fin N) n T Λ) (up qp : ℝ → Fin N → ℝ) (Tm U : ℝ),
      (∀ t ∈ Icc 0 Tm, HasDerivAt sp (assembledDrift I.drift (up t) (qp t) (sp t)) t) →
      (∀ t ∈ Icc 0 Tm, 0 ≤ up t ∧ ‖up t‖ ≤ U ∧ ∀ i, qp t i ∈ ({0, 1} : Set ℝ)) →
      (∀ t ∈ Icc 0 Tm, ∀ i l, 0 ≤ mindTrace (sp t) i l) →
      (∀ t ∈ Icc 0 Tm, up t h = 0 ∧ qp t h = 0) →
      I.transform.ψ (I.residue (fun _ ↦ 0)) ≤ I.activity.g * I.activity.σ →
      (mindActivity (sp 0) h = 0 ∧ (∀ l, mindTrace (sp 0) h l = 0) ∧
        (∀ j, mindRelation (sp 0) h j = 0) ∧ ∀ j, mindRelation (sp 0) j h = 0) →
      ∀ t ∈ Icc 0 Tm, mindActivity (sp t) h = 0 ∧ (∀ l, mindTrace (sp t) h l = 0) ∧
        (∀ j, mindRelation (sp t) h j = 0) ∧ ∀ j, mindRelation (sp t) j h = 0) ∧
    (∀ {Ω' : Type} [MeasurableSpace Ω'] (μ : Measure Ω') [IsProbabilityMeasure μ] {M : ℕ}
      (Rec : Ω' → Set (Fin (M + 1))) (π : Fin (M + 1) → Fin (M + 1) → Ω' → Ω'),
      (∀ a b, MeasurePreserving (π a b) μ μ) →
      (∀ a b ω, Rec (π a b ω) = Equiv.swap a b '' Rec ω) →
      (∀ a, MeasurableSet {ω | Rec ω = {a}}) →
      Pairwise (fun a b ↦ Disjoint {ω | Rec ω = {a}} {ω | Rec ω = {b}}) ∧
      (∀ a b, μ.real {ω | Rec ω = {a}} = μ.real {ω | Rec ω = {b}}) ∧
      ∀ a, μ.real {ω | Rec ω = {a}} ≤ 1 / (M + 1)) := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := blank_drifts A u q s h hx hr hrow hcol hu hq
  exact ⟨d1, d2, d3, d4, d5, d6, d7,
    fun sp up qp Tm U hs hin htr hmem hbasal h0 ↦
      blank_preserved A h sp up qp hs hin htr hmem hbasal h0,
    fun μ _ M Rec π hπ hRec hm ↦ exchangeable_recruitment μ Rec π hπ hRec hm⟩

/-! ### 10.17 -/

omit [Fintype T] [Fintype J] in
/-- 10.17 clause 1 ((CC9.1)); ORDER O28. Every part moving: an identity of the complete target at
any state of any instance, value-dependent drive and every rival in the pool. Admission-free: any
instance I. Own conditions: an input, mode, state, content i, awareness α and clearance Δ with
α+Δ>0. Supplied step: none. Conclusion: with ϑ=g+α+Δ, the acquired-support margin 𝒬=𝒥_i−ϑ(σ+Σ_d𝒥_d)
is positive exactly when 𝒯_i>α+Δ, exactly when (1−ϑ)𝒥_i>ϑ(σ+Σ_{d≠i}𝒥_d); and α ≥ 1−g makes a
positive target clearance impossible (every target is below 1−g). -/
@[clause "10.17" 1]
theorem result_10_17_clause_1 (I : EquationInstance N n T Λ J) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) {α Δ : ℝ} (hαΔ : 0 < α + Δ) :
    let σ := I.activity.σ
    let g := I.activity.g
    let Jv := assembledInputs I.drift u q s
    let ϑ := g + α + Δ
    (α + Δ < normalizedTarget σ g Jv i ↔ 0 < Jv i - ϑ * pool σ Jv) ∧
    (0 < Jv i - ϑ * pool σ Jv ↔ ϑ * restLoad σ Jv i < (1 - ϑ) * Jv i) ∧
    (1 - g ≤ α → 0 ≤ Δ → ¬ α + Δ < normalizedTarget σ g Jv i) := by
  intro σ g Jv ϑ
  have hJ : ∀ j, 0 ≤ Jv j := fun j ↦ I.transform.nonneg _
  have hP : 0 < pool σ Jv := pool_pos σ Jv I.activity.σ_pos hJ
  refine ⟨?_, ?_, fun h1 h2 h3 ↦ ?_⟩
  · rw [(target_margin_iff (g := g) Jv i hP hαΔ).1, show g + (α + Δ) = ϑ by simp only [ϑ]; ring]
  · rw [pool_eq_self_add_rest]
    constructor <;> intro h <;> linarith
  · have hb := (normalizedTarget_bounds σ g Jv i I.activity.σ_pos I.activity.g_pos
      I.activity.g_lt_one hJ).2
    linarith

omit [Fintype T] [Fintype J] in
/-- 10.17 clause 2 ((CC9.2)); ORDER O28. Every part moving: identities of the complete drift at
every state of every instance, the actual gain M(|δ|) unreplaced. Admission-free: any instance I.
Own conditions: an input, mode, state, contents, element and horizon. Supplied step: none.
Conclusion: the presence rate is the chain rule Ċ_j=Σ_λ∂_λc(r_j)λ(x_j−r_j(λ)) along D4; the complete
surprise is δ_ℓ(τ)=κ_ℓ(u_B)+Σ_j(Ċ_j−𝒞_j/τ)v_jℓ(τ); each value element writes 𝒞_iη_ℓk_ℓ(δ(τ)) at its
own rate; and at a fixed complete state, changing the rate η_ℓ changes the systematic write by
𝒞_ik_ℓ(δ(τ))Δη_ℓ, of the sign of that element of the response whatever its name. -/
@[clause "10.17" 2]
theorem result_10_17_clause_2 (I : EquationInstance N n T Λ J) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N) (b : Fin n) (a : T) :
    assembledPresenceRate I.drift s j = ∑ l, I.drift.presenceDerivative (mindTrace s j) l *
      I.drift.rate l * (mindActivity s j - mindTrace s j l) ∧
    assembledResidual I.drift u s a b = I.drift.reward u b +
      ∑ k, (assembledPresenceRate I.drift s k - I.presence (mindTrace s k) / I.τ a) *
        mindValue s k b a ∧
    assembledDrift I.drift u q s (.inr (.inr (.inl (i, b, a)))) =
      I.presence (mindTrace s i) * I.η b * I.response (assembledResidual I.drift u s a) b ∧
    (∀ η' : ℝ, I.presence (mindTrace s i) * η' * I.response (assembledResidual I.drift u s a) b -
        assembledDrift I.drift u q s (.inr (.inr (.inl (i, b, a)))) =
      I.presence (mindTrace s i) * I.response (assembledResidual I.drift u s a) b * (η' - I.η b)) :=
  ⟨rfl, rfl, valueDrift_eq I.drift u q s i b a, fun η' ↦ by
    rw [valueDrift_eq]
    change I.presence (mindTrace s i) * η' * I.response (assembledResidual I.drift u s a) b -
      I.presence (mindTrace s i) * I.η b * I.response (assembledResidual I.drift u s a) b = _
    ring⟩

/-- 10.17 clause 4 (the open passing set and the average-writer reversal); ORDER O28. Every part
moving in the instance the numbers read; the read's small extra charges at their zero limit, as the
proof specifies the open set. Admission-free: reals. Own conditions: as displayed (g=1/100, α=9/100,
Δ=1/100, σ=1). Supplied step: none. Conclusion: the joint-feature read has 𝒥_h=1/5 and pool 7/5,
margin 23/500; the singleton read 𝒥_h=1/10, pool 6/5, margin −4/125; the return read the feature's
charge 1/5, pool 7/5, margin 23/500; and at 𝒞_j=1/5, x_i=x_j=1/10, e_i=0, β=1/2 the II bracket is
1/100−(3/50)W_ij, ±1/100 at W_ij=0 and 1/3, so pairing gain 2 with the positive bracket and 1 with
the negative (each with chance 1/2) gives mean drift 1/200, the reverse pairing −1/200, with
identical separate marginals of gain and link. -/
@[clause "10.17" 4]
theorem result_10_17_clause_4 :
    (let ϑ : ℝ := 1 / 100 + 9 / 100 + 1 / 100
    (1 : ℝ) * (1 / 10) + 1 * (1 / 10) = 1 / 5 ∧ (1 : ℝ) + 1 / 10 + 1 / 10 + 1 / 5 = 7 / 5 ∧
      1 / 5 - ϑ * (7 / 5) = 23 / 500 ∧ (1 : ℝ) + 1 / 10 + 1 / 10 = 6 / 5 ∧
      1 / 10 - ϑ * (6 / 5) = -4 / 125 ∧ (2 : ℝ) * (1 / 10) = 1 / 5) ∧
    (∀ W : ℝ, (1 - 1 / 2) * (1 / 5) * (0 - W * (1 / 10)) + 1 / 2 * (1 / 10) * (1 / 5 - W) =
      1 / 100 - 3 / 50 * W) ∧
    ((1 : ℝ) / 100 - 3 / 50 * 0 = 1 / 100 ∧ (1 : ℝ) / 100 - 3 / 50 * (1 / 3) = -1 / 100) ∧
    ((2 * (1 / 100) + 1 * (-1 / 100)) / 2 = (1 / 200 : ℝ) ∧
      (1 * (1 / 100) + 2 * (-1 / 100)) / 2 = (-1 / 200 : ℝ)) := by
  refine ⟨by norm_num, fun W ↦ by ring, by norm_num, by norm_num⟩

/-- 10.17 clause 5 ((CC9.3)–(CC9.4)); ORDER O28. Every part moving: partial effects at a fixed
complete state, every other argument held for the comparison only. Admission: an admitted instance
I. Own conditions: an input, mode, state, receiver i, sender j. Supplied step: none. Conclusion:
every II drift is the current gain times its complete bracket, so a gain change ΔM at fixed bracket
changes it by ΔM·𝓕_ij (strengthening a positive bracket, deepening a negative one), and its
derivative in the receiver's drive is M(1−β)𝒞_j ≥ 0; before clipping a share change has the sign of
𝒫⁰Δ𝒥−𝒥⁰Δ𝒫; raising only the receiver's own transformed input helps it (ℋΔ𝒥/(𝒫(𝒫+Δ𝒥)) ≥ 0) and
raising only rival input hurts it (𝒥Δℋ/(𝒫(𝒫+Δℋ)) ≥ 0 lost). -/
@[clause "10.17" 5]
theorem result_10_17_clause_5 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i j : Fin N) :
    assembledDrift I.drift u q s (.inl (i, j)) =
      currentGain I.drift u s * structuralBracket I.drift u q s i j ∧
    (∀ M1 : ℝ, M1 * structuralBracket I.drift u q s i j -
      assembledDrift I.drift u q s (.inl (i, j)) =
        (M1 - currentGain I.drift u s) * structuralBracket I.drift u q s i j) ∧
    HasDerivAt (fun e ↦ currentGain I.drift u s * ((1 - I.β) * I.presence (mindTrace s j) *
        (e - ∑ l, mindRelation s i l * mindActivity s l) +
        I.β * mindActivity s i * (I.presence (mindTrace s j) - mindRelation s i j)))
      (currentGain I.drift u s * (1 - I.β) * I.presence (mindTrace s j))
      (I.drive (u i) (q i) (mindValue s i)) ∧
    (0 ≤ mindTrace s j → 0 ≤ currentGain I.drift u s * (1 - I.β) * I.presence (mindTrace s j)) ∧
    (∀ J0 J1 P0 P1 : ℝ, 0 < P0 → 0 < P1 →
      (0 < J1 / P1 - J0 / P0 ↔ 0 < P0 * (J1 - J0) - J0 * (P1 - P0)) ∧
      (J1 / P1 - J0 / P0 < 0 ↔ P0 * (J1 - J0) - J0 * (P1 - P0) < 0)) ∧
    (∀ Jv Hv ΔJ : ℝ, 0 ≤ Jv → 0 < Hv → 0 ≤ ΔJ →
      0 ≤ (Jv + ΔJ) / (Jv + Hv + ΔJ) - Jv / (Jv + Hv)) ∧
    (∀ Jv P ΔH : ℝ, 0 ≤ Jv → 0 < P → 0 ≤ ΔH → Jv / (P + ΔH) ≤ Jv / P) := by
  refine ⟨relation_drift_eq _ _ _ _ _ _, fun M1 ↦ by rw [relation_drift_eq]; ring, ?_,
    fun hr ↦ ?_,
    fun J0 J1 P0 P1 h0 h1 ↦ ⟨(share_change_sign h0 h1).1, (share_change_sign h0 h1).2.1⟩,
    fun Jv Hv ΔJ hJ hH hΔ ↦ ?_, fun Jv P ΔH hJ hP hΔ ↦ ?_⟩
  · have h := ((((hasDerivAt_id (I.drive (u i) (q i) (mindValue s i))).sub_const
      (∑ l, mindRelation s i l * mindActivity s l)).const_mul
      ((1 - I.β) * I.presence (mindTrace s j))).add_const
      (I.β * mindActivity s i * (I.presence (mindTrace s j) - mindRelation s i j))).const_mul
      (currentGain I.drift u s)
    refine h.congr_deriv ?_
    ring
  · have hM := currentGain_pos A u s
    have hβ := A.binding_lt_one
    have hc := A.presence_nonnegative _ hr
    have : 0 ≤ 1 - I.β := by linarith
    positivity
  · rw [own_gain Jv Hv ΔJ (by linarith) (by linarith)]
    positivity
  · exact div_le_div_of_nonneg_left hJ hP (by linarith)

/-- 10.17 clause 6 ((CC9.5) and its reverse); ORDER O28. Every part moving: two complete runs, their
gains, values, focus writes and actions continuing; one relation coordinate isolated. Supplied step:
`damping_integrable`, the first run's damping M¹𝓛¹ integrable on [0,H] (it is bounded; its
measurability along the run is not derived here). Own conditions: two global runs of one drift (same
β), a relation (i,j), a horizon H ≥ 0, and on [0,H]: the entering difference Z(0) ≥ 0, the gain gap
M¹−M⁰ ≥ γ, F⁰=𝓕^{src,0}−𝓛⁰W⁰ ≥ d₀, 𝒰 ≥ −ζ₀, 0 ≤ M¹ ≤ M₊, 0 ≤ M¹𝓛¹ ≤ L₊ (L₊>0), the difference of the
two runs' relation innovations within χ, and γ,d₀ ≥ 0 with c=γd₀−M₊[ζ₀]₊ ≥ 0. Conclusion:
subtracting the two II equations gives Z(t)=Z(0)+∫_0^t(b−M¹𝓛¹Z)+𝒩(t) with forcing b=(M¹−M⁰)F⁰+M¹𝒰 ≥
c, and Z(H) ≥ e^{−L₊H}Z(0)+c(1−e^{−L₊H})/L₊−2χ; a direction certificate, not a formation count. -/
@[clause "10.17" 6 if damping_integrable]
theorem result_10_17_clause_6 (G1 G0 : PhysicalGlobalData N n T Λ) (hβ : G0.data.β = G1.data.β)
    (i j : Fin N) {H γ d0 ζ0 Mp Lp χ : ℝ} (hH : 0 ≤ H) (hLp : 0 < Lp)
    (damping_integrable : IntervalIntegrable (fun t ↦ actualGain G1 t *
      ((1 - G1.data.β) * actualPresence G1 j t * mindActivity (G1.state t) j +
        G1.data.β * mindActivity (G1.state t) i)) volume 0 H) :
    let β := G1.data.β
    let W := fun (G : PhysicalGlobalData N n T Λ) (t : ℝ) ↦ mindRelation (G.state t) i j
    let Lk := fun (G : PhysicalGlobalData N n T Λ) (t : ℝ) ↦
      (1 - β) * actualPresence G j t * mindActivity (G.state t) j + β * mindActivity (G.state t) i
    let Fs := fun (G : PhysicalGlobalData N n T Λ) (t : ℝ) ↦ actualPresence G j t *
      ((1 - β) * (G.data.drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i) -
        ∑ d ∈ Finset.univ.erase j, mindRelation (G.state t) i d * mindActivity (G.state t) d) +
        β * mindActivity (G.state t) i)
    let F0 := fun t ↦ Fs G0 t - Lk G0 t * W G0 t
    let U := fun t ↦ Fs G1 t - Fs G0 t - (Lk G1 t - Lk G0 t) * W G0 t
    let Z := fun t ↦ W G1 t - W G0 t
    let Nz := fun t ↦ G1.driver t.toNNReal (.inl (i, j)) - G0.driver t.toNNReal (.inl (i, j))
    0 ≤ Z 0 → (∀ t ∈ Icc 0 H, γ ≤ actualGain G1 t - actualGain G0 t) →
    (∀ t ∈ Icc 0 H, d0 ≤ F0 t) → (∀ t ∈ Icc 0 H, -ζ0 ≤ U t) →
    (∀ t ∈ Icc 0 H, 0 ≤ actualGain G1 t ∧ actualGain G1 t ≤ Mp) →
    (∀ t ∈ Icc 0 H, 0 ≤ actualGain G1 t * Lk G1 t ∧ actualGain G1 t * Lk G1 t ≤ Lp) →
    (∀ t ∈ Icc 0 H, |Nz t| ≤ χ) → 0 ≤ γ → 0 ≤ d0 → 0 ≤ γ * d0 - Mp * max ζ0 0 →
    (∀ t ∈ Icc 0 H, Z t = Z 0 + (∫ w in (0:ℝ)..t,
      ((actualGain G1 w - actualGain G0 w) * F0 w + actualGain G1 w * U w -
        actualGain G1 w * Lk G1 w * Z w)) + Nz t) ∧
    Real.exp (-(Lp * H)) * Z 0 + (γ * d0 - Mp * max ζ0 0) * ((1 - Real.exp (-(Lp * H))) / Lp) -
      2 * χ ≤ Z H := by
  intro β W Lk Fs F0 U Z Nz hZ0 hgap hF0 hU hM1 hML hχ hγ hd0 hc
  -- each run's II drift is its gain times forcing less loss times the link
  have hdrift : ∀ (G : PhysicalGlobalData N n T Λ), G.data.β = β → ∀ t,
      assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i, j)) =
        actualGain G t * (Fs G t - Lk G t * W G t) := by
    intro G hGβ t
    rw [actual_writer_drift]
    simp only [writerFactor, actualError, Fs, Lk, W, hGβ]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    ring
  have hinc : ∀ (G : PhysicalGlobalData N n T Λ), ∀ t ∈ Icc 0 H, W G t = W G 0 +
      (∫ w in (0:ℝ)..t, assembledDrift G.data (G.input w) (G.pulse w) (G.state w) (.inl (i, j))) +
      G.driver t.toNNReal (.inl (i, j)) := by
    intro G t ht
    have e := physicalGlobal_coordinate_equation G t ht.1 (.inl (i, j))
    simp only [add_zero] at e
    exact e
  have hD0 : ∀ G : PhysicalGlobalData N n T Λ, G.driver (0 : ℝ).toNNReal (.inl (i, j)) = 0 := by
    intro G
    have e := physicalGlobal_coordinate_equation G 0 le_rfl (.inl (i, j))
    simp only [intervalIntegral.integral_same, add_zero] at e
    linarith [show G.state 0 (.inl (i, j)) = G.state 0 (.inl (i, j)) from rfl]
  have hint : ∀ (G : PhysicalGlobalData N n T Λ), IntervalIntegrable
      (fun w ↦ assembledDrift G.data (G.input w) (G.pulse w) (G.state w) (.inl (i, j)))
      volume 0 H := fun G ↦ physicalGlobal_drift_coordinate_integrable G _ le_rfl hH
  have hZeq : ∀ t ∈ Icc 0 H, Z t = Z 0 + (∫ w in (0:ℝ)..t,
      ((actualGain G1 w - actualGain G0 w) * F0 w + actualGain G1 w * U w -
        actualGain G1 w * Lk G1 w * Z w)) + Nz t := by
    intro t ht
    have h1 := hinc G1 t ht
    have h0 := hinc G0 t ht
    have hsub : uIcc 0 t ⊆ uIcc 0 H := by
      rw [uIcc_of_le ht.1, uIcc_of_le hH]; exact Icc_subset_Icc le_rfl ht.2
    have hcong : ∫ w in (0:ℝ)..t, ((actualGain G1 w - actualGain G0 w) * F0 w +
        actualGain G1 w * U w - actualGain G1 w * Lk G1 w * Z w) =
        (∫ w in (0:ℝ)..t, assembledDrift G1.data (G1.input w) (G1.pulse w) (G1.state w)
          (.inl (i, j))) -
        ∫ w in (0:ℝ)..t, assembledDrift G0.data (G0.input w) (G0.pulse w) (G0.state w)
          (.inl (i, j)) := by
      rw [← intervalIntegral.integral_sub ((hint G1).mono_set hsub) ((hint G0).mono_set hsub)]
      refine intervalIntegral.integral_congr fun w _ ↦ ?_
      rw [hdrift G1 rfl, hdrift G0 hβ]
      simp only [F0, U, Z]
      ring
    have hZ0' : Z 0 = W G1 0 - W G0 0 := rfl
    simp only [Z, Nz] at hcong ⊢
    rw [hcong]
    linarith
  refine ⟨hZeq, ?_⟩
  -- the clamped forcing bound and the signed write bound
  set a := fun t ↦ actualGain G1 t * Lk G1 t
  set bf := fun t ↦ (actualGain G1 t - actualGain G0 t) * F0 t + actualGain G1 t * U t
  have hb : IntervalIntegrable bf volume 0 H := by
    have hD : IntervalIntegrable (fun w ↦ bf w - a w * Z w) volume 0 H := by
      have := (hint G1).sub (hint G0)
      refine this.congr ?_
      intro w _
      simp only [bf, a]
      rw [hdrift G1 rfl, hdrift G0 hβ]
      simp only [F0, U, Z]
      ring
    have hZc : ContinuousOn Z (uIcc 0 H) := by
      have h1 : Continuous fun t ↦ W G1 t :=
        (continuous_apply (Sum.inl (i, j))).comp G1.state.continuous
      have h0 : Continuous fun t ↦ W G0 t :=
        (continuous_apply (Sum.inl (i, j))).comp G0.state.continuous
      exact (h1.sub h0).continuousOn
    have haZ : IntervalIntegrable (fun w ↦ a w * Z w) volume 0 H :=
      damping_integrable.mul_continuousOn hZc
    exact (hD.add haZ).congr (fun w _ ↦ by ring)
  have hbound : ∀ t ∈ Icc 0 H, γ * d0 - Mp * max ζ0 0 ≤ bf t := by
    intro t ht
    have h1 : γ * d0 ≤ (actualGain G1 t - actualGain G0 t) * F0 t :=
      mul_le_mul (hgap t ht) (hF0 t ht) hd0 (hγ.trans (hgap t ht))
    have h2 : -(Mp * max ζ0 0) ≤ actualGain G1 t * U t := by
      have hU' : -max ζ0 0 ≤ U t := le_trans (neg_le_neg (le_max_left _ _)) (hU t ht)
      have hm := hM1 t ht
      have : -(actualGain G1 t * max ζ0 0) ≤ actualGain G1 t * U t := by nlinarith
      have : actualGain G1 t * max ζ0 0 ≤ Mp * max ζ0 0 :=
        mul_le_mul_of_nonneg_right hm.2 (le_max_right _ _)
      linarith
    simp only [bf]; linarith
  have hZcont : ContinuousOn Z (Icc 0 H) := by
    have h1 : Continuous fun t ↦ W G1 t :=
      (continuous_apply (Sum.inl (i, j))).comp G1.state.continuous
    have h0 : Continuous fun t ↦ W G0 t :=
      (continuous_apply (Sum.inl (i, j))).comp G0.state.continuous
    exact (h1.sub h0).continuousOn
  have hNcont : ContinuousOn Nz (Icc 0 H) := by
    have hN : ∀ G : PhysicalGlobalData N n T Λ, Continuous fun t : ℝ ↦
        G.driver t.toNNReal (.inl (i, j)) := fun G ↦
      (continuous_apply (Sum.inl (i, j))).comp (G.driver.continuous.comp
        continuous_real_toNNReal)
    exact ((hN G1).sub (hN G0)).continuousOn
  have hN0 : Nz 0 = 0 := by simp only [Nz, hD0, sub_self]
  exact signed_write_bound hH hLp Z Nz a bf hZcont hNcont damping_integrable hb
    (fun t ht ↦ by rw [hZeq t ht]) hN0 (fun t ht ↦ (hML t ht).1) (fun t ht ↦ (hML t ht).2)
    hbound hc hZ0 hχ

/-- 10.17 clause 8 (an unvalued pattern); ORDER O28. Every part moving: an identity at any state of
an admitted instance with no paired delivery required. Admission: an admitted instance I. Own
conditions: a seeded receiver i (x_i>0) with zero incoming row, a present sender j (𝒞_j>0), a
nonnegative input and a binary focus at i. Supplied step: none. Conclusion: the II drift of W_ij is
at least M(|δ|)βx_i𝒞_j>0 even with e_i=0 (the binding route); and a return edge W_ji from a receiver
j whose own row is zero has drift M𝒞_i[(1−β)e_j+βx_j]>0 once i's trace is present and j is active or
driven. Neither sign promises sufficient links or pool clearance. -/
@[clause "10.17" 8]
theorem result_10_17_clause_8 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i j : Fin N) (hu : 0 ≤ u i)
    (hq : q i ∈ ({0, 1} : Set ℝ)) (hrow : ∀ l, mindRelation s i l = 0)
    (hx : 0 < mindActivity s i) (hc : 0 < I.presence (mindTrace s j)) :
    currentGain I.drift u s * I.β * mindActivity s i * I.presence (mindTrace s j) ≤
      assembledDrift I.drift u q s (.inl (i, j)) ∧
    0 < assembledDrift I.drift u q s (.inl (i, j)) ∧
    ((∀ l, mindRelation s j l = 0) → 0 < I.presence (mindTrace s i) →
      assembledDrift I.drift u q s (.inl (j, i)) = currentGain I.drift u s *
        (I.presence (mindTrace s i) * ((1 - I.β) * I.drive (u j) (q j) (mindValue s j) +
          I.β * mindActivity s j)) ∧
      (0 < (1 - I.β) * I.drive (u j) (q j) (mindValue s j) + I.β * mindActivity s j →
        0 < assembledDrift I.drift u q s (.inl (j, i)))) := by
  have hM := currentGain_pos A u s
  have he : 0 ≤ I.drive (u i) (q i) (mindValue s i) := A.drive_nonnegative _ hu _ hq _
  have hβ := A.binding_positive
  have hβ1 := A.binding_lt_one
  have hbr : structuralBracket I.drift u q s i j =
      (1 - I.β) * I.presence (mindTrace s j) * I.drive (u i) (q i) (mindValue s i) +
        I.β * mindActivity s i * I.presence (mindTrace s j) := by
    simp only [structuralBracket, hrow, zero_mul, Finset.sum_const_zero, sub_zero]
    rfl
  have hlow : I.β * mindActivity s i * I.presence (mindTrace s j) ≤
      structuralBracket I.drift u q s i j := by
    rw [hbr]
    have : 0 ≤ (1 - I.β) * I.presence (mindTrace s j) * I.drive (u i) (q i) (mindValue s i) := by
      have : 0 ≤ 1 - I.β := by linarith
      positivity
    linarith
  have hpos : 0 < I.β * mindActivity s i * I.presence (mindTrace s j) := by positivity
  rw [relation_drift_eq]
  refine ⟨by nlinarith, by nlinarith, fun hj hci ↦ ⟨?_, fun h ↦ ?_⟩⟩
  · rw [relation_drift_eq]
    simp only [structuralBracket, hj, zero_mul, Finset.sum_const_zero, sub_zero]
    change _ * ((1 - I.β) * I.presence (mindTrace s i) * I.drive (u j) (q j) (mindValue s j) +
      I.β * mindActivity s j * I.presence (mindTrace s i)) = _
    ring
  · rw [relation_drift_eq]
    simp only [structuralBracket, hj, zero_mul, Finset.sum_const_zero, sub_zero]
    change 0 < _ * ((1 - I.β) * I.presence (mindTrace s i) * I.drive (u j) (q j) (mindValue s j) +
      I.β * mindActivity s j * I.presence (mindTrace s i))
    have : (1 - I.β) * I.presence (mindTrace s i) * I.drive (u j) (q j) (mindValue s j) +
        I.β * mindActivity s j * I.presence (mindTrace s i) = I.presence (mindTrace s i) *
          ((1 - I.β) * I.drive (u j) (q j) (mindValue s j) + I.β * mindActivity s j) := by ring
    rw [this]
    positivity

/-- 10.17 clause 9 ((CC9.6)–(CC9.7)); ORDER O28. Every part moving: the balance is an instantaneous
zero of both writers at a given complete state; the actual gain cancels only because it is positive.
Admission: an admitted instance I (0<β<1). Own conditions: an input, mode, physical state and
receiver i; for the directions, any β, drive, activity, presences and activities with a nonzero
load. Supplied step: none. Conclusion: an active receiver (x_i>0) zeroes every II bracket exactly at
W_ij=𝒞_j[(1−β)e_i+βx_i]/((1−β)Σ_d𝒞_dx_d+βx_i) (the unique balanced row); an inactive one exactly
when every presence is zero or its prediction equals its drive; and the balanced link's partial
directions are (1−β)𝒞_j/𝓛 in the drive, 𝓕[𝓛−(1−β)𝒞_jx_j]/𝓛² in its own sender's presence,
−(1−β)𝒞_j𝓕x_d/𝓛² in another's, and 𝒞_j{β𝓛−𝓕[β+(1−β)𝒞_i]}/𝓛² in the receiver's activity (either
sign); on physical arguments (0 ≤ β ≤ 1, drive, activity, presences and activities nonnegative)
the first is ≥ 0, the second ≥ 0 and the third ≤ 0 (CC9.7's directions). -/
@[clause "10.17" 9]
theorem result_10_17_clause_9 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s) (i : Fin N) :
    (0 < mindActivity s i → ((∀ j, structuralBracket I.drift u q s i j = 0) ↔
      ∀ j, mindRelation s i j = balancedLink I.drift.β (I.drift.drive (u i) (q i) (mindValue s i))
        (mindActivity s i) (fun d ↦ I.drift.presence (mindTrace s d)) (mindActivity s) j)) ∧
    (mindActivity s i = 0 → ((∀ j, structuralBracket I.drift u q s i j = 0) ↔
      (∀ j, I.presence (mindTrace s j) = 0) ∨
        ∑ l, mindRelation s i l * mindActivity s l = I.drive (u i) (q i) (mindValue s i))) ∧
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (β e x : ℝ) (Cv X : ι → ℝ) (j d : ι),
      (1 - β) * ∑ l, Cv l * X l + β * x ≠ 0 →
      HasDerivAt (fun e' ↦ balancedLink β e' x Cv X j)
        ((1 - β) * Cv j / ((1 - β) * ∑ l, Cv l * X l + β * x)) e ∧
      HasDerivAt (fun c ↦ balancedLink β e x (Function.update Cv j c) X j)
        (((1 - β) * e + β * x) * (((1 - β) * ∑ l, Cv l * X l + β * x) - (1 - β) * Cv j * X j) /
          ((1 - β) * ∑ l, Cv l * X l + β * x) ^ 2) (Cv j) ∧
      (d ≠ j → HasDerivAt (fun c ↦ balancedLink β e x (Function.update Cv d c) X j)
        (-((1 - β) * Cv j * ((1 - β) * e + β * x) * X d) /
          ((1 - β) * ∑ l, Cv l * X l + β * x) ^ 2) (Cv d))) ∧
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (β e : ℝ) (Cv X : ι → ℝ) (r j : ι),
      (1 - β) * ∑ l, Cv l * X l + β * X r ≠ 0 →
      HasDerivAt (fun y ↦ balancedLink β e y Cv (Function.update X r y) j)
        (Cv j * (β * ((1 - β) * ∑ l, Cv l * X l + β * X r) -
          ((1 - β) * e + β * X r) * (β + (1 - β) * Cv r)) /
            ((1 - β) * ∑ l, Cv l * X l + β * X r) ^ 2) (X r)) ∧
    (∀ {ι : Type} [Fintype ι] (β e x : ℝ) (Cv X : ι → ℝ) (j d : ι), 0 ≤ β → β ≤ 1 → 0 ≤ e →
      0 ≤ x → (∀ l, 0 ≤ Cv l) → (∀ l, 0 ≤ X l) →
      0 ≤ (1 - β) * Cv j / ((1 - β) * ∑ l, Cv l * X l + β * x) ∧
      0 ≤ ((1 - β) * e + β * x) * (((1 - β) * ∑ l, Cv l * X l + β * x) - (1 - β) * Cv j * X j) /
        ((1 - β) * ∑ l, Cv l * X l + β * x) ^ 2 ∧
      -((1 - β) * Cv j * ((1 - β) * e + β * x) * X d) /
        ((1 - β) * ∑ l, Cv l * X l + β * x) ^ 2 ≤ 0) := by
  have hL : 0 ≤ presenceLoad I.drift s :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (A.presence_nonnegative _ (fun l ↦ hs.2 j l)) (hs.1 j)
  refine ⟨fun hx ↦ ?_, fun hx ↦ inactive_row_balance I.drift u q s i A.binding_lt_one hx,
    fun β e x Cv X j d hLv ↦ ⟨balancedLink_deriv_drive β e x Cv X j,
      balancedLink_deriv_own_presence β e x Cv X j hLv,
      fun hdj ↦ balancedLink_deriv_other_presence β e x Cv X j d hdj hLv⟩,
    fun β e Cv X r j hLv ↦ balancedLink_deriv_activity β e Cv X r j hLv,
    fun β e x Cv X j d hβ0 hβ1 he hx hC hX ↦
      balancedLink_direction_signs β e x Cv X j d hβ0 hβ1 he hx hC hX⟩
  rw [active_row_balance I.drift u q s i A.binding_positive A.binding_lt_one hx hL]
  refine forall_congr' fun j ↦ ?_
  simp only [balancedLink, presenceLoad]
  constructor <;> intro h <;> rw [h] <;> ring

/-- 10.17 clause 10 (whole-mind balance); ORDER O28. Every part moving: necessary-and-sufficient
algebraic conditions for zero drift of I–III and D4 at a state and its current native inputs, not a
time-independent solution. Admission: an admitted instance I. Own conditions: an input, mode and
state; for the value parameterization a content i₀ with positive presence and a horizon τ>0.
Supplied step: none. Conclusion: the complete drift is zero exactly when every activity equals its
target, every trace its activity, every II bracket vanishes (the balanced row of clause 9) and
𝒞_ik(κ−Π(τ)/τ)=0 for every content, element and horizon; and at settled traces the surprise
κ−Σ_j𝒞_jv_j/τ equals a chosen zero δ^bal of k exactly when
v_{i₀}={τ(κ−δ^bal)−Σ_{j≠i₀}𝒞_jv_j}/𝒞_{i₀}: every value balance, and only a value balance. -/
@[clause "10.17" 10]
theorem result_10_17_clause_10 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) :
    (assembledDrift I.drift u q s = 0 ↔
      (∀ i, mindActivity s i = normalizedTarget I.activity.σ I.activity.g
        (assembledInputs I.drift u q s) i) ∧
      (∀ i l, mindTrace s i l = mindActivity s i) ∧
      (∀ i j, structuralBracket I.drift u q s i j = 0) ∧
      (∀ i b a, I.presence (mindTrace s i) * I.response (fun b' ↦ I.drift.reward u b' -
        ∑ j, I.presence (mindTrace s j) / I.τ a * mindValue s j b' a) b = 0)) ∧
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (Cv v : ι → ℝ) (i0 : ι), 0 < Cv i0 →
      ∀ {κ δ τ : ℝ}, 0 < τ → (κ - (∑ j, Cv j * v j) / τ = δ ↔
        v i0 = (τ * (κ - δ) - ∑ j ∈ Finset.univ.erase i0, Cv j * v j) / Cv i0)) :=
  ⟨drift_zero_iff A u q s, fun Cv v i0 hC _ _ _ hτ ↦ value_balance_param Cv v i0 hC hτ⟩

/-- 10.17 clause 15 ((CC9.9), the revealing count); ORDER O28. Every part moving in the mind; the
count is of the received stream's evidence, not the mind's formation count. Admission-free: reals.
Own conditions: the revealing experiment's optimal error after K opportunities, (1−𝔭)^K/2. Supplied
step: none. Conclusion: for 0<𝔭<1 and ε>0 the error is at most ε exactly from ⌈log(2ε)/log(1−𝔭)⌉
opportunities; at 𝔭=0 no finite count reaches ε<1/2; at 𝔭=1 one opportunity suffices. -/
@[clause "10.17" 15]
theorem result_10_17_clause_15 :
    (∀ p ε : ℝ, 0 < p → p < 1 → 0 < ε → ∀ K : ℕ,
      ((1 - p) ^ K / 2 ≤ ε ↔ ⌈Real.log (2 * ε) / Real.log (1 - p)⌉₊ ≤ K)) ∧
    (∀ (ε : ℝ) (K : ℕ), ε < 1 / 2 → ¬ (1 - 0 : ℝ) ^ K / 2 ≤ ε) ∧
    (∀ ε : ℝ, 0 ≤ ε → (1 - 1 : ℝ) ^ 1 / 2 ≤ ε) :=
  ⟨fun p ε h0 h1 hε K ↦ evidence_count h0 h1 hε K, fun ε K h ↦ by simp; linarith,
    fun ε h ↦ by simp; linarith⟩

/-- 10.17 clause 16 ((CC9.10) and its exceptions); ORDER O28. Every part moving: identities of the
complete drift at a blank. Admission: an admitted instance I. Own conditions: a truly blank
nonsensed content h (zero activity, traces, row and column, zero input) with no retained focus
(q_h=0; IV's selection, which needs awareness when α>0, is taken as not having chosen it). Supplied
step: none. Conclusion: whatever its values, e_h=D(0,0,v)=0, 𝒞_h=c(0)=0, every II drift of its row
and column and every III drift of its values vanish, and its transformed input is ψ(𝓡(0)): its
activity drift is ν[ψ(𝓡(0))/𝒫−g]₊, positive exactly when the basal residue's transformed input
exceeds g𝒫 (the residue exception) and zero otherwise; value alone supplies no drive (D(0,0,v)=0)
while a selection or retained focus does (D(0,1,v)>0, the zero-threshold and retained-focus
exceptions); and a heard word's drive e_w enters its own receiver's brackets with coefficient
(1−β)𝒞_j and no other receiver's. -/
@[clause "10.17" 16]
theorem result_10_17_clause_16 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (h : Fin N) (hx : mindActivity s h = 0)
    (hr : ∀ l, mindTrace s h l = 0) (hrow : ∀ j, mindRelation s h j = 0)
    (hcol : ∀ j, mindRelation s j h = 0) (hu : u h = 0) (hq : q h = 0) :
    (∀ j, assembledDrift I.drift u q s (.inl (h, j)) = 0) ∧
    (∀ j, assembledDrift I.drift u q s (.inl (j, h)) = 0) ∧
    (∀ b a, assembledDrift I.drift u q s (.inr (.inr (.inl (h, b, a)))) = 0) ∧
    assembledInputs I.drift u q s h = I.transform.ψ (I.residue (fun _ ↦ 0)) ∧
    (0 < assembledDrift I.drift u q s (.inr (.inl h)) ↔
      I.activity.g * pool I.activity.σ (assembledInputs I.drift u q s) <
        I.transform.ψ (I.residue (fun _ ↦ 0))) ∧
    (∀ v, I.drive 0 0 v = 0) ∧ (∀ v, 0 < I.drive 0 1 v) ∧
    (∀ w j, structuralBracket I.drift u q s w j =
      (1 - I.drift.β) * I.drift.presence (mindTrace s j) *
          I.drift.drive (u w) (q w) (mindValue s w) +
      ((1 - I.drift.β) * I.drift.presence (mindTrace s j) *
          -∑ l, mindRelation s w l * mindActivity s l +
        I.drift.β * mindActivity s w *
          (I.drift.presence (mindTrace s j) - mindRelation s w j))) := by
  obtain ⟨h1, h2, -, h4, h5, h6, -, -⟩ := result_10_16_clause_8 A u q s h hx hr hrow hcol hu hq
  have hP : 0 < pool I.activity.σ (assembledInputs I.drift u q s) :=
    pool_pos _ _ I.activity.σ_pos fun j ↦ I.transform.nonneg _
  refine ⟨h1, h2, h4, h5, ?_, fun v ↦ A.drive_zero v, fun v ↦ ?_, fun w j ↦ ?_⟩
  · rw [h6]
    constructor
    · intro hpos
      by_contra hc; push Not at hc
      have : I.transform.ψ (I.residue (fun _ ↦ 0)) / pool I.activity.σ
          (assembledInputs I.drift u q s) - I.activity.g ≤ 0 := by
        rw [sub_nonpos, div_le_iff₀ hP]; linarith
      rw [max_eq_right this, mul_zero] at hpos
      exact lt_irrefl _ hpos
    · intro hlt
      apply mul_pos I.activity.ν_pos
      apply lt_max_of_lt_left
      rw [sub_pos, lt_div_iff₀ hP]; linarith
  · have := A.drive_attended 0 le_rfl v
    rw [A.drive_zero] at this
    exact this
  · simp only [structuralBracket]; ring

/-- 10.17 clause 17 ((CC9.11), CC7's count rule, the field corners); ORDER O28. CC7's corner, its
holds named: gain held (`gain_held`, constant M), drive held (`drive_held`: value removed from the
drive, native focus below qualification, no primary delivery, the training input unaffected by
acts), activities and presences the training vector (`held_coholding`); the field corners are
bracket algebra at the named limits. Admission: an admitted instance I. Own conditions: a receiver i
with zero entering row, the training vector a with ‖a‖²>0, a_i ≥ 0, and the comparison row following
II. Supplied step: none. Conclusion: the row from zero is
W_ij(t)=a_j[(1−β)e_i+βa_i]/[(1−β)‖a‖²+βa_i](1−e^{−Ω_it}), Ω_i=M[(1−β)‖a‖²+βa_i] (10.16 clause 1);
each query's first individual count (`queryCount`) is zero if 𝒟<0, 1+⌊log(𝒢/(𝒢−𝒟))/(Ωℓ)⌋ if
𝒢>𝒟 ≥ 0 and infinity otherwise, and it is exactly the first count at which the margin
𝒢(1−e^{−Ω𝔫ℓ})−𝒟 is positive (none before it, the margin passing at it when finite; a rising query,
𝒢 ≥ 0, passes exactly from it on, and a falling query, 𝒢 ≤ 0, passing at a count passes at every
earlier one); over a finite battery the joint first count is 𝔫 exactly when the maximum of the
individual counts is 𝔫 and every margin passes at 𝔫 (take the maximum, then test every margin at
that integer), and some count passes every margin exactly when the maximum is finite and every
margin passes there, the joint count being infinite otherwise; the bracket at β=0 with 𝒞=x is the
delta rule x_j(e_i−Σ_dW_idx_d), and on the surface ℰ_i=0 it is the instar βx_i(𝒞_j−W_ij). -/
@[clause "10.17" 17]
theorem result_10_17_clause_17 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : ℝ → MindState (Fin N) n T Λ) (i : Fin N) {m U : ℝ} (a : Fin N → ℝ)
    (hA : 0 < ∑ l, a l ^ 2) (hai : 0 ≤ a i) (gain_held : ∀ z, I.gain z = m)
    (drive_held : ∀ t, I.drive (u i) (q i) (mindValue (s t) i) = U)
    (held_coholding : ∀ t j, mindActivity (s t) j = a j ∧
      I.presence (mindTrace (s t) j) = a j)
    (hrow : ∀ t, HasDerivAt (fun t ↦ mindRelation (s t) i)
      (fun j ↦ assembledDrift I.drift u q (s t) (.inl (i, j))) t)
    (hzero : mindRelation (s 0) i = 0) :
    (∀ t j, mindRelation (s t) i j = a j * (((1 - I.β) * U + I.β * a i) /
      ((1 - I.β) * ∑ l, a l ^ 2 + I.β * a i)) *
        (1 - Real.exp (-(m * ((1 - I.β) * ∑ l, a l ^ 2 + I.β * a i) * t)))) ∧
    (∀ G D Ω ℓ : ℝ, 0 < Ω → 0 < ℓ →
      (D < 0 → queryCount G D Ω ℓ = 0) ∧
      (0 ≤ D → D < G → queryCount G D Ω ℓ =
        ((⌊Real.log (G / (G - D)) / (Ω * ℓ)⌋₊ + 1 : ℕ) : ℕ∞)) ∧
      (0 ≤ D → G ≤ D → queryCount G D Ω ℓ = ⊤) ∧
      (∀ k : ℕ, D < G * (1 - Real.exp (-(Ω * k * ℓ))) → queryCount G D Ω ℓ ≤ k) ∧
      (∀ k : ℕ, queryCount G D Ω ℓ = k → D < G * (1 - Real.exp (-(Ω * k * ℓ)))) ∧
      (0 ≤ G → ∀ k : ℕ, D < G * (1 - Real.exp (-(Ω * k * ℓ))) ↔ queryCount G D Ω ℓ ≤ k) ∧
      (G ≤ 0 → ∀ k k' : ℕ, k ≤ k' → D < G * (1 - Real.exp (-(Ω * k' * ℓ))) →
        D < G * (1 - Real.exp (-(Ω * k * ℓ))))) ∧
    (∀ {β' : Type} (Q : Finset β') (G D : β' → ℝ) (Ω ℓ : ℝ), 0 < Ω → 0 < ℓ →
      (∀ k : ℕ, ((∀ b ∈ Q, D b < G b * (1 - Real.exp (-(Ω * k * ℓ)))) ∧
          ∀ k' : ℕ, k' < k → ¬ ∀ b ∈ Q, D b < G b * (1 - Real.exp (-(Ω * k' * ℓ)))) ↔
        (Q.sup (fun b ↦ queryCount (G b) (D b) Ω ℓ) = k ∧
          ∀ b ∈ Q, D b < G b * (1 - Real.exp (-(Ω * k * ℓ))))) ∧
      ((∃ k : ℕ, ∀ b ∈ Q, D b < G b * (1 - Real.exp (-(Ω * k * ℓ)))) ↔
        ∃ k : ℕ, Q.sup (fun b ↦ queryCount (G b) (D b) Ω ℓ) = k ∧
          ∀ b ∈ Q, D b < G b * (1 - Real.exp (-(Ω * k * ℓ))))) ∧
    (∀ (x C W : Fin N → ℝ) (e : ℝ) (r j : Fin N), (1 - 0) * C j * (e - ∑ d, W d * x d) +
      0 * x r * (C j - W j) = C j * (e - ∑ d, W d * x d)) ∧
    (∀ (β xr Cj Wj E : ℝ), E = 0 → (1 - β) * Cj * E + β * xr * (Cj - Wj) = β * xr * (Cj - Wj)) := by
  obtain ⟨-, h2, -⟩ := result_10_16_clause_1 A u q s i a hA hai gain_held drive_held
    held_coholding hrow
  refine ⟨fun t j ↦ h2 hzero t j, fun G D Ω ℓ hΩ hℓ ↦ ⟨fun hD ↦ ?_, fun hD hDG ↦ ?_,
    fun hD hGD ↦ ?_, queryCount_spec hΩ hℓ⟩,
    fun Q G D Ω ℓ hΩ hℓ ↦ joint_query_count Q G D hΩ hℓ,
    fun x C W e r j ↦ by ring, fun β xr Cj Wj E hE ↦ by rw [hE]; ring⟩
  · simp [queryCount, hD]
  · simp [queryCount, not_lt.2 hD, hDG]
  · simp [queryCount, not_lt.2 hD, not_lt.2 hGD]

/-- 10.17 clause 18 ((CC9.12), the allowance and the caps); ORDER O30, restated O31 on the mind's
own noise. Every part moving: the run on the mind's own noise (`StateExperiment.own`), every writer,
value and native mode in its drift. Admission-and-adapter: an experiment on the mind's own noise.
Own conditions: a horizon H within the experiment's, for every noise coordinate d a cumulative-noise
allowance χ_d>0 and a number Γ_d, and an input event E_u of mass at least 1−ε_in (the received-input
envelope); for the caps a content, a time t and its activity innovation within δ of its start; any
global run, coordinate off the activity floor, drift bound K on [0,t] and innovation bound χ; a
trace solving D4 along a bounded activity. Supplied step: none. Conclusion: there is one measurable
event inside E_u, of mass at least 1−min{1, ε_in+Σ_{Γ_d≠0}2exp(−χ_d²/(2Γ_d²H))} (no independence
of the noises used; zero-loading coordinates contribute nothing), on which every draw is well
constructed for the mind's own driver and, up to every time t ≤ H up to which every coordinate's
Brownian loading along the run — the mind's own loading (`ownLoading`: the instance's amplitude at
the run's own state, input and focus) — has Euclidean norm at most Γ_d at almost every time (up to
exit from the box on which Γ_d bounds it), every coordinate of the run's cumulative noise stays
below χ_d: no bound on the loading outside that region is used; on a draw
whose activity innovation stays within δ the activity is at most max(x_i(0),1−g)+2δ (its drift is
nonpositive above 1−g and reflection cannot push it); a relation or value coordinate whose drift
stays within K has |W(t)| ≤ |W(0)|+tK+χ; and a trace solving D4 along an activity in [0,X] from
r(0) ≥ 0 stays in [0,max(r(0),X)]. -/
@[clause "10.17" 18]
theorem result_10_17_clause_18 (E : StateExperiment Ω N n T Λ J) :
    (∀ {H : ℝ≥0}, H ≤ E.horizon → ∀ {εu : ℝ} (χ Γ : CoordinateIndex (Fin N) n T Λ → ℝ),
      (∀ c, 0 < χ c) → ∀ Eu : Set Ω, MeasurableSet Eu → 1 - εu ≤ E.ground.μ.real Eu →
      ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ Eu ∧
        (∀ z ∈ good, E.own.data.toPhysicalNoiseData.Good z) ∧
        1 - min 1 (εu + ∑ c ∈ Finset.univ.filter (fun c ↦ Γ c ≠ 0),
          2 * Real.exp (-(χ c ^ 2 / (2 * Γ c ^ 2 * H)))) ≤ E.ground.μ.real good ∧
        ∀ z ∈ good, ∀ t ≤ H, (∀ᵐ s ∂MathFin.ItoIntegralL2.timeMeasure, s ∈ Ioc 0 t → ∀ c,
          ∑ k, (E.ownLoading z s c k) ^ 2 ≤ Γ c ^ 2) →
          ∀ s ≤ t, ∀ c, |(E.own.data.toPhysicalNoiseData.globalData z).driver s c| < χ c) ∧
    (∀ (H' : ℝ≥0) (i : Fin N) (z : Ω) (δ : ℝ), 0 ≤ δ → ∀ t : HorizonTime (H' : ℝ),
      (∀ s, s ≤ t → |actualScalarDriver E.own.data.toPhysicalNoiseData H' i z s -
        actualScalarDriver E.own.data.toPhysicalNoiseData H' i z ⟨0, le_rfl, H'.coe_nonneg⟩| ≤ δ) →
      actualScalarPath E.own.data.toPhysicalNoiseData H' i z t ≤
        max (mindActivity (E.own.data.toPhysicalNoiseData.start z).val i)
          (1 - E.mind.activity.g) + 2 * δ) ∧
    (∀ (G : PhysicalGlobalData N n T Λ) (c : CoordinateIndex (Fin N) n T Λ), mindFloor c = false →
      ∀ (t K χ' : ℝ), 0 ≤ t → (∀ w ∈ Icc 0 t,
        |assembledDrift G.data (G.input w) (G.pulse w) (G.state w) c| ≤ K) →
      |G.driver t.toNNReal c| ≤ χ' → |G.state t c| ≤ |G.state 0 c| + t * K + χ') ∧
    (∀ (d lam X : ℝ) (x r : ℝ → ℝ), 0 ≤ d → 0 < lam → IntervalIntegrable x volume 0 d →
      ContinuousOn r (Icc 0 d) → (∀ w ∈ Icc 0 d, r w = r 0 + ∫ v in (0:ℝ)..w, lam * (x v - r v)) →
      0 ≤ r 0 → (∀ w ∈ Icc 0 d, 0 ≤ x w ∧ x w ≤ X) → 0 ≤ r d ∧ r d ≤ max (r 0) X) := by
  refine ⟨fun hH εu χ Γ hχ Eu hEu hEuμ ↦ ?_, fun H' i z δ hδ t hw ↦ ?_,
    fun G c hc t K χ' ht hK hN ↦ ?_, fun d lam X x r hd hl hx hr heq hr0 hxX ↦ ?_⟩
  · exact E.own_allowance_event hH χ Γ hχ Eu hEu hEuμ
  · have hg := E.mind.activity.g_lt_one
    exact activity_upper_comparison E.own.data.toPhysicalNoiseData H' i z (by linarith) hδ t
      (fun s _ ↦ (assembledTarget_bounds _ _ _ _ i).2.le) hw
  · have e := physicalGlobal_increment G c hc le_rfl ht
    have hint : |∫ w in (0:ℝ)..t, assembledDrift G.data (G.input w) (G.pulse w) (G.state w) c| ≤
        K * |t - 0| := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (C := K) (a := 0) (b := t)
        (f := fun w ↦ assembledDrift G.data (G.input w) (G.pulse w) (G.state w) c)
        (fun w hw ↦ by
          rw [Real.norm_eq_abs]
          exact hK w (by rw [uIoc_of_le ht] at hw; exact ⟨hw.1.le, hw.2⟩))
      rwa [Real.norm_eq_abs] at this
    have h0 : G.driver (0 : ℝ).toNNReal c = 0 := by
      have e0 := physicalGlobal_coordinate_equation G 0 le_rfl c
      rcases c with ij | (i | (iba | il))
      · simp only [intervalIntegral.integral_same, add_zero] at e0; linarith
      · simp [mindFloor] at hc
      · simp only [intervalIntegral.integral_same, add_zero] at e0; linarith
      · simp only [intervalIntegral.integral_same, add_zero] at e0; linarith
    have e' : G.state t c - G.state 0 c = (∫ w in (0:ℝ)..t,
        assembledDrift G.data (G.input w) (G.pulse w) (G.state w) c) + G.driver t.toNNReal c := by
      rw [e, h0, sub_zero]
    have hab := abs_sub_abs_le_abs_sub (G.state t c) (G.state 0 c)
    have hsum := abs_add_le (∫ w in (0:ℝ)..t,
      assembledDrift G.data (G.input w) (G.pulse w) (G.state w) c) (G.driver t.toNNReal c)
    rw [sub_zero, abs_of_nonneg ht] at hint
    rw [e'] at hab
    linarith
  · have hret := trace_retention hd x r hx hr heq
    have he0 := Real.exp_pos (-lam * d)
    have he1 : Real.exp (-lam * d) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hX : 0 ≤ X := le_trans (hxX 0 ⟨le_rfl, hd⟩).1 (hxX 0 ⟨le_rfl, hd⟩).2
    have hI : ∫ w in (0:ℝ)..d, Real.exp (-lam * (d - w)) = (1 - Real.exp (-lam * d)) / lam := by
      exact integral_exp_decay (γ := lam) (t := d) hl.ne'
    have hlo : 0 ≤ ∫ w in (0:ℝ)..d, Real.exp (-lam * (d - w)) * x w :=
      intervalIntegral.integral_nonneg hd fun w hw ↦ mul_nonneg (Real.exp_pos _).le (hxX w hw).1
    have hhi : ∫ w in (0:ℝ)..d, Real.exp (-lam * (d - w)) * x w ≤
        ∫ w in (0:ℝ)..d, Real.exp (-lam * (d - w)) * X := by
      apply intervalIntegral.integral_mono_on hd
      · exact (hx.continuousOn_mul (Continuous.continuousOn (by fun_prop)))
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
      · intro w hw; exact mul_le_mul_of_nonneg_left (hxX w hw).2 (Real.exp_pos _).le
    rw [intervalIntegral.integral_mul_const, hI] at hhi
    rw [hret]
    constructor
    · positivity
    · have : lam * ((1 - Real.exp (-lam * d)) / lam * X) = (1 - Real.exp (-lam * d)) * X := by
        field_simp
      rcases le_total (r 0) X with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; nlinarith

/-- 10.17 clause 19 ((CC9.12), the first-exit closure); ORDER O30. Every part moving: any global run
of the mind (every draw of the run on its own noise is one). Admission-free: the global run's
primitive data. Own conditions: a proposed box with an upper face hi on every coordinate and a lower
face lo on the signed coordinates (relations and values), the activity and trace coordinates' lower
face being zero; the run starting in it (zero initial activity or trace allowed); and caps strictly
inside it by a margin m>0 at its upper and signed faces at every time up to which the run has stayed
in it (clause 18's caps on the box supply them). Supplied step: none. Conclusion: the run stays in
the box on all of [0,H], its activities and traces in [0,hi]: the first exit would have to sit
strictly inside at an upper or signed face, and the nonnegativity faces are held by reflection and
the trace equation (the run's activities and traces are nonnegative), with no lower clearance and no
fictitious negative interior; a box that fails to close is a failed certificate, not a guarantee. -/
@[clause "10.17" 19]
theorem result_10_17_clause_19 (G : PhysicalGlobalData N n T Λ) {H m : ℝ} (hH : 0 ≤ H)
    (hm : 0 < m) (lo hi : CoordinateIndex (Fin N) n T Λ → ℝ)
    (h0 : ∀ c, (nonnegFace c = false → lo c ≤ G.state 0 c) ∧ G.state 0 c ≤ hi c)
    (hcap : ∀ t ∈ Icc 0 H, (∀ s ∈ Icc 0 t, ∀ c,
        (nonnegFace c = false → lo c ≤ G.state s c) ∧ G.state s c ≤ hi c) →
      ∀ c, (nonnegFace c = false → lo c + m ≤ G.state t c) ∧ G.state t c ≤ hi c - m) :
    ∀ t ∈ Icc 0 H, ∀ c,
      (if nonnegFace c then 0 ≤ G.state t c else lo c ≤ G.state t c) ∧ G.state t c ≤ hi c :=
  global_box_closure G hH hm lo hi h0 hcap

/-- 10.17 clause 20 ((CC9.13)–(CC9.14)); ORDER O28. Every part moving: the enclosures are the
complete continued state's; the counts are on the event of (CC9.12). Admission-free: reals. Own
conditions: transformed-input bounds 𝒥⁻ ≤ 𝒥 ≤ 𝒥⁺ and a required share 0<ϑ<1; for the counts three
0–1 sequences with s ⇒ a ⇒ t (a certified lower margin passing implies the actual battery passes,
which implies the upper margins pass). Supplied step: none. Conclusion: the rectangular margins
(1−ϑ)𝒥_i⁻−ϑ(σ+Σ_{d≠i}𝒥_d⁺) ≤ 𝒬_i ≤ (1−ϑ)𝒥_i⁺−ϑ(σ+Σ_{d≠i}𝒥_d⁻), the queried content not counted
twice; the prefix count Σ_{m≤K}Π_{𝔫≤m}(1−[p_𝔫]) is K+1 exactly when nothing passes by K and is the
first passing index otherwise; and count(t) ≤ count(a) ≤ count(s), so min(𝔑_form,K+1) is enclosed,
certified when the two ends agree below K+1. -/
@[clause "10.17" 20]
theorem result_10_17_clause_20 :
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (Jl Jv Ju : ι → ℝ) (i : ι) (σ ϑ : ℝ),
      0 < ϑ → ϑ < 1 → (∀ d, Jl d ≤ Jv d) → (∀ d, Jv d ≤ Ju d) →
      (1 - ϑ) * Jl i - ϑ * (σ + ∑ d ∈ Finset.univ.erase i, Ju d) ≤
          (1 - ϑ) * Jv i - ϑ * (σ + ∑ d ∈ Finset.univ.erase i, Jv d) ∧
        (1 - ϑ) * Jv i - ϑ * (σ + ∑ d ∈ Finset.univ.erase i, Jv d) ≤
          (1 - ϑ) * Ju i - ϑ * (σ + ∑ d ∈ Finset.univ.erase i, Jl d)) ∧
    (∀ (p : ℕ → Prop) [DecidablePred p] (K : ℕ),
      (prefixCount p K = K + 1 ↔ ∀ k ≤ K, ¬ p k) ∧
      (∀ m ≤ K, p m → (∀ k < m, ¬ p k) → prefixCount p K = m)) ∧
    (∀ (sl a tu : ℕ → Prop) [DecidablePred sl] [DecidablePred a] [DecidablePred tu] (K : ℕ),
      (∀ k, sl k → a k) → (∀ k, a k → tu k) →
      prefixCount tu K ≤ prefixCount a K ∧ prefixCount a K ≤ prefixCount sl K) := by
  refine ⟨fun Jl Jv Ju i σ ϑ h0 h1 hl hu ↦ ⟨?_, ?_⟩, fun p _ K ↦ prefixCount_spec p K,
    fun sl a tu _ _ _ K hsa hat ↦ ⟨prefixCount_anti a tu K hat, prefixCount_anti sl a K hsa⟩⟩
  · have h1' : 0 ≤ 1 - ϑ := by linarith
    have := Finset.sum_le_sum (s := Finset.univ.erase i) fun d _ ↦ hu d
    nlinarith [mul_le_mul_of_nonneg_left (hl i) h1']
  · have h1' : 0 ≤ 1 - ϑ := by linarith
    have := Finset.sum_le_sum (s := Finset.univ.erase i) fun d _ ↦ hl d
    nlinarith [mul_le_mul_of_nonneg_left (hu i) h1']

/-- 10.17 clause 21 ((CC9.15) and the preparation); ORDER O28. Every part moving: the complete
continued enclosure bounds the target; the run is the mind's own. Admission-and-adapter: an
experiment on the mind's own noise and its run on the mind's own driver. Own conditions: a content
i, aperture H, a draw whose actual complete target stays at least α+Δ (or at most 𝒯⁺) through t and
whose activity innovation stays within χ; for the preparation measurable events. Supplied step:
none. Conclusion: from any nonnegative entering activity x_i(t) ≥ (α+Δ)(1−e^{−νt})−2χ, so for Δ>2χ
an aperture H_i ≥ ν⁻¹log((α+Δ)/(Δ−2χ)) reaches α; an upper target cap with max(x_enter,𝒯⁺)+2χ<α
excludes awareness through the aperture; and a uniform conditional guarantee over a preparation of
chance at least 𝔭_prep gives at least 𝔭_prep(1−ε_H), otherwise only the joint subtraction. -/
@[clause "10.17" 21]
theorem result_10_17_clause_21 (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (i : Fin N) (z : Ω)
    {α Δ χ : ℝ} (hαΔ : 0 ≤ α + Δ) (hχ : 0 ≤ χ) :
    let S := E.own.data.toPhysicalNoiseData
    (∀ t : HorizonTime (H : ℝ),
      (∀ s : HorizonTime (H : ℝ), s ≤ t → α + Δ ≤ actualTarget S i z s) →
      (∀ s, s ≤ t → |actualScalarDriver S H i z s -
        actualScalarDriver S H i z ⟨0, le_rfl, H.coe_nonneg⟩| ≤ χ) →
      (α + Δ) * (1 - Real.exp (-S.data.activity.ν * t)) - 2 * χ ≤ actualScalarPath S H i z t) ∧
    (∀ t : ℝ, 0 < Δ - 2 * χ → Real.log ((α + Δ) / (Δ - 2 * χ)) / S.data.activity.ν ≤ t →
      α ≤ (α + Δ) * (1 - Real.exp (-S.data.activity.ν * t)) - 2 * χ) ∧
    (∀ (Tp : ℝ), 0 ≤ Tp → ∀ t : HorizonTime (H : ℝ),
      (∀ s : HorizonTime (H : ℝ), s ≤ t → actualTarget S i z s ≤ Tp) →
      (∀ s, s ≤ t → |actualScalarDriver S H i z s -
        actualScalarDriver S H i z ⟨0, le_rfl, H.coe_nonneg⟩| ≤ χ) →
      max (mindActivity (S.start z).val i) Tp + 2 * χ < α → actualScalarPath S H i z t < α) ∧
    (∀ {Ω' : Type} [MeasurableSpace Ω'] (μ : Measure Ω') [IsProbabilityMeasure μ]
      {Prep Good : Set Ω'}, MeasurableSet Good → ∀ {pprep εH : ℝ}, pprep ≤ μ.real Prep →
      εH ≤ 1 → μ.real (Prep \ Good) ≤ εH * μ.real Prep →
      pprep * (1 - εH) ≤ μ.real (Prep ∩ Good) ∧
        μ.real Prep - μ.real Goodᶜ ≤ μ.real (Prep ∩ Good)) := by
  intro S
  have hν := S.data.activity.ν_pos
  refine ⟨fun t htg hw ↦ ?_, fun t hpos ht ↦ ?_, fun Tp hTp t htg hw hcap ↦ ?_,
    fun μ _ Prep Good hG pprep εH hp hε hcond ↦ result_10_10_clause_14 μ hG hp hε hcond⟩
  · have h := activity_lower_comparison S H i z hαΔ hχ t htg hw
    have : 0 ≤ Real.exp (-S.data.activity.ν * t) * mindActivity (S.start z).val i :=
      mul_nonneg (Real.exp_pos _).le ((S.start z).property.1 i)
    linarith
  · rcases eq_or_lt_of_le hαΔ with h | h
    · rw [← h]; linarith
    · have hlog : Real.log ((α + Δ) / (Δ - 2 * χ)) ≤ S.data.activity.ν * t := by
        have := (div_le_iff₀ hν).1 ht; linarith
      have hexp : Real.exp (-S.data.activity.ν * t) ≤ (Δ - 2 * χ) / (α + Δ) := by
        rw [← Real.exp_log (div_pos hpos h)]
        apply Real.exp_le_exp.2
        rw [show (Δ - 2 * χ) / (α + Δ) = ((α + Δ) / (Δ - 2 * χ))⁻¹ by rw [inv_div], Real.log_inv]
        linarith
      have := (le_div_iff₀ h).1 hexp
      nlinarith
  · have h := activity_upper_comparison S H i z hTp hχ t htg hw
    linarith

/-! ### 10.18 -/

omit [Fintype T] [Fintype J] in
/-- 10.18 clause 1 ((AB1.1)); ORDER O28. Every part moving: an identity of the complete target and
raw input at any state of any instance. Admission-free: any instance I. Own conditions: a candidate
h with zero sensed input (h ∉ C_in), a set 𝖩 of learned component thoughts, awareness α and
clearance Δ with α+Δ>0. Supplied step: none. Conclusion: the candidate's complete raw input is
D(0,q_h,v_h)+𝓡_h+Σ_{j∈𝖩}W_hjx_j+Σ_{d∉𝖩}W_hdx_d (every u_j may vanish while the learned recurrent
sums do not); and with ϑ=g+α+Δ the read test 𝒬=(1−ϑ)𝒥_i−ϑ(σ+Σ_{d≠i}𝒥_d)>0 is exactly 𝒯_i>α+Δ, the
whole pool, diagonals and every other concept retained. -/
@[clause "10.18" 1]
theorem result_10_18_clause_1 (I : EquationInstance N n T Λ J) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (h i : Fin N) (Js : Finset (Fin N)) (hu : u h = 0)
    {α Δ : ℝ} (hαΔ : 0 < α + Δ) :
    rawInput (fun j ↦ I.drift.drive (u j) (q j) (mindValue s j))
        (fun j ↦ I.drift.residue (mindTrace s j)) (mindRelation s) (mindActivity s) h =
      I.drift.drive 0 (q h) (mindValue s h) + I.drift.residue (mindTrace s h) +
        ∑ j ∈ Js, mindRelation s h j * mindActivity s j +
        ∑ d ∈ Jsᶜ, mindRelation s h d * mindActivity s d ∧
    (α + Δ < normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q s) i ↔
      (I.activity.g + α + Δ) * restLoad I.activity.σ (assembledInputs I.drift u q s) i <
        (1 - (I.activity.g + α + Δ)) * assembledInputs I.drift u q s i) := by
  refine ⟨?_, ?_⟩
  · simp only [rawInput, hu]
    rw [← Finset.sum_add_sum_compl Js]
    ring
  · rw [(result_10_17_clause_1 I u q s i hαΔ).1, (result_10_17_clause_1 I u q s i hαΔ).2.1]

/-- 10.18 clause 2 (both writers at a blank row); ORDER O28. Every part moving: identities of the
complete drift at a state with the actual gain. Admission: an admitted instance I. Own conditions: a
candidate h with zero incoming row and a nonnegative drive; a component j with W_jh=0. Supplied
step: none. Conclusion: the candidate's incoming drift from a present component is
M[(1−β)𝒞_je_h+βx_h𝒞_j], positive when x_h𝒞_j>0; the initially blank return edge has drift
M𝒞_h[(1−β)ℰ_j+βx_j] with ℰ_j=e_j−Σ_lW_jlx_l the component's own error, negative exactly when (with
𝒞_h>0) the old row overpredicts its receiver enough that (1−β)ℰ_j+βx_j<0: co-presence and a seed
alone do not guarantee both directions. -/
@[clause "10.18" 2]
theorem result_10_18_clause_2 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (h j : Fin N)
    (hrow : ∀ l, mindRelation s h l = 0) (he : 0 ≤ I.drive (u h) (q h) (mindValue s h))
    (hjh : mindRelation s j h = 0) :
    assembledDrift I.drift u q s (.inl (h, j)) = currentGain I.drift u s *
      ((1 - I.β) * I.presence (mindTrace s j) * I.drive (u h) (q h) (mindValue s h) +
        I.β * mindActivity s h * I.presence (mindTrace s j)) ∧
    (0 < mindActivity s h → 0 < I.presence (mindTrace s j) →
      0 < assembledDrift I.drift u q s (.inl (h, j))) ∧
    assembledDrift I.drift u q s (.inl (j, h)) = currentGain I.drift u s *
      (I.presence (mindTrace s h) * ((1 - I.β) * (I.drive (u j) (q j) (mindValue s j) -
        ∑ l, mindRelation s j l * mindActivity s l) + I.β * mindActivity s j)) ∧
    (0 < I.presence (mindTrace s h) → (assembledDrift I.drift u q s (.inl (j, h)) < 0 ↔
      (1 - I.β) * (I.drive (u j) (q j) (mindValue s j) -
        ∑ l, mindRelation s j l * mindActivity s l) + I.β * mindActivity s j < 0)) := by
  have hM := currentGain_pos A u s
  have h1 : assembledDrift I.drift u q s (.inl (h, j)) = currentGain I.drift u s *
      ((1 - I.β) * I.presence (mindTrace s j) * I.drive (u h) (q h) (mindValue s h) +
        I.β * mindActivity s h * I.presence (mindTrace s j)) := by
    rw [relation_drift_eq]
    simp only [structuralBracket, hrow, zero_mul, Finset.sum_const_zero, sub_zero]
    rfl
  have h2 : assembledDrift I.drift u q s (.inl (j, h)) = currentGain I.drift u s *
      (I.presence (mindTrace s h) * ((1 - I.β) * (I.drive (u j) (q j) (mindValue s j) -
        ∑ l, mindRelation s j l * mindActivity s l) + I.β * mindActivity s j)) := by
    rw [relation_drift_eq]
    simp only [structuralBracket, hjh, sub_zero]
    change _ * ((1 - I.β) * I.presence (mindTrace s h) * (I.drive (u j) (q j) (mindValue s j) -
      ∑ l, mindRelation s j l * mindActivity s l) +
      I.β * mindActivity s j * I.presence (mindTrace s h)) = _
    ring
  refine ⟨h1, fun hx hcj ↦ ?_, h2, fun hc ↦ ?_⟩
  · rw [h1]
    have hβ := A.binding_positive
    have hβ1 := A.binding_lt_one
    have : 0 ≤ (1 - I.β) * I.presence (mindTrace s j) * I.drive (u h) (q h) (mindValue s h) := by
      have : 0 ≤ 1 - I.β := by linarith
      positivity
    have : 0 < I.β * mindActivity s h * I.presence (mindTrace s j) := by positivity
    exact mul_pos hM (by linarith)
  · rw [h2]
    constructor
    · intro hneg
      by_contra hc'; push Not at hc'
      have := mul_nonneg hM.le (mul_nonneg hc.le hc')
      linarith
    · intro hneg
      exact mul_neg_of_pos_of_neg hM (mul_neg_of_pos_of_neg hc hneg)

/-- 10.18 clause 3 ((AB1.2), the whole-mind balance and the directions); ORDER O28. Every part
moving: CC9's balance applied to the shared learned components, the denominator over all contents.
Admission: an admitted instance I. Own conditions: an input, mode, physical state and receiver.
Supplied step: none; 10.17 clauses 9 and 10. Conclusion: an active receiver balances both writers
exactly at W^bal_ij=𝒞_j[(1−β)D(u_i,q_i,v_i)+βx_i]/((1−β)Σ_d𝒞_dx_d+βx_i), an inactive one exactly
when every presence vanishes or its prediction equals its drive; the complete drift vanishes exactly
under the activity, trace, bracket and value conditions; and the balance's directions (drive and own
presence nondecreasing, another's presence nonincreasing, receiver activity either sign) are 10.17
clause 9's derivatives; and at an active receiver (β>0, x>0) with nonnegative drive, presences and
activities: at fixed other arguments, increasing the receiver's drive cannot decrease the balanced
link (AB1.2), increasing its sender's presence cannot decrease it, and increasing another sender's
presence cannot increase this one link's allocation. -/
@[clause "10.18" 3]
theorem result_10_18_clause_3 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s) (i : Fin N) :
    (0 < mindActivity s i → ((∀ j, structuralBracket I.drift u q s i j = 0) ↔
      ∀ j, mindRelation s i j = balancedLink I.drift.β (I.drift.drive (u i) (q i) (mindValue s i))
        (mindActivity s i) (fun d ↦ I.drift.presence (mindTrace s d)) (mindActivity s) j)) ∧
    (mindActivity s i = 0 → ((∀ j, structuralBracket I.drift u q s i j = 0) ↔
      (∀ j, I.presence (mindTrace s j) = 0) ∨
        ∑ l, mindRelation s i l * mindActivity s l = I.drive (u i) (q i) (mindValue s i))) ∧
    (assembledDrift I.drift u q s = 0 ↔
      (∀ i, mindActivity s i = normalizedTarget I.activity.σ I.activity.g
        (assembledInputs I.drift u q s) i) ∧
      (∀ i l, mindTrace s i l = mindActivity s i) ∧
      (∀ i j, structuralBracket I.drift u q s i j = 0) ∧
      (∀ i b a, I.presence (mindTrace s i) * I.response (fun b' ↦ I.drift.reward u b' -
        ∑ j, I.presence (mindTrace s j) / I.τ a * mindValue s j b' a) b = 0)) ∧
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (β e x : ℝ) (Cv X : ι → ℝ) (j d : ι),
      (1 - β) * ∑ l, Cv l * X l + β * x ≠ 0 →
      HasDerivAt (fun e' ↦ balancedLink β e' x Cv X j)
        ((1 - β) * Cv j / ((1 - β) * ∑ l, Cv l * X l + β * x)) e ∧
      HasDerivAt (fun c ↦ balancedLink β e x (Function.update Cv j c) X j)
        (((1 - β) * e + β * x) * (((1 - β) * ∑ l, Cv l * X l + β * x) - (1 - β) * Cv j * X j) /
          ((1 - β) * ∑ l, Cv l * X l + β * x) ^ 2) (Cv j) ∧
      (d ≠ j → HasDerivAt (fun c ↦ balancedLink β e x (Function.update Cv d c) X j)
        (-((1 - β) * Cv j * ((1 - β) * e + β * x) * X d) /
          ((1 - β) * ∑ l, Cv l * X l + β * x) ^ 2) (Cv d))) ∧
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (β e : ℝ) (Cv X : ι → ℝ) (r j : ι),
      (1 - β) * ∑ l, Cv l * X l + β * X r ≠ 0 →
      HasDerivAt (fun y ↦ balancedLink β e y Cv (Function.update X r y) j)
        (Cv j * (β * ((1 - β) * ∑ l, Cv l * X l + β * X r) -
          ((1 - β) * e + β * X r) * (β + (1 - β) * Cv r)) /
            ((1 - β) * ∑ l, Cv l * X l + β * X r) ^ 2) (X r)) ∧
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (β e x : ℝ) (Cv X : ι → ℝ) (j d : ι), d ≠ j →
      0 < β → β ≤ 1 → 0 < x → 0 ≤ e → (∀ l, 0 ≤ Cv l) → (∀ l, 0 ≤ X l) →
      Monotone (fun e' ↦ balancedLink β e' x Cv X j) ∧
      MonotoneOn (fun c ↦ balancedLink β e x (Function.update Cv j c) X j) (Ici 0) ∧
      AntitoneOn (fun c ↦ balancedLink β e x (Function.update Cv d c) X j) (Ici 0)) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := result_10_17_clause_9 A u q s hs i
  exact ⟨h1, h2, (result_10_17_clause_10 A u q s).1, h3, h4,
    fun β e x Cv X j d hdj hβ0 hβ1 hx he hC hX ↦
      balancedLink_monotone β e x Cv X j d hdj hβ0 hβ1 hx he hC hX⟩

/-- 10.18 clause 4 ((AB1.3)); ORDER O28. Every part moving: partial effects at a fixed complete
state. Admission: an admitted instance I. Own conditions: an input, mode, state, receiver i and
sender j. Supplied step: none; 10.17 clause 5. Conclusion: a gain change ΔM alone changes a write by
ΔM[(1−β)𝒞_jℰ_i+βx_i(𝒞_j−W_ij)] (a partial change, not a two-trajectory identity); before clipping a
target's change has the sign of 𝒫⁰Δ𝒥−𝒥⁰Δ𝒫: more useful support helps only beyond its extra pool
charge. -/
@[clause "10.18" 4]
theorem result_10_18_clause_4 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i j : Fin N) :
    (∀ M1 : ℝ, M1 * structuralBracket I.drift u q s i j -
      assembledDrift I.drift u q s (.inl (i, j)) =
        (M1 - currentGain I.drift u s) * structuralBracket I.drift u q s i j) ∧
    (∀ J0 J1 P0 P1 : ℝ, 0 < P0 → 0 < P1 →
      (0 < J1 / P1 - J0 / P0 ↔ 0 < P0 * (J1 - J0) - J0 * (P1 - P0)) ∧
      (J1 / P1 - J0 / P0 < 0 ↔ P0 * (J1 - J0) - J0 * (P1 - P0) < 0)) := by
  obtain ⟨-, h2, -, -, h5, -, -⟩ := result_10_17_clause_5 A u q s i j
  exact ⟨h2, h5⟩

/-- 10.18 clause 5 ((AB1.4) and the zero-row direction); ORDER O28. Every part moving: two complete
runs, the prediction writer, damping, old bank and noise in their difference. Supplied step:
`damping_integrable`, the first run's damping M¹𝓛¹ integrable on [0,H] (10.17 clause 6). Own
conditions: as 10.17 clause 6 (the entering difference nonnegative, the net forcing at least γ' ≥ 0,
the damping in [0,L₊], the innovation difference within χ); for the zero-row direction two states of
one admitted instance at a zero candidate row with matched seed activity b_*>0 and drive E_* ≥ 0,
gains in [M₋,M₊] (M₋>0), comparison presence at least c₊ and separate presence at most c₋ ≥ 0 with
M₋c₊>M₊c₋. Conclusion: W¹(H)−W⁰(H) ≥ e^{−L₊H}[W¹(0)−W⁰(0)]+γ'(1−e^{−L₊H})/L₊−2χ; and the two
incoming drifts differ by at least [(1−β)E_*+βb_*](M₋c₊−M₊c₋)>0. -/
@[clause "10.18" 5 if damping_integrable]
theorem result_10_18_clause_5 (G1 G0 : PhysicalGlobalData N n T Λ) (hβ : G0.data.β = G1.data.β)
    (i j : Fin N) {H γ d0 ζ0 Mp Lp χ : ℝ} (hH : 0 ≤ H) (hLp : 0 < Lp)
    (damping_integrable : IntervalIntegrable (fun t ↦ actualGain G1 t *
      ((1 - G1.data.β) * actualPresence G1 j t * mindActivity (G1.state t) j +
        G1.data.β * mindActivity (G1.state t) i)) volume 0 H)
    {I : EquationInstance N n T Λ J} (A : InstanceAdmission I) (u1 q1 u0 q0 : Fin N → ℝ)
    (s1 s0 : MindState (Fin N) n T Λ) (h k : Fin N) {bs Es Mm Mx cp cm : ℝ} :
    (let β := G1.data.β
    let W := fun (G : PhysicalGlobalData N n T Λ) (t : ℝ) ↦ mindRelation (G.state t) i j
    let Lk := fun (G : PhysicalGlobalData N n T Λ) (t : ℝ) ↦
      (1 - β) * actualPresence G j t * mindActivity (G.state t) j + β * mindActivity (G.state t) i
    let Fs := fun (G : PhysicalGlobalData N n T Λ) (t : ℝ) ↦ actualPresence G j t *
      ((1 - β) * (G.data.drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i) -
        ∑ d ∈ Finset.univ.erase j, mindRelation (G.state t) i d * mindActivity (G.state t) d) +
        β * mindActivity (G.state t) i)
    let F0 := fun t ↦ Fs G0 t - Lk G0 t * W G0 t
    let U := fun t ↦ Fs G1 t - Fs G0 t - (Lk G1 t - Lk G0 t) * W G0 t
    let Z := fun t ↦ W G1 t - W G0 t
    let Nz := fun t ↦ G1.driver t.toNNReal (.inl (i, j)) - G0.driver t.toNNReal (.inl (i, j))
    0 ≤ Z 0 → (∀ t ∈ Icc 0 H, γ ≤ actualGain G1 t - actualGain G0 t) →
    (∀ t ∈ Icc 0 H, d0 ≤ F0 t) → (∀ t ∈ Icc 0 H, -ζ0 ≤ U t) →
    (∀ t ∈ Icc 0 H, 0 ≤ actualGain G1 t ∧ actualGain G1 t ≤ Mp) →
    (∀ t ∈ Icc 0 H, 0 ≤ actualGain G1 t * Lk G1 t ∧ actualGain G1 t * Lk G1 t ≤ Lp) →
    (∀ t ∈ Icc 0 H, |Nz t| ≤ χ) → 0 ≤ γ → 0 ≤ d0 → 0 ≤ γ * d0 - Mp * max ζ0 0 →
    Real.exp (-(Lp * H)) * Z 0 + (γ * d0 - Mp * max ζ0 0) * ((1 - Real.exp (-(Lp * H))) / Lp) -
      2 * χ ≤ Z H) ∧
    ((∀ l, mindRelation s1 h l = 0) → (∀ l, mindRelation s0 h l = 0) →
      mindActivity s1 h = bs → mindActivity s0 h = bs →
      I.drive (u1 h) (q1 h) (mindValue s1 h) = Es → I.drive (u0 h) (q0 h) (mindValue s0 h) = Es →
      0 < bs → 0 ≤ Es → 0 < Mm →
      Mm ≤ currentGain I.drift u1 s1 → currentGain I.drift u1 s1 ≤ Mx →
      Mm ≤ currentGain I.drift u0 s0 → currentGain I.drift u0 s0 ≤ Mx →
      cp ≤ I.presence (mindTrace s1 k) → 0 ≤ I.presence (mindTrace s0 k) →
      I.presence (mindTrace s0 k) ≤ cm → Mx * cm < Mm * cp →
      0 < ((1 - I.β) * Es + I.β * bs) * (Mm * cp - Mx * cm) ∧
      ((1 - I.β) * Es + I.β * bs) * (Mm * cp - Mx * cm) ≤
        assembledDrift I.drift u1 q1 s1 (.inl (h, k)) -
          assembledDrift I.drift u0 q0 s0 (.inl (h, k))) := by
  refine ⟨fun hZ0 hgap hF0 hU hM1 hML hχ hγ hd0 hc ↦
    (result_10_17_clause_6 G1 G0 hβ i j hH hLp damping_integrable hZ0 hgap hF0 hU hM1 hML hχ hγ
      hd0 hc).2, fun hr1 hr0 hx1 hx0 he1 he0 hb hE hMm hm1 hM1 hm0 hM0 hc1 hc0 hc0' hgain ↦ ?_⟩
  have hβ0 := A.binding_positive
  have hβ1 := A.binding_lt_one
  have hK : 0 < (1 - I.β) * Es + I.β * bs := by nlinarith
  have hd : ∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ), (∀ l, mindRelation s h l = 0) →
      mindActivity s h = bs → I.drive (u h) (q h) (mindValue s h) = Es →
      assembledDrift I.drift u q s (.inl (h, k)) =
        currentGain I.drift u s * I.presence (mindTrace s k) * ((1 - I.β) * Es + I.β * bs) := by
    intro u q s hr hx he
    rw [relation_drift_eq]
    simp only [structuralBracket, hr, zero_mul, Finset.sum_const_zero, sub_zero]
    change _ * ((1 - I.β) * I.presence (mindTrace s k) * I.drive (u h) (q h) (mindValue s h) +
      I.β * mindActivity s h * I.presence (mindTrace s k)) = _
    rw [hx, he]; ring
  rw [hd u1 q1 s1 hr1 hx1 he1, hd u0 q0 s0 hr0 hx0 he0]
  refine ⟨mul_pos hK (by linarith), ?_⟩
  have hcp : 0 ≤ cp := by nlinarith
  have h1 : Mm * cp ≤ currentGain I.drift u1 s1 * I.presence (mindTrace s1 k) :=
    mul_le_mul hm1 hc1 hcp (hMm.le.trans hm1)
  have h2 : currentGain I.drift u0 s0 * I.presence (mindTrace s0 k) ≤ Mx * cm :=
    mul_le_mul hM0 hc0' hc0 (hMm.le.trans (hm0.trans hM0))
  nlinarith

/-- 10.18 clause 6 ((AB1.5) and the old-prediction return); ORDER O28. The count's corner, its holds
named by the comparison's own conditions: noise-free coholding with constant activity and presence
𝖇, constant gain μ, a fixed drive (zero for unattended nonsensed receivers), no changing value or
focus drive, the acquisition calendar unaffected by acts; the prior bank G carried. Admission-free:
reals. Own conditions: ‖𝖇‖²>0 and 𝔡_i=(1−β)‖𝖇‖²+β𝔟_i ≠ 0. Supplied step: none. Conclusion: the full
row from the carried row G_i, e^{−μβ𝔟_it}𝖰G_i+e^{−μ𝔡_it}𝖯G_i+(1−e^{−μ𝔡_it})𝔨_i𝖇, solves II's held
row equation and is its only solution from G_i (CT1's formula with the bank carried); and an
initially zero return edge W_jh of a component row G_j is
𝔟_h{𝔨_j(1−e^{−μ𝔡_jt})+𝔭_j(e^{−μ𝔡_jt}−e^{−μβ𝔟_jt})} with 𝔭_j=G_j^T𝖇/‖𝖇‖²: positive old prediction
lowers it below the zero-row answer. -/
@[clause "10.18" 6]
theorem result_10_18_clause_6 {K : ℕ} (μ β U bi : ℝ) (b w0 : Fin K → ℝ)
    (hA : 0 < ∑ l, b l ^ 2) (hd : (1 - β) * ∑ l, b l ^ 2 + β * bi ≠ 0) :
    (∀ t, HasDerivAt (coholdRow μ β U bi b w0)
      (coholdLoss μ β bi b (coholdRow μ β U bi b w0 t) + coholdSource μ β U bi b) t) ∧
    coholdRow μ β U bi b w0 0 = w0 ∧
    (∀ w : ℝ → Fin K → ℝ, (∀ t, HasDerivAt w (coholdLoss μ β bi b (w t) +
      coholdSource μ β U bi b) t) → w 0 = w0 → w = coholdRow μ β U bi b w0) ∧
    (∀ (hh : Fin K) (t : ℝ), w0 hh = 0 →
      coholdRow μ β U bi b w0 t hh = b hh *
        (((1 - β) * U + β * bi) / ((1 - β) * ∑ l, b l ^ 2 + β * bi) *
            (1 - Real.exp (-(μ * ((1 - β) * ∑ l, b l ^ 2 + β * bi) * t))) +
          (∑ l, b l * w0 l) / (∑ l, b l ^ 2) *
            (Real.exp (-(μ * ((1 - β) * ∑ l, b l ^ 2 + β * bi) * t)) -
              Real.exp (-(μ * β * bi * t))))) :=
  ⟨fun t ↦ coholdRow_hasDerivAt μ β U bi b w0 t hA hd, coholdRow_zero μ β U bi b w0,
    fun w hw h0 ↦ coholdRow_unique μ β U bi b w0 hA hd w hw h0,
    fun hh t h0 ↦ by simp only [coholdRow, h0]; ring⟩

/-- 10.18 clause 7 ((AB1.6)–(AB1.7)); ORDER O28. Held in the coholding corner (as clause 6).
Admission-free: reals. Own conditions: for (AB1.6) a required edge with zero entry and zero parallel
projection, so its row from zero is W^∞(1−e^{−μ𝔡ℓn}) after n doses, and a level 0 ≤ l+ε_W<W^∞; for
(AB1.7) β>0, 𝔟_i>0 with 𝔡_i ≥ β𝔟_i, μ ≥ 0, a carried row and t ≥ 0. Supplied step: none. Conclusion:
the edge reaches l+ε_W exactly from ⌈log(W^∞/(W^∞−l−ε_W))/(μ𝔡ℓ)⌉ doses (the joint count is the
maximum over the required edges); every entry of the carried row is within Γ_i e^{−μβ𝔟_it} of its
limit, Γ_i=|𝖰G_i|+|𝖯G_i−𝔨_i𝖇| coordinatewise, so ⌈log₊(Γ_i/ε)/(μβ𝔟_iℓ)⌉ doses suffice, a sufficient
count, not the least; over the required edges 𝔈, every edge reaches its level exactly from
𝔫_edge=max_{(i,j)∈𝔈}⌈log(W^∞_ij/(W^∞_ij−l_ij−ε_W))/(μ𝔡_iℓ)⌉ doses (AB1.6, the first joint threshold
count); and over the required receivers R, from 𝔫_cert=max_{i∈R}⌈log₊(Γ_i/ε_i^W)/(μβ𝔟_iℓ)⌉ doses
every entry of every required receiver's carried row (at time nℓ) is within ε_i^W of its limit
(AB1.7, the carried-bank sufficient count). -/
@[clause "10.18" 7]
theorem result_10_18_clause_7 :
    (∀ μ d ℓ Winf L : ℝ, 0 < μ → 0 < d → 0 < ℓ → 0 ≤ L → L < Winf → ∀ k : ℕ,
      (L ≤ Winf * (1 - Real.exp (-(μ * d * ℓ * k))) ↔
        ⌈Real.log (Winf / (Winf - L)) / (μ * d * ℓ)⌉₊ ≤ k)) ∧
    (∀ {K : ℕ} (μ β U bi : ℝ) (b w0 : Fin K → ℝ) (t : ℝ) (j : Fin K), 0 < ∑ l, b l ^ 2 →
      0 ≤ μ → 0 ≤ t → 0 ≤ β * bi → β * bi ≤ (1 - β) * ∑ l, b l ^ 2 + β * bi →
      |coholdRow μ β U bi b w0 t j -
          ((1 - β) * U + β * bi) / ((1 - β) * ∑ l, b l ^ 2 + β * bi) * b j| ≤
        Real.exp (-(μ * β * bi * t)) *
          (|w0 j - (∑ l, b l * w0 l) / (∑ l, b l ^ 2) * b j| +
            |(∑ l, b l * w0 l) / (∑ l, b l ^ 2) * b j -
              ((1 - β) * U + β * bi) / ((1 - β) * ∑ l, b l ^ 2 + β * bi) * b j|)) ∧
    (∀ {Γ ε c : ℝ}, 0 ≤ Γ → 0 < ε → 0 < c → ∀ k : ℕ,
      ⌈max 0 (Real.log (Γ / ε)) / c⌉₊ ≤ k → Γ * Real.exp (-(c * k)) ≤ ε) ∧
    (∀ {ε : Type} (Ed : Finset ε) (Winf L c : ε → ℝ), (∀ e ∈ Ed, 0 < c e) → (∀ e ∈ Ed, 0 ≤ L e) →
      (∀ e ∈ Ed, L e < Winf e) → ∀ n : ℕ,
      (∀ e ∈ Ed, L e ≤ Winf e * (1 - Real.exp (-(c e * n)))) ↔
        Ed.sup (fun e ↦ ⌈Real.log (Winf e / (Winf e - L e)) / c e⌉₊) ≤ n) ∧
    (∀ {ρ : Type} {K : ℕ} (R : Finset ρ) (μ β ℓ : ℝ) (U bi : ρ → ℝ) (b w0 : ρ → Fin K → ℝ)
      (Γ ε : ρ → ℝ), 0 < μ → 0 < β → 0 < ℓ → (∀ i ∈ R, 0 < ∑ l, b i l ^ 2) →
      (∀ i ∈ R, 0 < bi i) → (∀ i ∈ R, β * bi i ≤ (1 - β) * ∑ l, b i l ^ 2 + β * bi i) →
      (∀ i ∈ R, 0 < ε i) → (∀ i ∈ R, 0 ≤ Γ i) →
      (∀ i ∈ R, ∀ j, |w0 i j - (∑ l, b i l * w0 i l) / (∑ l, b i l ^ 2) * b i j| +
          |(∑ l, b i l * w0 i l) / (∑ l, b i l ^ 2) * b i j -
            ((1 - β) * U i + β * bi i) / ((1 - β) * ∑ l, b i l ^ 2 + β * bi i) * b i j| ≤ Γ i) →
      ∀ n : ℕ, R.sup (fun i ↦ ⌈max 0 (Real.log (Γ i / ε i)) / (μ * β * bi i * ℓ)⌉₊) ≤ n →
      ∀ i ∈ R, ∀ j, |coholdRow μ β (U i) (bi i) (b i) (w0 i) (n * ℓ) j -
        ((1 - β) * U i + β * bi i) / ((1 - β) * ∑ l, b i l ^ 2 + β * bi i) * b i j| ≤ ε i) := by
  have hrowb : ∀ {K : ℕ} (μ β U bi : ℝ) (b w0 : Fin K → ℝ) (t : ℝ) (j : Fin K),
      0 < ∑ l, b l ^ 2 → 0 ≤ μ → 0 ≤ t → 0 ≤ β * bi →
      β * bi ≤ (1 - β) * ∑ l, b l ^ 2 + β * bi →
      |coholdRow μ β U bi b w0 t j -
          ((1 - β) * U + β * bi) / ((1 - β) * ∑ l, b l ^ 2 + β * bi) * b j| ≤
        Real.exp (-(μ * β * bi * t)) *
          (|w0 j - (∑ l, b l * w0 l) / (∑ l, b l ^ 2) * b j| +
            |(∑ l, b l * w0 l) / (∑ l, b l ^ 2) * b j -
              ((1 - β) * U + β * bi) / ((1 - β) * ∑ l, b l ^ 2 + β * bi) * b j|) := by
    intro K μ β U bi b w0 t j hA hμ ht hβb hdd
    set A2 := ∑ l, b l ^ 2
    set d := (1 - β) * A2 + β * bi
    set k := ((1 - β) * U + β * bi) / d
    set p := (∑ l, b l * w0 l) / A2
    have hrow : coholdRow μ β U bi b w0 t j - k * b j =
        Real.exp (-(μ * β * bi * t)) * (w0 j - p * b j) +
          Real.exp (-(μ * d * t)) * (p * b j - k * b j) := by
      simp only [coholdRow]; ring
    rw [hrow]
    have he : Real.exp (-(μ * d * t)) ≤ Real.exp (-(μ * β * bi * t)) := by
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdd hμ) ht
      nlinarith
    calc |Real.exp (-(μ * β * bi * t)) * (w0 j - p * b j) +
          Real.exp (-(μ * d * t)) * (p * b j - k * b j)|
        ≤ Real.exp (-(μ * β * bi * t)) * |w0 j - p * b j| +
            Real.exp (-(μ * d * t)) * |p * b j - k * b j| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp (-(μ * β * bi * t)) * |w0 j - p * b j| +
            Real.exp (-(μ * β * bi * t)) * |p * b j - k * b j| := by
          gcongr
      _ = _ := by ring
  refine ⟨fun μ d ℓ Winf L hμ hd hℓ hL0 hL k ↦ ?_, hrowb,
    fun hΓ hε hc k hk ↦ certified_count hΓ hε hc k hk,
    fun Ed Winf L c hc hL0 hL n ↦ edge_joint_count Ed Winf L c hc hL0 hL n,
    fun R μ β ℓ U bi b w0 Γ ε hμ hβ hℓ hA hbi hdd hε hΓ0 hΓ n hn i hi j ↦ ?_⟩
  · have := link_level_count (mul_pos (mul_pos hμ hd) hℓ) hL0 hL k
    rwa [show μ * d * ℓ * (k : ℝ) = μ * d * ℓ * k from rfl] at this
  · have hc : ∀ i ∈ R, 0 < μ * β * bi i * ℓ := fun i hi ↦ by have := hbi i hi; positivity
    have hcert := receiver_joint_count R Γ ε (fun i ↦ μ * β * bi i * ℓ) hΓ0 hε hc n hn i hi
    have hb := hrowb μ β (U i) (bi i) (b i) (w0 i) (n * ℓ) j (hA i hi) hμ.le (by positivity)
      (by have := hbi i hi; positivity) (hdd i hi)
    have he : Real.exp (-(μ * β * bi i * (n * ℓ))) = Real.exp (-(μ * β * bi i * ℓ * n)) := by
      ring_nf
    rw [he] at hb
    calc _ ≤ _ := hb
      _ ≤ Real.exp (-(μ * β * bi i * ℓ * n)) * Γ i :=
          mul_le_mul_of_nonneg_left (hΓ i hi j) (Real.exp_pos _).le
      _ = Γ i * Real.exp (-(μ * β * bi i * ℓ * n)) := mul_comm _ _
      _ ≤ ε i := hcert

/-- 10.18 clause 8 ((AB1.8)); ORDER O28. Held in the coholding corner. Admission-free: reals. Own
conditions: the two arms' preparatory presentations, presentations per dose and dose counts; for the
ordering equal row rates and dose lengths and abstract ratios at least the concrete ones. Supplied
step: none. Conclusion: the certified budgets differ by K_pre^a−K_pre^c+d_an^a−d_cn^c (a curriculum
budget, not a measured average); under matched final acquisition an extra nonoverlapping preparatory
history adds its whole cost; and with equal rates and lengths, Γ^a/ε^a ≥ Γ^c/ε^c gives 𝔫_cert^a ≥
𝔫_cert^c. -/
@[clause "10.18" 8]
theorem result_10_18_clause_8 :
    (∀ Ka Kc da dc na nc : ℝ,
      (Ka + da * na) - (Kc + dc * nc) = Ka - Kc + da * na - dc * nc) ∧
    (∀ Ka Kc d nn : ℝ, (Ka + d * nn) - (Kc + d * nn) = Ka - Kc) ∧
    (∀ {ra rc c : ℝ}, 0 < rc → rc ≤ ra → 0 < c →
      ⌈max 0 (Real.log rc) / c⌉₊ ≤ ⌈max 0 (Real.log ra) / c⌉₊) := by
  refine ⟨fun Ka Kc da dc na nc ↦ by ring, fun Ka Kc d nn ↦ by ring, fun hrc hle hc ↦ ?_⟩
  apply Nat.ceil_mono
  apply div_le_div_of_nonneg_right _ hc.le
  exact max_le_max le_rfl (Real.log_le_log hrc hle)

/-- 10.18 clause 9 ((AB1.9) and its evaluated counts); ORDER O28. Held in the coholding corner with
zero candidate drive, seed, useful sender, gain and dose fixed. Admission-free: reals. Own
conditions: 𝔄=β𝔟_h𝔟_j>0, μ>0, a level 0<L<𝔄/d. Supplied step: none. Conclusion: the incoming link
𝔄/d(1−e^{−μdt}) reaches L at t_L(d)=log(𝔄/(𝔄−Ld))/(μd), with dt_L/dd=(z/(1−z)+log(1−z))/(μd²)>0,
z=Ld/𝔄: more co-active material lowers the attainable link and delays the level; and the check
(β=1/2, μ=ℓ=1, contents at 1/4, L=1/10): three co-active contents give d=7/32, W^∞=1/7 and first
count 6, a fourth gives d=1/4, W^∞=1/8 and count 7. -/
@[clause "10.18" 9]
theorem result_10_18_clause_9 :
    (∀ {A Lv μ d : ℝ}, 0 < A → 0 < Lv → 0 < μ → 0 < d → Lv * d < A →
      A / d * (1 - Real.exp (-(μ * d * (Real.log (A / (A - Lv * d)) / (μ * d))))) = Lv ∧
      HasDerivAt (fun d' ↦ Real.log (A / (A - Lv * d')) / (μ * d'))
        ((Lv * d / A / (1 - Lv * d / A) + Real.log (1 - Lv * d / A)) / (μ * d ^ 2)) d ∧
      0 < (Lv * d / A / (1 - Lv * d / A) + Real.log (1 - Lv * d / A)) / (μ * d ^ 2)) ∧
    ((1 - 1 / 2 : ℝ) * (3 * (1 / 4) ^ 2) + 1 / 2 * (1 / 4) = 7 / 32 ∧
      (1 / 4 : ℝ) * ((1 / 2 * (1 / 4)) / (7 / 32)) = 1 / 7 ∧
      ⌈Real.log ((1 / 7) / (1 / 7 - 1 / 10)) / (7 / 32)⌉₊ = 6) ∧
    ((1 - 1 / 2 : ℝ) * (4 * (1 / 4) ^ 2) + 1 / 2 * (1 / 4) = 1 / 4 ∧
      (1 / 4 : ℝ) * ((1 / 2 * (1 / 4)) / (1 / 4)) = 1 / 8 ∧
      ⌈Real.log ((1 / 8) / (1 / 8 - 1 / 10)) / (1 / 4)⌉₊ = 7) := by
  refine ⟨fun hA hL hμ hd hLd ↦ link_delay hA hL hμ hd hLd, ⟨by norm_num, by norm_num, ?_⟩,
    ⟨by norm_num, by norm_num, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := log_ten_thirds_bounds
    rw [show (1 / 7 : ℝ) / (1 / 7 - 1 / 10) = 10 / 3 by norm_num, Nat.ceil_eq_iff (by norm_num)]
    constructor
    · rw [lt_div_iff₀ (by norm_num)]; push_cast; linarith
    · rw [div_le_iff₀ (by norm_num)]; push_cast; linarith
  · obtain ⟨h1, h2⟩ := log_five_bounds
    rw [show (1 / 8 : ℝ) / (1 / 8 - 1 / 10) = 5 by norm_num, Nat.ceil_eq_iff (by norm_num)]
    constructor
    · rw [lt_div_iff₀ (by norm_num)]; push_cast; linarith
    · rw [div_le_iff₀ (by norm_num)]; push_cast; linarith

/-- 10.18 clause 10 ((AB1.10), the source bound and the product bill); ORDER O28. Held in the
held-activity overlap comparison only: one trace rate λ>0, c(r)=r, zero entering traces and
prescribed rectangular pulses of height b and length ℓ (reference activities, not actual paths of
I). Admission-free: reals. Own conditions: λ>0 (any pulse length ℓ and gap d); for the bill bounded
paths. Supplied step: none. Conclusion: during a pulse the first trace is b(1−e^{−λt}), solving D4
from zero, and after it r(ℓ)e^{−λ(t−ℓ)}, solving D4 at zero activity; joint presentation gives each
binding source ∫x_secondr_first=b²[ℓ−(1−e^{−λℓ})/λ]; separate presentation with gap d gives
∫x_secondr_first=(b²/λ)(1−e^{−λℓ})²e^{−λd} (its reverse source is zero, the second pulse's trace
being zero during the first's); a gain at least M₋ makes the binding source at least βM₋ times these
overlaps; and for activities and traces bounded by X each overlap's error is at most ∫(X|Δx|+X|Δr|).
In particular under separate presentation the reverse source ∫x_first r_second is zero: the second
pulse's trace solves D4 from zero at zero activity, so it is zero at every time before its pulse,
in particular throughout the first pulse; and a gain moving along the pulse and bounded below by
M₋ makes the gain-weighted binding source ∫βM(t)f(t)dt at least βM₋ times the overlap ∫f for any
nonnegative overlap integrand f (β ≥ 0), the joint and the forward separate overlaps included. -/
@[clause "10.18" 10]
theorem result_10_18_clause_10 {b ℓ lam d : ℝ} (hl : 0 < lam) :
    ReferenceEquation lam b (referenceActivity lam b 0) ∧ referenceActivity lam b 0 0 = 0 ∧
    ReferenceEquation lam 0 (referenceActivity lam 0 (referenceActivity lam b 0 ℓ)) ∧
    ∫ t in (0:ℝ)..ℓ, b * referenceActivity lam b 0 t =
      b ^ 2 * (ℓ - (1 - Real.exp (-(lam * ℓ))) / lam) ∧
    ∫ t in (ℓ + d)..(2 * ℓ + d), b * referenceActivity lam 0 (referenceActivity lam b 0 ℓ) (t - ℓ) =
      b ^ 2 / lam * (1 - Real.exp (-(lam * ℓ))) ^ 2 * Real.exp (-(lam * d)) ∧
    ReferenceEquation lam 0 (referenceActivity lam 0 0) ∧ (∀ t, referenceActivity lam 0 0 t = 0) ∧
    ∫ t in (0:ℝ)..ℓ, b * referenceActivity lam 0 0 t = 0 ∧
    (∀ (β Mm a c : ℝ) (M f : ℝ → ℝ), 0 ≤ β → a ≤ c → (∀ t ∈ Icc a c, 0 ≤ f t) →
      (∀ t ∈ Icc a c, Mm ≤ M t) → IntervalIntegrable f volume a c →
      IntervalIntegrable (fun t ↦ M t * f t) volume a c →
      β * Mm * ∫ t in a..c, f t ≤ ∫ t in a..c, β * M t * f t) ∧
    (∀ (X a c : ℝ) (x x' r r' : ℝ → ℝ), a ≤ c → (∀ t ∈ Icc a c, |x t| ≤ X ∧ |r' t| ≤ X) →
      IntervalIntegrable (fun t ↦ x t * r t - x' t * r' t) volume a c →
      IntervalIntegrable (fun t ↦ |x t - x' t|) volume a c →
      IntervalIntegrable (fun t ↦ |r t - r' t|) volume a c →
      |∫ t in a..c, (x t * r t - x' t * r' t)| ≤
        ∫ t in a..c, (X * |x t - x' t| + X * |r t - r' t|)) := by
  have hz : ∀ t, referenceActivity lam 0 0 t = 0 := fun t ↦ by simp [referenceActivity]
  refine ⟨referenceActivity_solves _ _ _, referenceActivity_zero _ _ _,
    referenceActivity_solves _ _ _, ?_, ?_, referenceActivity_solves _ _ _, hz,
    by simp [hz], fun β Mm a c M f hβ hac hf hM hfi hMf ↦ ?_,
    fun X a c x x' r r' hac hb h1 h2 h3 ↦ ?_⟩
  · have hD : ∀ t ∈ uIcc (0:ℝ) ℓ,
        HasDerivAt (fun t ↦ b ^ 2 * t + b ^ 2 * Real.exp (-(lam * t)) / lam)
        (b * referenceActivity lam b 0 t) t := by
      intro t _
      have h1 : HasDerivAt (fun t ↦ -(lam * t)) (-lam) t := by
        have hf : (fun t ↦ -(lam * t)) = fun t ↦ (-lam) * t := by funext t; ring
        rw [hf]; simpa using (hasDerivAt_id t).const_mul (-lam)
      have := ((hasDerivAt_id t).const_mul (b ^ 2)).fun_add
        ((h1.exp.const_mul (b ^ 2)).div_const lam)
      refine this.congr_deriv ?_
      simp only [referenceActivity]
      field_simp
      ring_nf
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD
      (Continuous.intervalIntegrable (by unfold referenceActivity; fun_prop) _ _)]
    simp only [mul_zero, neg_zero, Real.exp_zero]
    field_simp
    ring
  · have hrl : referenceActivity lam b 0 ℓ = b * (1 - Real.exp (-(lam * ℓ))) := by
      simp only [referenceActivity]; ring_nf
    have hD : ∀ t ∈ uIcc (ℓ + d) (2 * ℓ + d), HasDerivAt
        (fun t ↦ -(b * referenceActivity lam b 0 ℓ) * Real.exp (-(lam * (t - ℓ))) / lam)
        (b * referenceActivity lam 0 (referenceActivity lam b 0 ℓ) (t - ℓ)) t := by
      intro t _
      have h1 : HasDerivAt (fun t ↦ -(lam * (t - ℓ))) (-lam) t := by
        have hf : (fun t ↦ -(lam * (t - ℓ))) = fun t ↦ (-lam) * t + lam * ℓ := by funext t; ring
        rw [hf]; simpa using ((hasDerivAt_id t).const_mul (-lam)).add_const (lam * ℓ)
      have := (h1.exp.const_mul (-(b * referenceActivity lam b 0 ℓ))).div_const lam
      refine this.congr_deriv ?_
      simp only [referenceActivity]
      field_simp
      ring_nf
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD
      (Continuous.intervalIntegrable (by unfold referenceActivity; fun_prop) _ _), hrl]
    have e1 : Real.exp (-(lam * (2 * ℓ + d - ℓ))) =
        Real.exp (-(lam * ℓ)) * Real.exp (-(lam * d)) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-(lam * (ℓ + d - ℓ))) = Real.exp (-(lam * d)) := by ring_nf
    rw [e1, e2]
    field_simp
    ring
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hac (hfi.const_mul _)
      (by simpa only [mul_assoc] using hMf.const_mul β) fun t ht ↦ ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM t ht) hβ) (hf t ht)
  · have hint : IntervalIntegrable (fun t ↦ X * |x t - x' t| + X * |r t - r' t|) volume a c :=
      (h2.const_mul X).add (h3.const_mul X)
    calc |∫ t in a..c, (x t * r t - x' t * r' t)| ≤ ∫ t in a..c, |x t * r t - x' t * r' t| :=
          intervalIntegral.abs_integral_le_integral_abs hac
      _ ≤ ∫ t in a..c, (X * |x t - x' t| + X * |r t - r' t|) := by
          apply intervalIntegral.integral_mono_on hac h1.abs hint
          intro t ht
          obtain ⟨hx, hr⟩ := hb t ht
          have : x t * r t - x' t * r' t = x t * (r t - r' t) + r' t * (x t - x' t) := by ring
          rw [this]
          calc |x t * (r t - r' t) + r' t * (x t - x' t)| ≤
              |x t| * |r t - r' t| + |r' t| * |x t - x' t| := by
                refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
            _ ≤ X * |r t - r' t| + X * |x t - x' t| := by gcongr
            _ = X * |x t - x' t| + X * |r t - r' t| := by ring

/-- 10.18 clause 11 ((AB1.10), the trace error bound); ORDER O28. Every part moving: D4 is the
traces' own unreflected, noise-free equation along any activity path, actual or prescribed.
Admission-free: any two traces solving D4 at one rate λ>0 along two integrable activities on [0,T].
Own conditions: T ≥ 0, continuous traces. Supplied step: none. Conclusion: the traces' L¹ error is
at most the entering error over λ plus the activities' L¹ error, ∫_0^T|Δr| ≤ |Δr(0)|/λ+∫_0^T|Δx|:
the smooth-pulse bill's trace term. -/
@[clause "10.18" 11]
theorem result_10_18_clause_11 {lam T : ℝ} (hl : 0 < lam) (hT : 0 ≤ T) (x x' r r' : ℝ → ℝ)
    (hx : IntervalIntegrable x volume 0 T) (hx' : IntervalIntegrable x' volume 0 T)
    (hr : ContinuousOn r (Icc 0 T)) (hr' : ContinuousOn r' (Icc 0 T))
    (heq : ∀ t ∈ Icc 0 T, r t = r 0 + ∫ w in (0:ℝ)..t, lam * (x w - r w))
    (heq' : ∀ t ∈ Icc 0 T, r' t = r' 0 + ∫ w in (0:ℝ)..t, lam * (x' w - r' w)) :
    ∫ t in (0:ℝ)..T, |r t - r' t| ≤ |r 0 - r' 0| / lam + ∫ t in (0:ℝ)..T, |x t - x' t| :=
  trace_error_bound hl hT x x' r r' hx hx' hr hr' heq heq'

/-- 10.18 clause 13 (the language route); ORDER O28. Every part moving: identities of the complete
drift at any state. Admission: an admitted instance I. Own conditions: a heard label w, a sender j,
and a different blank receiver h with zero input and focus. Supplied step: none. Conclusion: the
label's own drive e_w enters each of its incoming brackets with coefficient (1−β)𝒞_j (so its write
gains M(1−β)𝒞_je_w), the rest of the bracket independent of it; and a different blank receiver's
drive is D(0,0,v_h)=0 whatever its value: hearing the word supplies drive only to its own receiver.
-/
@[clause "10.18" 13]
theorem result_10_18_clause_13 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (w j h : Fin N) (hu : u h = 0)
    (hq : q h = 0) :
    HasDerivAt (fun e ↦ currentGain I.drift u s * ((1 - I.β) * I.presence (mindTrace s j) *
        (e - ∑ l, mindRelation s w l * mindActivity s l) +
        I.β * mindActivity s w * (I.presence (mindTrace s j) - mindRelation s w j)))
      (currentGain I.drift u s * (1 - I.β) * I.presence (mindTrace s j))
      (I.drive (u w) (q w) (mindValue s w)) ∧
    I.drive (u h) (q h) (mindValue s h) = 0 := by
  refine ⟨(result_10_17_clause_5 A u q s w j).2.2.1, ?_⟩
  rw [hu, hq]; exact A.drive_zero _

/-- 10.18 clause 14 (part 7, the finite noisy learner); ORDER O28. Every part moving: CC9's
whole-state envelopes for acquisition and every diagnostic read. Admission-and-adapter: an
experiment on the mind's own noise and its run on the mind's own driver. Own conditions: as 10.17
clauses 20 and 21. Supplied step: none. Conclusion: the rectangular lower and upper margins of every
read from the transformed-input bounds; an aperture whose complete target stays at least α+Δ, with
the activity innovation within χ, gives x(t) ≥ (α+Δ)(1−e^{−νt})−2χ and reaches α from
ν⁻¹log((α+Δ)/(Δ−2χ)) when Δ>2χ; and a negative read holds under max(x_enter,𝒯⁺)+2χ<α. -/
@[clause "10.18" 14]
theorem result_10_18_clause_14 (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (i : Fin N) (z : Ω)
    {α Δ χ : ℝ} (hαΔ : 0 ≤ α + Δ) (hχ : 0 ≤ χ) :
    let S := E.own.data.toPhysicalNoiseData
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (Jl Jv Ju : ι → ℝ) (r : ι) (σ ϑ : ℝ),
      0 < ϑ → ϑ < 1 → (∀ d, Jl d ≤ Jv d) → (∀ d, Jv d ≤ Ju d) →
      (1 - ϑ) * Jl r - ϑ * (σ + ∑ d ∈ Finset.univ.erase r, Ju d) ≤
          (1 - ϑ) * Jv r - ϑ * (σ + ∑ d ∈ Finset.univ.erase r, Jv d) ∧
        (1 - ϑ) * Jv r - ϑ * (σ + ∑ d ∈ Finset.univ.erase r, Jv d) ≤
          (1 - ϑ) * Ju r - ϑ * (σ + ∑ d ∈ Finset.univ.erase r, Jl d)) ∧
    (∀ t : HorizonTime (H : ℝ),
      (∀ s : HorizonTime (H : ℝ), s ≤ t → α + Δ ≤ actualTarget S i z s) →
      (∀ s, s ≤ t → |actualScalarDriver S H i z s -
        actualScalarDriver S H i z ⟨0, le_rfl, H.coe_nonneg⟩| ≤ χ) →
      (α + Δ) * (1 - Real.exp (-S.data.activity.ν * t)) - 2 * χ ≤ actualScalarPath S H i z t) ∧
    (∀ t : ℝ, 0 < Δ - 2 * χ → Real.log ((α + Δ) / (Δ - 2 * χ)) / S.data.activity.ν ≤ t →
      α ≤ (α + Δ) * (1 - Real.exp (-S.data.activity.ν * t)) - 2 * χ) ∧
    (∀ (Tp : ℝ), 0 ≤ Tp → ∀ t : HorizonTime (H : ℝ),
      (∀ s : HorizonTime (H : ℝ), s ≤ t → actualTarget S i z s ≤ Tp) →
      (∀ s, s ≤ t → |actualScalarDriver S H i z s -
        actualScalarDriver S H i z ⟨0, le_rfl, H.coe_nonneg⟩| ≤ χ) →
      max (mindActivity (S.start z).val i) Tp + 2 * χ < α → actualScalarPath S H i z t < α) := by
  obtain ⟨h1, h2, h3, -⟩ := result_10_17_clause_21 E H i z hαΔ hχ
  exact ⟨result_10_17_clause_20.1, h1, h2, h3⟩

/-! ### 10.19 -/

/-- 10.19 clause 1 (the acquisition contrast); ORDER O28. Every part moving: AB1's moving write and
read certificates in each arm. Admission-free: the counts and any probability space. Own conditions:
for each arm the certified lower and upper battery indicators s ⇒ a ⇒ t (part 7's prefix counts on
its event), a deadline K; two certified events. Supplied step: none. Conclusion: if the comparison
arm's certified count is at most K, its battery passes by K; if the separate arm's upper count is
K+1, its battery fails every index through K; and the two events hold together with chance at least
1−(ε_compare+ε_separate), whatever their coupling. -/
theorem result_10_19_clause_1 :
    (∀ (sc ac ss as ts : ℕ → Prop) [DecidablePred sc] [DecidablePred ac] [DecidablePred ss]
      [DecidablePred as] [DecidablePred ts] (K : ℕ), (∀ k, sc k → ac k) →
      (∀ k, ss k → as k) → (∀ k, as k → ts k) → prefixCount sc K ≤ K →
      prefixCount ts K = K + 1 → (∃ k ≤ K, ac k) ∧ (∀ k ≤ K, ¬ as k)) ∧
    (∀ {Ω' : Type} [MeasurableSpace Ω'] (μ : Measure Ω') [IsProbabilityMeasure μ]
      (Gc Gs : Set Ω'), MeasurableSet Gc → MeasurableSet Gs →
      1 - (μ.real Gcᶜ + μ.real Gsᶜ) ≤ μ.real (Gc ∩ Gs)) := by
  refine ⟨fun sc ac ss as ts _ _ _ _ _ K hsa hsa' hat hc hs ↦ ⟨?_, ?_⟩,
    fun μ _ Gc Gs hc hs ↦ ?_⟩
  · have h := prefixCount_anti sc ac K hsa
    by_contra hno
    push Not at hno
    have := (prefixCount_spec ac K).1.2 (fun k hk h' ↦ hno k hk h')
    omega
  · have h1 := prefixCount_anti as ts K hat
    have hle : prefixCount as K ≤ K + 1 := by
      rw [prefixCount_eq_card]
      exact (Finset.card_filter_le _ _).trans (by simp)
    have : prefixCount as K = K + 1 := by omega
    exact (prefixCount_spec as K).1.1 this
  · have hc' : (Gc ∩ Gs)ᶜ = Gcᶜ ∪ Gsᶜ := Set.compl_inter _ _
    have h1 : μ.real (Gc ∩ Gs) = 1 - μ.real (Gc ∩ Gs)ᶜ := by
      rw [probReal_compl_eq_one_sub (hc.inter hs)]; ring
    rw [h1, hc']
    have := measureReal_union_le (μ := μ) Gcᶜ Gsᶜ
    linarith

/-- 10.19 clause 3 (the output activity bounds); ORDER O28. Every part moving: the strategy output's
target contains the learned component-to-report links, every rival charge and the value-dependent
drive; the run is the mind's own. Admission-and-adapter: an experiment on the mind's own noise and
its run on the mind's own driver. Own conditions: a strategy output o, an aperture, a draw whose
actual target stays at least 𝒯̲_o (or at most 𝒯⁺) with the activity innovation within χ. Supplied
step: none. Conclusion: x_o(t) ≥ e^{−νt}x_o(0)+(1−e^{−νt})𝒯̲_o−2χ, and the carried cap x_o(t) ≤
max(x_o^enter,𝒯⁺)+2χ: the report test is computed by the learned routes and I, without a decoder of
an unobserved concept. -/
theorem result_10_19_clause_3 (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (o : Fin N) (z : Ω)
    {Tl Tp χ : ℝ} (hTl : 0 ≤ Tl) (hTp : 0 ≤ Tp) (hχ : 0 ≤ χ) (t : HorizonTime (H : ℝ))
    (hw : ∀ s, s ≤ t → |actualScalarDriver E.own.data.toPhysicalNoiseData H o z s -
      actualScalarDriver E.own.data.toPhysicalNoiseData H o z ⟨0, le_rfl, H.coe_nonneg⟩| ≤ χ) :
    let S := E.own.data.toPhysicalNoiseData
    ((∀ s : HorizonTime (H : ℝ), s ≤ t → Tl ≤ actualTarget S o z s) →
      Real.exp (-S.data.activity.ν * t) * mindActivity (S.start z).val o +
        Tl * (1 - Real.exp (-S.data.activity.ν * t)) - 2 * χ ≤ actualScalarPath S H o z t) ∧
    ((∀ s : HorizonTime (H : ℝ), s ≤ t → actualTarget S o z s ≤ Tp) →
      actualScalarPath S H o z t ≤ max (mindActivity (S.start z).val o) Tp + 2 * χ) := by
  intro S
  exact ⟨fun h ↦ activity_lower_comparison S H o z hTl hχ t h hw,
    fun h ↦ activity_upper_comparison S H o z hTp hχ t h hw⟩

/-- 10.19 clause 4 (the conditional transfer probabilities); ORDER O30. Every part moving: each
arm's run on the mind's own noise, its native output race by V, every write and native mode moving.
Admission-and-adapter: two learning applications on the mind's own noise (the comparison arm and
the separate arm; the truncation containing each corridor, ε_u=0). Own conditions: the strategy
outputs O_strategy (coded by the task), a scoring deadline H_test within both horizons; the common
preparation set of each arm, of positive chance, on which the arm's uniform full-run failure
allowance is ε_compare, ε_separate (the chance that the preparation's draw is off the arm's corridor
event is at most ε times the preparation's chance); and AB2.1's native-output margins on every draw
of each corridor event: in the comparison arm, at a time t_* ≤ H_test some output's lower score
O^−(t_*)−E is at least the action threshold ω, every non-strategy output's upper score O^++E stays
below ω from the slot's earliest release time to t_*, and the slot releases by t_*; in the separate
arm every strategy output's upper score O^++E stays below ω on [0,H_test]. Transfer is a native
strategy act (an act of V labelled in O_strategy) at a time at most H_test. Supplied step: none.
Conclusion: on each corridor event the run is the mind's own (almost surely); in the comparison arm
V emits a strategy by t_*, so the corridor event lies in transfer; in the separate arm V emits no
strategy by H_test, so the corridor event lies outside transfer; hence (AB1.1) and (AB2.1) give
Pr(transfer | compare, prep) ≥ 1−ε_compare and Pr(transfer | separate, prep) ≤ ε_separate, and
subtracting, the conditional advantage is at least 1−ε_compare−ε_separate, positive when their sum
is less than one. -/
theorem result_10_19_clause_4 (Sc Ss : StateLearning Ω N n T Λ J) (hC : Sc.Contained)
    (hCs : Ss.Contained) (hεu : Sc.control.εu = 0) (hεus : Ss.control.εu = 0)
    (Os : Fin N → Prop) {Ht : ℝ} (hHc : Ht ≤ Sc.horizon) (hHs : Ht ≤ Ss.horizon)
    (Prc Prs : Set Ω) {εc εs : ℝ} (hPc : 0 < Sc.run.data.μ.real Prc)
    (hPs : 0 < Ss.run.data.μ.real Prs)
    (hfc : Sc.run.data.μ.real (Prc \ Sc.run.good) ≤ εc * Sc.run.data.μ.real Prc)
    (hfs : Ss.run.data.μ.real (Prs \ Ss.run.good) ≤ εs * Ss.run.data.μ.real Prs)
    (compare : ∀ z ∈ Sc.run.good, ∃ (k : ℕ) (o : Fin N) (phase ts : ℝ), 0 ≤ phase ∧ ts ≤ Ht ∧
      Sc.run.data.reads.outputs o = true ∧
      Sc.run.data.reads.actionBar ≤ Sc.run.score z o ts - Sc.run.error ∧
      (∀ j, Sc.run.data.reads.outputs j = true → ¬ Os j → ∀ t ∈ Icc phase ts,
        Sc.run.score z j t + Sc.run.error < Sc.run.data.reads.actionBar) ∧
      phase ≤ (Sc.run.schedule z).release k ∧ (Sc.run.schedule z).release k ≤ ts)
    (separate : ∀ z ∈ Ss.run.good, ∀ o, Ss.run.data.reads.outputs o = true → Os o →
      ∀ t ∈ Icc 0 Ht, Ss.run.score z o t + Ss.run.error < Ss.run.data.reads.actionBar) :
    let Tc := {z | ∃ k t j, ((Sc.run.schedule z).search k).event = some (t, j) ∧ t ≤ Ht ∧ Os j}
    let Ts := {z | ∃ k t j, ((Ss.run.schedule z).search k).event = some (t, j) ∧ t ≤ Ht ∧ Os j}
    (∀ᵐ z ∂Sc.run.data.μ, z ∈ Sc.run.good → Sc.experiment.OnOwnNoise z Sc.horizon) ∧
    (∀ᵐ z ∂Ss.run.data.μ, z ∈ Ss.run.good → Ss.experiment.OnOwnNoise z Ss.horizon) ∧
    Sc.run.good ⊆ Tc ∧ Ss.run.good ⊆ Tsᶜ ∧
    1 - εc ≤ Sc.run.data.μ.real (Tc ∩ Prc) / Sc.run.data.μ.real Prc ∧
    Ss.run.data.μ.real (Ts ∩ Prs) / Ss.run.data.μ.real Prs ≤ εs ∧
    1 - εc - εs ≤ Sc.run.data.μ.real (Tc ∩ Prc) / Sc.run.data.μ.real Prc -
      Ss.run.data.μ.real (Ts ∩ Prs) / Ss.run.data.μ.real Prs ∧
    (εc + εs < 1 → 0 < Sc.run.data.μ.real (Tc ∩ Prc) / Sc.run.data.μ.real Prc -
      Ss.run.data.μ.real (Ts ∩ Prs) / Ss.run.data.μ.real Prs) := by
  intro Tc Ts
  obtain ⟨-, -, hownc, -⟩ := Sc.own_tube hC hεu
  obtain ⟨-, -, howns, -⟩ := Ss.own_tube hCs hεus
  have hgc : Sc.run.good ⊆ Tc := fun z hz ↦ by
    obtain ⟨k, o, phase, ts, hphase, htsH, hout, hwin, hbefore, hrel1, hrel2⟩ := compare z hz
    obtain ⟨t, j, he, htt, hj⟩ := learningRun_strategy_act Sc.run z hz k Os hphase
      (htsH.trans hHc) hout hwin hbefore ⟨hrel1, hrel2⟩
    exact ⟨k, t, j, he, htt.trans htsH, hj⟩
  have hgs : Ss.run.good ⊆ Tsᶜ := fun z hz ⟨k, t, j, he, htt, hj⟩ ↦
    learningRun_no_strategy_act Ss.run z hz Os hHs (separate z hz) k t j he htt hj
  have hmc := (learningRun_good_spec Sc.run).1
  have hc : (1 - εc) * Sc.run.data.μ.real Prc ≤ Sc.run.data.μ.real (Tc ∩ Prc) := by
    have hsplit := measureReal_inter_add_sdiff (μ := Sc.run.data.μ) (s := Prc) hmc
    have hmono : Sc.run.data.μ.real (Prc ∩ Sc.run.good) ≤ Sc.run.data.μ.real (Tc ∩ Prc) :=
      measureReal_mono fun z ⟨hp, hg⟩ ↦ ⟨hgc hg, hp⟩
    nlinarith
  have hs : Ss.run.data.μ.real (Ts ∩ Prs) ≤ εs * Ss.run.data.μ.real Prs := by
    have : Ss.run.data.μ.real (Ts ∩ Prs) ≤ Ss.run.data.μ.real (Prs \ Ss.run.good) :=
      measureReal_mono fun z ⟨ht, hp⟩ ↦ ⟨hp, fun hg ↦ hgs hg ht⟩
    linarith
  have hrc : 1 - εc ≤ Sc.run.data.μ.real (Tc ∩ Prc) / Sc.run.data.μ.real Prc := by
    rw [le_div_iff₀ hPc]; linarith
  have hrs : Ss.run.data.μ.real (Ts ∩ Prs) / Ss.run.data.μ.real Prs ≤ εs := by
    rw [div_le_iff₀ hPs]; linarith
  exact ⟨hownc, howns, hgc, hgs, hrc, hrs, by linarith, fun h ↦ by linarith⟩

/-- 10.19 clause 5 ((AB2.2)); ORDER O28. Every part moving. Admission-free: any two probability laws
of the two arms on one space of participants. Own conditions: a measurable preparation set of chance
p under the separate arm (the same preparation distribution in both), transfer on it at least
(1−ε_compare)p after comparison and at most ε_separate·p after separate study. Supplied step: none.
Conclusion: the population difference is at least p(1−ε_compare−ε_separate)−(1−p) (outside the set
the difference is at least −1); an unconditional positive direction needs this bound positive. -/
theorem result_10_19_clause_5 {Ω' : Type*} [MeasurableSpace Ω'] (μc μs : Measure Ω')
    [IsProbabilityMeasure μc] [IsProbabilityMeasure μs] {Prep Tr : Set Ω'}
    (hPrep : MeasurableSet Prep) {p εc εs : ℝ} (hps : μs.real Prep = p)
    (hc : (1 - εc) * p ≤ μc.real (Tr ∩ Prep)) (hs : μs.real (Tr ∩ Prep) ≤ εs * p) :
    p * (1 - εc - εs) - (1 - p) ≤ μc.real Tr - μs.real Tr :=
  population_bound μc μs hPrep hps hc hs

end
end MindFormal


namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- 10.19 clause 2, (AB2.1); ORDER L40. P: the two StateLearning applications and the
independently coded strategy set Os. E: hC/hCs contain the complete moving corridors;
hεu/hεus certify the declared input branches. E: Ht is within both horizons; compare
and separate are exactly the reference lower/upper output margins. P: comparison
times ts; E: their nonnegativity and deadline bounds hts₀ and hts. The initial native
release is derived from the empty entering record,
and neither a native act nor a dominant strategy winner is supplied.
The first conjuncts identify the learning runs with their own state-dependent noise.
On each good draw comparison emits some strategy by ts (possibly a different one
from the qualifying output); the separate run emits no strategy through Ht at any
native slot. All strategy outputs may compete; only nonstrategy rivals are excluded.
Every write, value coordinate, focus mode and action-dependent return is retained.
No worked compatible case is supplied by this conditional theorem. -/
theorem result_10_19_clause_2 (Sc Ss : StateLearning Ω N n T Λ J)
    (hC : Sc.Contained) (hCs : Ss.Contained)
    (hεu : Sc.control.εu = 0) (hεus : Ss.control.εu = 0)
    (Os : Fin N → Prop) {Ht : ℝ} (hHc : Ht ≤ Sc.horizon) (hHs : Ht ≤ Ss.horizon)
    (ts : Ω → ℝ) (hts₀ : ∀ z ∈ Sc.run.good, 0 ≤ ts z)
    (hts : ∀ z ∈ Sc.run.good, ts z ≤ Ht)
    (compare : ∀ z ∈ Sc.run.good, ∃ (o : Fin N),
      Os o ∧ Sc.run.data.reads.outputs o = true ∧
      Sc.run.data.reads.actionBar ≤ Sc.run.score z o (ts z) - Sc.run.error ∧
      (∀ j, Sc.run.data.reads.outputs j = true → ¬ Os j → ∀ t ∈ Icc 0 (ts z),
        Sc.run.score z j t + Sc.run.error < Sc.run.data.reads.actionBar))
    (separate : ∀ z ∈ Ss.run.good, ∀ o, Ss.run.data.reads.outputs o = true → Os o →
      ∀ t ∈ Icc 0 Ht, Ss.run.score z o t + Ss.run.error < Ss.run.data.reads.actionBar) :
    (∀ᵐ z ∂Sc.run.data.μ, z ∈ Sc.run.good → Sc.experiment.OnOwnNoise z Sc.horizon) ∧
    (∀ᵐ z ∂Ss.run.data.μ, z ∈ Ss.run.good → Ss.experiment.OnOwnNoise z Ss.horizon) ∧
    (∀ z ∈ Sc.run.good, ∃ t j,
      ((Sc.run.schedule z).search 0).event = some (t,j) ∧ t ≤ ts z ∧ Os j) ∧
    (∀ z ∈ Ss.run.good, ∀ k t j,
      ((Ss.run.schedule z).search k).event = some (t,j) → t ≤ Ht → ¬ Os j) := by
  obtain ⟨_, _, hc, _⟩ := Sc.own_tube hC hεu
  obtain ⟨_, _, hs, _⟩ := Ss.own_tube hCs hεus
  refine ⟨hc, hs, ?_, ?_⟩
  · intro z hz
    obtain ⟨o,_,ho,hqual,hbefore⟩ := compare z hz
    have hrel : (0 : ℝ) ≤ (Sc.run.schedule z).release 0 ∧
        (Sc.run.schedule z).release 0 ≤ ts z := by
      rw [(Sc.run.schedule z).initial_release]
      exact ⟨le_rfl,hts₀ z hz⟩
    obtain ⟨t,j,he,htt,hj⟩ := learningRun_strategy_act Sc.run z hz 0 Os le_rfl
      ((hts z hz).trans hHc) ho hqual hbefore hrel
    exact ⟨t,j,he,htt,hj⟩
  · intro z hz
    exact learningRun_no_strategy_act Ss.run z hz Os hHs (separate z hz)

end
end MindFormal


namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
open Concepts

/-- 10.25 clause 2; ORDER L40b. P: the three separately word-primed StateLearning applications C,
YES outputs, picture onsets and latency endpoints. E: contained and input retain the full
moving corridor and input branches; w gives the reference output-score margins through the
priming and picture response, initial places their phase before the derived initial release. E:
hl, hlh, hhH order the picture-relative windows, finite bounds failure below one, integrable
and tail are the separately justified correct-response tail conditions of IL2.3. E: super and
sub are the strict tail-inclusive endpoint separations. The native first YES and correctness
event are derived, not premises. The actual mean is conditioned on a correct YES after picture
onset, and basic is faster than both other levels. No reference is called the actual mean, and
no gain, value, attention or action is held. -/
@[clause "10.25" 2]
theorem result_10_25_clause_2 (C : Fin 3 → StateLearning Ω N n T Λ J)
    (contained : ∀ i,(C i).Contained) (input : ∀ i,(C i).control.εu=0)
    (yes : Fin 3 → Fin N) (picture l h H b : Fin 3 → ℝ)
    (hl : ∀ i,0≤l i) (hlh : ∀ i,l i≤h i) (hhH : ∀ i,h i≤H i)
    (w : ∀ i,∀ z ∈ (C i).run.good,
      LearningWindowMargins (C i).run z (yes i) (picture i+l i) (picture i+h i))
    (initial : ∀ i z (hz : z∈(C i).run.good),(w i z hz).phase≤0)
    (finite : ∀ i,(C i).control.failure<1)
    (integrable : ∀ i,IntegrableOn (verificationTime (C i).experiment (picture i))
      (correctVerification (C i).experiment (yes i) (picture i)) (C i).run.data.μ)
    (tail : ∀ i,(∫ z in {z | H i<verificationTime (C i).experiment (picture i) z ∧
        z∈correctVerification (C i).experiment (yes i) (picture i)},
      verificationTime (C i).experiment (picture i) z ∂(C i).run.data.μ)≤b i)
    (super : (h 1+H 1*(C 1).control.failure+b 1)/(1-(C 1).control.failure)<
      (1-(C 0).control.failure)*l 0)
    (sub : (h 1+H 1*(C 1).control.failure+b 1)/(1-(C 1).control.failure)<
      (1-(C 2).control.failure)*l 2) :
    let M := fun i ↦
      (∫ z in correctVerification (C i).experiment (yes i) (picture i),
        verificationTime (C i).experiment (picture i) z ∂(C i).run.data.μ)/
          (C i).run.data.μ.real (correctVerification (C i).experiment (yes i) (picture i))
    M 1<M 0 ∧ M 1<M 2 :=
  Concepts.basic_verification_faster C contained input yes picture l h H b hl hlh hhH
    w initial finite integrable tail super sub

end
end MindFormal


namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
open Concepts
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

section Ratings
variable {K : ℕ} (C : Fin 6 → StateLearning Ω N n T Λ J)
    (contained : ∀ i,(C i).Contained) (input : ∀ i,(C i).control.εu=0)
    (label : Fin 6 → Ω → Fin K → Fin N) (lo hi : Fin 6 → Ω → Fin K → ℝ)
    (w : ∀ i,∀ z ∈ (C i).run.good,∀ q,
      LearningWindowMargins (C i).run z (label i z q) (lo i z q) (hi i z q))
    (initial : ∀ i z (hz : z ∈ (C i).run.good) (h : 0<K),
      (w i z hz ⟨0,h⟩).phase≤0)
    (next : ∀ i z (hz : z ∈ (C i).run.good) (q : Fin K) (h : q.val+1<K),
      (w i z hz ⟨q.val+1,h⟩).phase≤lo i z q+(C i).run.data.pause false ∧
      hi i z q+(C i).run.data.pause false≤hi i z ⟨q.val+1,h⟩)
    (code : Ω → (Fin K → Fin N ⊕ Unit) → ℝ)
    (meas : Measurable (Function.uncurry code))
    (range : ∀ z v,code z v∈Icc (1:ℝ) 7)
    (calibration : ∀ i z,
      (consecutivePlan (C i).run K (label i) (lo i) (hi i)).predicted code z=demandRating i)

include contained input w initial next meas range calibration

/-- 10.26 clause 12 (VN3.8); ORDER L40b. P: C, labels, windows and common seven-point code; E:
contained/input retain every moving state and received branch, w gives full reference score
margins, initial/next are reference calendar separation. E: meas/range and calibration are
properties of the common instrument on the declared reference labels (5,4,4,2,1,1). P: common
preparation measure μ; E: sameMeasure identifies each query preparation with that measure,
without independence. Derives native releases and all means, the factor-six widening/tie bounds
and the joint six-reference-bin event. No actual rating, event or mean is supplied. -/
theorem result_10_26_clause_12 (μ : Measure Ω) [IsProbabilityMeasure μ]
    (sameMeasure : ∀ i,(C i).run.data.μ=μ) :
    let A := fun i ↦ ∫ z,(consecutivePlan (C i).run K (label i) (lo i) (hi i)).read
      code z ∂(C i).run.data.μ
    (∀ i,∀ᵐ z ∂(C i).run.data.μ,
      z∈(C i).run.good → (C i).experiment.OnOwnNoise z (C i).horizon) ∧
    (∀ i,|A i-demandRating i|≤6*(C i).control.failure) ∧
    1-6*((C 0).control.failure+(C 1).control.failure+
      (C 2).control.failure+(C 3).control.failure)≤(A 2-A 3)-(A 0-A 1) ∧
    |A 4-A 5|≤6*((C 4).control.failure+(C 5).control.failure) ∧
    1-(∑ i,(C i).control.failure)≤μ.real {z | ∀ i,
      (consecutivePlan (C i).run K (label i) (lo i) (hi i)).read code z=demandRating i} :=
  Concepts.native_rating_margins C contained input label lo hi w initial next code meas range
      calibration μ sameMeasure

/-- 10.26 clause 1; ORDER L40b. P and E: the same six moving native queries, full source windows,
reference calendars and common bounded/measurable scale with its reference calibration as
clause 12. E: separated is the four-query strict failure margin in VN3.8. Derives a strictly
larger moderate-demand mean rating gap. All drift, noise, values, focus and returned inputs
enter the StateLearning controls; no held-dose curve is identified with the noisy mean. -/
theorem result_10_26_clause_1
    (separated : 6*((C 0).control.failure+(C 1).control.failure+
      (C 2).control.failure+(C 3).control.failure)<1) :
    let A := fun i ↦ ∫ z,(consecutivePlan (C i).run K (label i) (lo i) (hi i)).read
      code z ∂(C i).run.data.μ
    A 0-A 1<A 2-A 3 :=
  Concepts.native_rating_widens C contained input label lo hi w initial next code meas range
      calibration separated

/-- 10.26 clause 2; ORDER L40b. P and E: C, label/lo/hi, contained/input, source windows w and
reference calendars initial/next, common code/meas/range and reference-only calibration as
clause 12. Derives approximate disappearance of the two high-demand means with exactly six
times their summed failures, retaining nonzero noise. No equality of arbitrary noisy ratings is
asserted. -/
theorem result_10_26_clause_2 :
    let A := fun i ↦ ∫ z,(consecutivePlan (C i).run K (label i) (lo i) (hi i)).read
      code z ∂(C i).run.data.μ
    |A 4-A 5|≤6*((C 4).control.failure+(C 5).control.failure) :=
  Concepts.native_rating_vanishes C contained input label lo hi w initial next code meas range
      calibration
end Ratings

section Prototypes
variable {K : ℕ} (C : Fin 4 → StateLearning Ω N n T Λ J)
    (contained : ∀ i,(C i).Contained) (input : ∀ i,(C i).control.εu=0)
    (label : Fin 4 → Ω → Fin K → Fin N) (lo hi : Fin 4 → Ω → Fin K → ℝ)
    (w : ∀ i,∀ z∈(C i).run.good,∀ q,
      LearningWindowMargins (C i).run z (label i z q) (lo i z q) (hi i z q))
    (initial : ∀ i z (hz : z∈(C i).run.good) (h : 0<K),
      (w i z hz ⟨0,h⟩).phase≤0)
    (next : ∀ i z (hz : z∈(C i).run.good) (q : Fin K) (h : q.val+1<K),
      (w i z hz ⟨q.val+1,h⟩).phase≤lo i z q+(C i).run.data.pause false ∧
      hi i z q+(C i).run.data.pause false≤hi i z ⟨q.val+1,h⟩)
    (query : Fin 4 → Fin K) (answer : Fin 4 → Ω → Fin N)

include contained input w initial next

/-- 10.21 clause 1; ORDER L40b. P: four transfer preparations, the common encoded answer map,
reference winners, query positions and complete native sequences. E: contained/input and w are
the full training-selected, continuing acquisition/transfer control and score margins;
initial/next are reference calendars and releases are derived. E: prototype is correct in the
declared reference geometry; geometry gives each new set its positive strict wrong-winner
fraction d under its preparation distribution; separated pays both native failure allowances.
Derives a separate strict new-minus-prototype error bound for both novel sets. Actual
classification errors include missing reports. No native label or independence of continuing
probes is assumed, and no population tie is called a sample significance result. -/
@[clause "10.21" 1]
theorem result_10_21_clause_1
    (prototype : ∀ z,label 0 z (query 0)=answer 0 z)
    (d : Fin 2 → ℝ)
    (geometry : ∀ b : Fin 2,d b≤(C ⟨b.val+1,by omega⟩).run.data.μ.real
      {z | label ⟨b.val+1,by omega⟩ z (query ⟨b.val+1,by omega⟩)≠
        answer ⟨b.val+1,by omega⟩ z})
    (separated : ∀ b : Fin 2,
      (C ⟨b.val+1,by omega⟩).control.failure+(C 0).control.failure<d b) :
    let error := fun i ↦ (C i).run.data.μ.real {z |
      ∃ o,(consecutivePlan (C i).run K (label i) (lo i) (hi i)).observed z (query i)=
        Sum.inl o ∧ o≠answer i z}
    (∀ i,∀ᵐ z∂(C i).run.data.μ,
      z∈(C i).run.good → (C i).experiment.OnOwnNoise z (C i).horizon) ∧
    error 0≤(C 0).control.failure ∧
    ∀ b : Fin 2,d b-(C ⟨b.val+1,by omega⟩).control.failure-(C 0).control.failure≤
      error ⟨b.val+1,by omega⟩-error 0 ∧ error 0<error ⟨b.val+1,by omega⟩ :=
  Concepts.native_prototype_advantage C contained input label lo hi w initial next query answer
      prototype d geometry separated
end Prototypes

/-- 10.21 clause 2; ORDER L40b. P: one trained-item transfer application C, acquired correct output
and windows, full geometric/remainder/repetition contributions to its reference score. E:
contained/input carry the full moving acquisition and transfer; hlo/ordered/within and output
are the scoring domain; score identifies the complete reference output decomposition. E: item
requires the acquired item route to beat the adverse geometry, remainder and full score
allowance; before/rivals exclude earlier and competing outputs. Builds the source winner
margin, derives release zero, the first old-item native act and its probability at least one
minus the complete failure. No item bonus from the experimenter's old label or supplied act is
used. -/
@[clause "10.21" 2]
theorem result_10_21_clause_2 (C : StateLearning Ω N n T Λ J)
    (contained : C.Contained) (input : C.control.εu=0)
    (answer : Ω → Fin N) (lo hi : Ω → ℝ)
    (geometry remainder repeated : Ω → ℝ)
    (hlo : ∀ z∈C.run.good,0≤lo z)
    (ordered : ∀ z∈C.run.good,lo z≤hi z)
    (within : ∀ z∈C.run.good,hi z≤C.horizon)
    (output : ∀ z∈C.run.good,C.run.data.reads.outputs (answer z)=true)
    (score : ∀ z∈C.run.good,C.run.score z (answer z) (hi z)=
      geometry z+remainder z+repeated z)
    (item : ∀ z∈C.run.good,
      C.run.data.reads.actionBar+C.run.error-geometry z-remainder z<repeated z)
    (before : ∀ z∈C.run.good,∀ j,C.run.data.reads.outputs j=true → ∀ t∈Ico 0 (lo z),
      C.run.score z j t<C.run.data.reads.actionBar-C.run.error)
    (rivals : ∀ z∈C.run.good,∀ j,j≠answer z → C.run.data.reads.outputs j=true →
      ∀ t∈Icc 0 (hi z),C.run.score z j t<C.run.data.reads.actionBar-C.run.error) :
    (∀ᵐ z∂C.run.data.μ,z∈C.run.good → C.experiment.OnOwnNoise z C.horizon) ∧
    1-C.control.failure≤C.run.data.μ.real {z | ∃ t∈Icc (lo z) (hi z),
      (C.experiment.supportHistory z).event false 0=some (t,answer z)} :=
  Concepts.native_old_item C contained input answer lo hi geometry remainder repeated hlo
      ordered within output score item before rivals

/-- 10.22 clause 2; ORDER L40b. P: the three-feature literal/conjunction repertoire, its display
and partial cue. At this structural level no run or held writer is needed: each diagnostic
literal covers four identically labelled new displays; a parity-pure cue fixes every feature
and covers one display. This is the coverage distinction that the separately certified
acquisition routes use, not a learning clock or a claim about inaccessible parity
representations. -/
@[clause "10.22" 2]
theorem result_10_22_clause_2 :
    (∀ (j : Fin 3) (cue : BinaryDisplay),
      (Finset.univ.filter (cueMatches {j} cue)).card=4 ∧
      ∀ x,cueMatches {j} cue x → x j=cue j) ∧
    (∀ (known : Finset (Fin 3)) (cue : BinaryDisplay),
      (∀ x y,cueMatches known cue x → cueMatches known cue y →
        parityAnswer x=parityAnswer y) ↔ known=Finset.univ) ∧
    (∀ cue : BinaryDisplay,(Finset.univ.filter (cueMatches Finset.univ cue)).card=1) :=
  ⟨Concepts.literal_covers_four,Concepts.parity_pure_iff_complete,Concepts.complete_cue_covers_one⟩

end
end MindFormal


namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators unitInterval
open Concepts
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

section ListingL40b
variable {K V D : ℕ}
    (C : Fin 3 → (Fin 20 ⊕ Fin D) → StateLearning Ω N n T Λ J)
    (contained : ∀ l i,(C l i).Contained) (input : ∀ l i,(C l i).control.εu=0)
    (label : Fin 3 → (Fin 20 ⊕ Fin D) → Ω → Fin K → Fin N)
    (lo hi : Fin 3 → (Fin 20 ⊕ Fin D) → Ω → Fin K → ℝ)
    (w : ∀ l i,∀ z∈(C l i).run.good,∀ q,
      LearningWindowMargins (C l i).run z (label l i z q) (lo l i z q) (hi l i z q))
    (initial : ∀ l i z (hz : z∈(C l i).run.good) (h : 0<K),
      (w l i z hz ⟨0,h⟩).phase≤0)
    (next : ∀ l i z (hz : z∈(C l i).run.good) (q : Fin K) (h : q.val+1<K),
      (w l i z hz ⟨q.val+1,h⟩).phase≤lo l i z q+(C l i).run.data.pause false ∧
      hi l i z q+(C l i).run.data.pause false≤hi l i z ⟨q.val+1,h⟩)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (sameMeasure : ∀ l i,(C l i).run.data.μ=μ)
    (lexical : Fin N → Option (Fin V)) (yes no : Fin N) (judgeQuery : Fin V → Fin K)


include contained input w initial next sameMeasure
/-- 10.25 clause 1; ORDER L40b. P: the three hierarchy levels C, all twenty participants and the
judges, reference labels/windows, lexical map, YES/NO outputs, judgeQuery and common
preparation μ. E: contained/input retain the full moving state, w gives the acquired listing
and judge score margins, initial/next order reference windows, sameMeasure identifies each
preparation without independence. E: calibration specifies only the brought hierarchy's
reference lists with sizes s, s+m, s+m+d; bill pays the entire participant/judge failure sum
and separated is IL2.1's strict 4 V ε margin. Derives the common native group score using six
mentions, unanimous additions and removals, its means and the strictly larger first addition.
No actual list, joint event or group independence is supplied. -/
@[clause "10.25" 1]
theorem result_10_25_clause_1 {s m d ε : ℝ}
    (calibration : ∀ l z,
      ((listedAttributes lexical yes no judgeQuery
        (fun i q ↦ Sum.inl (label l i z q))).card:ℝ)=
          (![s,s+m,s+m+d]:Fin 3→ℝ) l)
    (bill : ∀ l,(∑ i,(C l i).control.failure)≤ε)
    (separated : 4*(V:ℝ)*ε < m-d) :
    let A := fun l ↦ ∫ z,
      ((listedAttributes lexical yes no judgeQuery (fun i ↦
        (consecutivePlan (C l i).run K (label l i) (lo l i) (hi l i)).observed z)).card:ℝ) ∂μ
    (∀ l i,∀ᵐ z∂μ,z∈(C l i).run.good →
      (C l i).experiment.OnOwnNoise z (C l i).horizon) ∧
    (∀ l,|A l-(![s,s+m,s+m+d]:Fin 3→ℝ) l|≤(V:ℝ)*ε) ∧
    m-d-4*(V:ℝ)*ε≤(A 1-A 0)-(A 2-A 1) ∧ 0<(A 1-A 0)-(A 2-A 1) :=
  Concepts.native_listed_additions C contained input label lo hi w initial next μ sameMeasure
      lexical yes no judgeQuery calibration bill separated
end ListingL40b

/-- 10.26 clause 10; ORDER L40b. P: arbitrary ν, H, starting activity x₀, useful transformed inputs
J₇/J₉ and offset g. E: hν/hH/hJ/horder put the held read on its positive ordered-input domain;
the universally quantified positive-load and positive-branch conditions apply at each evaluated
load. The definition demandRead names only the source's held target/read, common start,
gain/value/focus comparison. Proves the entire gap, derivative, geometric-mean turning point
and both clipped monotonicity statements for this family. This held curve is not identified
with a noisy path or mean. -/
theorem result_10_26_clause_10 {ν H x₀ J₇ J₉ g : ℝ}
    (hν : 0<ν) (hH : 0<H) (hJ : 0<J₉) (horder : J₉<J₇) :
    (∀ h : ℝ, 0<h → g≤J₉/(h+J₉) → g≤J₇/(h+J₇) →
      demandRead ν H x₀ J₇ g h-demandRead ν H x₀ J₉ g h=demandGap ν H J₇ J₉ h) ∧
    (∀ h : ℝ, 0<h →
      HasDerivAt (demandGap ν H J₇ J₉)
        ((1-Real.exp (-ν*H))*(J₇-J₉)*(J₇*J₉-h^2)/((h+J₇)^2*(h+J₉)^2)) h ∧
      let D := (1-Real.exp (-ν*H))*(J₇-J₉)*(J₇*J₉-h^2)/((h+J₇)^2*(h+J₉)^2)
      (0<D ↔ h<Real.sqrt (J₇*J₉)) ∧ (D=0 ↔ h=Real.sqrt (J₇*J₉)) ∧
        (D<0 ↔ Real.sqrt (J₇*J₉)<h)) ∧
    (∀ h₀ h₁ : ℝ, 0<h₀ → h₀≤h₁ →
      demandRead ν H x₀ J₇ g h₁≤demandRead ν H x₀ J₇ g h₀ ∧
      demandRead ν H x₀ J₉ g h₁≤demandRead ν H x₀ J₉ g h₀) :=
  Concepts.held_demand_curve hν hH hJ horder

/-- 10.26 clause 11; ORDER L40b. P: arbitrary ν, g, poolFloor, both useful inputs Jₐ/Jᵦ, learned
activity requirements needₐ/needᵦ and complete other charge. E: hν/hg/hσ/hJₐ/hJᵦ/ho/hn/horder
are the positive-domain and ordered-requirement conditions; hfₐ/hfᵦ retain both finite eligible
branches. The source's zero starts and fixed targets, reads, values and focus belong only to
referenceActivity/demandTime's held comparison. Derives both first crossing clocks, the exact
crossover iff and both delays for every eligible positive added charge. The pool includes its
floor, both candidate inputs and every other charge. Native release and noisy act claims use
separate moving certificates. -/
theorem result_10_26_clause_11 {ν g poolFloor Jₐ Jᵦ needₐ needᵦ other : ℝ}
    (hν : 0<ν) (hg : 0<g) (hσ : 0<poolFloor) (hJₐ : 0<Jₐ) (hJᵦ : 0<Jᵦ)
    (ho : 0≤other) (hn : 0<needₐ) (horder : needₐ<needᵦ)
    (hfₐ : needₐ<Jₐ/(poolFloor+Jₐ+Jᵦ+other)-g)
    (hfᵦ : needᵦ<Jᵦ/(poolFloor+Jₐ+Jᵦ+other)-g) :
    let P := poolFloor+Jₐ+Jᵦ+other
    (0<demandTime ν Jₐ g needₐ P ∧
      referenceActivity ν (Jₐ/P-g) 0 (demandTime ν Jₐ g needₐ P)=needₐ ∧
      ∀ t, t<demandTime ν Jₐ g needₐ P → referenceActivity ν (Jₐ/P-g) 0 t<needₐ) ∧
    (0<demandTime ν Jᵦ g needᵦ P ∧
      referenceActivity ν (Jᵦ/P-g) 0 (demandTime ν Jᵦ g needᵦ P)=needᵦ ∧
      ∀ t, t<demandTime ν Jᵦ g needᵦ P → referenceActivity ν (Jᵦ/P-g) 0 t<needᵦ) ∧
    (demandTime ν Jᵦ g needᵦ P<demandTime ν Jₐ g needₐ P ↔
      (needᵦ*Jₐ-needₐ*Jᵦ)/(g*(needᵦ-needₐ))<P) ∧
    (∀ Δ : ℝ, 0<Δ → needₐ<Jₐ/(P+Δ)-g → needᵦ<Jᵦ/(P+Δ)-g →
      demandTime ν Jₐ g needₐ P<demandTime ν Jₐ g needₐ (P+Δ) ∧
      demandTime ν Jᵦ g needᵦ P<demandTime ν Jᵦ g needᵦ (P+Δ)) :=
  Concepts.held_demand_race hν hg hσ hJₐ hJᵦ ho hn horder hfₐ hfᵦ

/-- 10.26 clause 3; ORDER L40b. P: three demands C, common numerical answer map, reference windows
and common preparation μ. E: contained/input, w and initial/next are the complete moving-state,
separately acquired membership-response score and reference-calendar conditions; sameMeasure
retains that preparation in every arm. Derives the native answers under all demands jointly
with one minus the summed failures and identifies the run on its own state-dependent noise. No
invariance from a rating or supplied membership act is assumed. -/
theorem result_10_26_clause_3 {K : ℕ} (C : Fin 3 → StateLearning Ω N n T Λ J)
    (contained : ∀ i,(C i).Contained) (input : ∀ i,(C i).control.εu=0)
    (answer : Ω → Fin K → Fin N) (lo hi : Fin 3 → Ω → Fin K → ℝ)
    (w : ∀ i,∀ z∈(C i).run.good,∀ q,
      LearningWindowMargins (C i).run z (answer z q) (lo i z q) (hi i z q))
    (initial : ∀ i z (hz : z∈(C i).run.good) (h : 0<K),(w i z hz ⟨0,h⟩).phase≤0)
    (next : ∀ i z (hz : z∈(C i).run.good) (q : Fin K) (h : q.val+1<K),
      (w i z hz ⟨q.val+1,h⟩).phase≤lo i z q+(C i).run.data.pause false ∧
      hi i z q+(C i).run.data.pause false≤hi i z ⟨q.val+1,h⟩)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (sameMeasure : ∀ i,(C i).run.data.μ=μ) :
    (∀ i,∀ᵐ z∂μ,z∈(C i).run.good →
      (C i).experiment.OnOwnNoise z (C i).horizon) ∧
    1-(∑ i,(C i).control.failure)≤μ.real {z | ∀ i q,
      (consecutivePlan (C i).run K answer (lo i) (hi i)).observed z q=
        Sum.inl (answer z q)} :=
  Concepts.native_membership C contained input answer lo hi w initial next μ sameMeasure

/-- 10.26 clause 4; ORDER L40b. P: baseline/loaded continuations C for both numbers, their
coordinates number, comparison time t, held comparison values and residual allowances, common
preparation μ. E: contained/input and within retain the full moving corridor and time domain;
enclosure charges every difference between the full reference coordinate and the held
comparison, margin pays both such residuals plus the derived own-noise coordinate errors, and
sameMeasure identifies the preparation. Derives that both actual evocations fall with
probability at least one minus the four failures. No held target is called the moving state and
no actual inequality or event is supplied. -/
theorem result_10_26_clause_4 (C : Fin 4 → StateLearning Ω N n T Λ J)
    (contained : ∀ i,(C i).Contained) (input : ∀ i,(C i).control.εu=0)
    (number : Fin 2 → Fin N) (t : ℝ)
    (within : ∀ i,t∈Icc 0 ((C i).horizon:ℝ))
    (held : Fin 4 → ℝ) (residual : Fin 4 → ℝ)
    (enclosure : ∀ i,∀ z∈(C i).run.good,
      |(C i).run.refCoordinate z (.inr (.inl (number ⟨i.val%2,by omega⟩))) t-held i|
        ≤residual i)
    (margin : ∀ b : Fin 2,
      (C ⟨b.val+2,by omega⟩).control.error+residual ⟨b.val+2,by omega⟩+
        (C ⟨b.val,by omega⟩).control.error+residual ⟨b.val,by omega⟩ <
      held ⟨b.val,by omega⟩-held ⟨b.val+2,by omega⟩)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (sameMeasure : ∀ i,(C i).run.data.μ=μ) :
    1-(∑ i,(C i).control.failure)≤μ.real {z | ∀ b : Fin 2,
      ((C ⟨b.val+2,by omega⟩).experiment.own.data.toPhysicalNoiseData.globalData z).state
         t (.inr (.inl (number b))) <
      ((C ⟨b.val,by omega⟩).experiment.own.data.toPhysicalNoiseData.globalData z).state
         t (.inr (.inl (number b)))} :=
  Concepts.native_evocations_fall C contained input number t within held residual enclosure
      margin μ sameMeasure

/-- 10.26 clause 5; ORDER L40b. P: baseline/loaded continuations C, both candidate answer
coordinates, common calendar horizon H, held score paths, residual allowances and preparation
μ. E: contained/input/within retain the full own-noise corridor and domain; enclosure charges
the full reference-to-held score discrepancies; separated is the source's raised/lowered
reference first-hit separation after both complete score errors, finite retains both
candidates' raised finite-branch eligibility, and sameMeasure retains the preparation. Derives
finite strict delay of both candidate qualification clocks on the same actual native state
paths, with a two-arm probability bill. These are candidate passage clocks, not two
simultaneously emitted answer acts; eligibility, refractoriness and the winning native answer
are separately certified in clause 6. -/
theorem result_10_26_clause_5
    (C : Fin 2 → StateLearning Ω N n T Λ J)
    (contained : ∀ i,(C i).Contained) (input : ∀ i,(C i).control.εu=0)
    (candidate : Fin 2 → Fin N) (H : ℝ)
    (within : ∀ i,H≤(C i).horizon)
    (held : Fin 2 → Fin 2 → ℝ → ℝ) (residual : Fin 2 → ℝ)
    (enclosure : ∀ i,∀ z∈(C i).run.good,∀ b,∀ t∈Icc 0 H,
      |(C i).run.score z (candidate b) t-held i b t|≤residual i)
    (separated : ∀ b,
      hitTime (held 0 b) ((C 0).run.data.reads.actionBar+
        ((C 0).run.error+residual 0)) 0 H <
      hitTime (held 1 b) ((C 1).run.data.reads.actionBar-
        ((C 1).run.error+residual 1)) 0 H)
    (finite : ∀ b,hitTime (held 1 b) ((C 1).run.data.reads.actionBar+
      ((C 1).run.error+residual 1)) 0 H < ⊤)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (sameMeasure : ∀ i,(C i).run.data.μ=μ) :
    (1-(C 0).control.failure-(C 1).control.failure≤
      μ.real ((C 0).run.good∩(C 1).run.good)) ∧
    (∀ᵐ z∂μ,z∈(C 0).run.good∩(C 1).run.good →
      ∀ b,hitTime
        (learningScoreActual (C 0).experiment.own.data.toPhysicalNoiseData
          (C 0).run.data.reads.output z (candidate b))
        (C 0).run.data.reads.actionBar 0 H <
        hitTime
        (learningScoreActual (C 1).experiment.own.data.toPhysicalNoiseData
          (C 1).run.data.reads.output z (candidate b))
        (C 1).run.data.reads.actionBar 0 H ∧
      hitTime
        (learningScoreActual (C 1).experiment.own.data.toPhysicalNoiseData
          (C 1).run.data.reads.output z (candidate b))
        (C 1).run.data.reads.actionBar 0 H < ⊤) :=
  Concepts.native_answer_processes_delayed C contained input candidate H within held residual
    enclosure separated finite μ sameMeasure

/-- 10.26 clause 6; ORDER L40b. P: baseline and loaded sorting continuations C, answer map,
reference labels/windows and scored query. E: contained/input and w retain the complete
acquired-support, value, native rival and first-event margins; initial/next propagate reference
calendars without resetting the run; familiar and correct specify the source's respective
reference winners under the straddling race conditions. Derives an actually emitted wrong
familiar answer before load and a correct native answer with load, with their separate failure
bills and own-noise identification. A missing response is not counted as the familiar-key
error. -/
theorem result_10_26_clause_6 {K : ℕ}
    (C : Fin 2 → StateLearning Ω N n T Λ J)
    (contained : ∀ i,(C i).Contained) (input : ∀ i,(C i).control.εu=0)
    (label : Fin 2 → Ω → Fin K → Fin N) (lo hi : Fin 2 → Ω → Fin K → ℝ)
    (w : ∀ i,∀ z∈(C i).run.good,∀ q,
      LearningWindowMargins (C i).run z (label i z q) (lo i z q) (hi i z q))
    (initial : ∀ i z (hz : z∈(C i).run.good) (h : 0<K),(w i z hz ⟨0,h⟩).phase≤0)
    (next : ∀ i z (hz : z∈(C i).run.good) (q : Fin K) (h : q.val+1<K),
      (w i z hz ⟨q.val+1,h⟩).phase≤lo i z q+(C i).run.data.pause false ∧
      hi i z q+(C i).run.data.pause false≤hi i z ⟨q.val+1,h⟩)
    (query : Fin K) (answer : Ω → Fin N)
    (familiar : ∀ z,label 0 z query≠answer z)
    (correct : ∀ z,label 1 z query=answer z) :
    (∀ i,∀ᵐ z∂(C i).run.data.μ,z∈(C i).run.good →
      (C i).experiment.OnOwnNoise z (C i).horizon) ∧
    1-(C 0).control.failure≤(C 0).run.data.μ.real {z |
      (consecutivePlan (C 0).run K (label 0) (lo 0) (hi 0)).observed z query=
        Sum.inl (label 0 z query) ∧ label 0 z query≠answer z} ∧
    1-(C 1).control.failure≤(C 1).run.data.μ.real {z |
      (consecutivePlan (C 1).run K (label 1) (lo 1) (hi 1)).observed z query=
        Sum.inl (answer z)} :=
  Concepts.native_sorting_correction C contained input label lo hi w initial next query answer
      familiar correct

section PerceptualL40b
variable {K : ℕ} (C : Fin 2 → StateLearning Ω N n T Λ J)
    (contained : ∀ i,(C i).Contained) (input : ∀ i,(C i).control.εu=0)
    (label : Fin 2 → Ω → Fin K → Fin N) (lo hi : Fin 2 → Ω → Fin K → ℝ)
    (w : ∀ i,∀ z∈(C i).run.good,∀ q,
      LearningWindowMargins (C i).run z (label i z q) (lo i z q) (hi i z q))
    (initial : ∀ i z (hz : z∈(C i).run.good) (h : 0<K),(w i z hz ⟨0,h⟩).phase≤0)
    (next : ∀ i z (hz : z∈(C i).run.good) (q : Fin K) (h : q.val+1<K),
      (w i z hz ⟨q.val+1,h⟩).phase≤lo i z q+(C i).run.data.pause false ∧
      hi i z q+(C i).run.data.pause false≤hi i z ⟨q.val+1,h⟩)

include contained input w initial next
/-- 10.24 clause 1; ORDER L40b. P: the two preparations C, reference labels/windows, and scored
task data. E: contained/input and w include the complete acquired-record, retention, full-pool
pair route, native response and continuing state margins; initial/next give only the reference
calendar, with native releases derived. P: query, distinct answerA/answerB, physical source and
retained reference records, common preparation μ and source frequency pA. E:
different/across/within/matching specify the practiced matching route and its
distinct-versus-common reference records; sameMeasure and frequency identify the common
physical-source preparation, margin pays both native failures against 1-pA. Derives the
sequential ABX accuracies, gap and strict ordering on the run's own noise, retaining arbitrary
source frequency rather than replacing the family by its balanced one-half corner. No label
difference is equated to a measured answer. -/
@[clause "10.24" 1]
theorem result_10_24_clause_1 (query : Fin K) (answerA answerB : Fin N) (different :
    answerA≠answerB)
    (source : Ω → Bool) (record : Fin 2 → Ω → Fin 2 → Bool)
    (across : ∀ z,record 0 z 0≠record 0 z 1)
    (within : ∀ z,record 1 z 0=record 1 z 1)
    (matching : ∀ i z,label i z query=
      if matchA (record i z 0) (record i z 1)
        (if source z then record i z 0 else record i z 1) then answerA else answerB)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (sameMeasure : ∀ i,(C i).run.data.μ=μ)
    (pA : ℝ) (frequency : μ.real {z | source z=true}=pA)
    (margin : (C 0).control.failure+(C 1).control.failure<1-pA) :
    let accuracy := fun i ↦ μ.real {z |
      (consecutivePlan (C i).run K (label i) (lo i) (hi i)).observed z query=
        Sum.inl (if source z then answerA else answerB)}
    (∀ i,∀ᵐ z∂μ,z∈(C i).run.good →
      (C i).experiment.OnOwnNoise z (C i).horizon) ∧
    |accuracy 0-1|≤(C 0).control.failure ∧
    |accuracy 1-pA|≤(C 1).control.failure ∧
    1-pA-(C 0).control.failure-(C 1).control.failure≤accuracy 0-accuracy 1 ∧
    accuracy 1<accuracy 0 :=
  Concepts.native_abx C contained input label lo hi w initial next query answerA answerB
      different source record across within matching μ sameMeasure pA frequency margin

/-- 10.24 clause 3; ORDER L40b. P: the two preparations C, reference labels/windows, and scored
task data. E: contained/input and w include the complete acquired-record, retention, full-pool
pair route, native response and continuing state margins; initial/next give only the reference
calendar, with native releases derived. P: query, distinct answerA/answerB, physical source and
retained reference records, common preparation μ and source frequency pA. E:
different/across/within/matching specify the practiced matching route and its
distinct-versus-common reference records; sameMeasure and frequency identify the common
physical-source preparation, margin pays both native failures against 1-pA. Derives the
sequential ABX accuracies, gap and strict ordering on the run's own noise, retaining arbitrary
source frequency rather than replacing the family by its balanced one-half corner. No label
difference is equated to a measured answer. -/
@[clause "10.24" 3]
theorem result_10_24_clause_3 (query : Fin K) (answerA answerB : Fin N) (different :
    answerA≠answerB)
    (source : Ω → Bool) (record : Fin 2 → Ω → Fin 2 → Bool)
    (across : ∀ z,record 0 z 0≠record 0 z 1)
    (within : ∀ z,record 1 z 0=record 1 z 1)
    (matching : ∀ i z,label i z query=
      if matchA (record i z 0) (record i z 1)
        (if source z then record i z 0 else record i z 1) then answerA else answerB)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (sameMeasure : ∀ i,(C i).run.data.μ=μ)
    (pA : ℝ) (frequency : μ.real {z | source z=true}=pA)
    (margin : (C 0).control.failure+(C 1).control.failure<1-pA) :
    let accuracy := fun i ↦ μ.real {z |
      (consecutivePlan (C i).run K (label i) (lo i) (hi i)).observed z query=
        Sum.inl (if source z then answerA else answerB)}
    (∀ i,∀ᵐ z∂μ,z∈(C i).run.good →
      (C i).experiment.OnOwnNoise z (C i).horizon) ∧
    |accuracy 0-1|≤(C 0).control.failure ∧
    |accuracy 1-pA|≤(C 1).control.failure ∧
    1-pA-(C 0).control.failure-(C 1).control.failure≤accuracy 0-accuracy 1 ∧
    accuracy 1<accuracy 0 :=
  Concepts.native_abx C contained input label lo hi w initial next query answerA answerB
      different source record across within matching μ sameMeasure pA frequency margin

/-- 10.24 clause 2; ORDER L40b. P: the two preparations C, reference labels/windows, and scored
task data. E: contained/input and w include the complete acquired-record, retention, full-pool
pair route, native response and continuing state margins; initial/next give only the reference
calendar, with native releases derived. P: ten conditioned-turn opportunity slots and
task-specific correct answers, reference preparation rates p and prepared response sets. E: law
is only the entry's independent prepared-reference corner, pattern identifies the
fine/common/turn route's reference responses, and separated is the entire ten-trial certificate
margin between the two headTurnPass probabilities. Derives the eight-of-ten polynomial from
that law and transfers it with each full sequence failure, yielding fewer older passes. Native
turns remain coupled by the original sequential state and record; neither native independence
nor a conditional success probability is supplied. The margin represents fine-route defeat and
does not follow from age or a common label alone. -/
@[clause "10.24" 2]
theorem result_10_24_clause_2 (opportunity : Fin 10 → Fin K)
    (answer : Ω → Fin 10 → Fin N) (p : Fin 2 → I)
    (prepared : Fin 2 → Ω → Set (Fin 10))
    (law : ∀ i,IsSetBernoulli (prepared i) Set.univ (p i) (C i).run.data.μ)
    (pattern : ∀ i z j,label i z (opportunity j)=answer z j ↔ j∈prepared i z)
    (separated : (C 0).control.failure+(C 1).control.failure <
      headTurnPass (p 0)-headTurnPass (p 1)) :
    let pass := fun i ↦ (C i).run.data.μ.real {z |
      8≤(Finset.univ.filter fun j : Fin 10 ↦
        (consecutivePlan (C i).run K (label i) (lo i) (hi i)).observed z (opportunity j)=
          Sum.inl (answer z j)).card}
    (∀ i,∀ᵐ z∂(C i).run.data.μ,z∈(C i).run.good →
      (C i).experiment.OnOwnNoise z (C i).horizon) ∧
    (∀ i,|pass i-headTurnPass (p i)|≤(C i).control.failure) ∧
    headTurnPass (p 0)-headTurnPass (p 1)-
      (C 0).control.failure-(C 1).control.failure≤pass 0-pass 1 ∧ pass 1<pass 0 :=
  Concepts.native_head_turn C contained input label lo hi w initial next opportunity answer p
      prepared law pattern separated

/-- 10.24 clause 5; ORDER L40b. P: the two preparations C, reference labels/windows, and scored
task data. E: contained/input and w include the complete acquired-record, retention, full-pool
pair route, native response and continuing state margins; initial/next give only the reference
calendar, with native releases derived. P: ten conditioned-turn opportunity slots and
task-specific correct answers, reference preparation rates p and prepared response sets. E: law
is only the entry's independent prepared-reference corner, pattern identifies the
fine/common/turn route's reference responses, and separated is the entire ten-trial certificate
margin between the two headTurnPass probabilities. Derives the eight-of-ten polynomial from
that law and transfers it with each full sequence failure, yielding fewer older passes. Native
turns remain coupled by the original sequential state and record; neither native independence
nor a conditional success probability is supplied. The margin represents fine-route defeat and
does not follow from age or a common label alone. -/
@[clause "10.24" 5]
theorem result_10_24_clause_5 (opportunity : Fin 10 → Fin K)
    (answer : Ω → Fin 10 → Fin N) (p : Fin 2 → I)
    (prepared : Fin 2 → Ω → Set (Fin 10))
    (law : ∀ i,IsSetBernoulli (prepared i) Set.univ (p i) (C i).run.data.μ)
    (pattern : ∀ i z j,label i z (opportunity j)=answer z j ↔ j∈prepared i z)
    (separated : (C 0).control.failure+(C 1).control.failure <
      headTurnPass (p 0)-headTurnPass (p 1)) :
    let pass := fun i ↦ (C i).run.data.μ.real {z |
      8≤(Finset.univ.filter fun j : Fin 10 ↦
        (consecutivePlan (C i).run K (label i) (lo i) (hi i)).observed z (opportunity j)=
          Sum.inl (answer z j)).card}
    (∀ i,∀ᵐ z∂(C i).run.data.μ,z∈(C i).run.good →
      (C i).experiment.OnOwnNoise z (C i).horizon) ∧
    (∀ i,|pass i-headTurnPass (p i)|≤(C i).control.failure) ∧
    headTurnPass (p 0)-headTurnPass (p 1)-
      (C 0).control.failure-(C 1).control.failure≤pass 0-pass 1 ∧ pass 1<pass 0 :=
  Concepts.native_head_turn C contained input label lo hi w initial next opportunity answer p
      prepared law pattern separated
end PerceptualL40b

/-- 10.24 clause 4; ORDER L40b. P: the eight trained/control across/within hit and false-alarm
preparations C, query/output, reference route sets, preparation μ and common normal-quantile
read Q. E: contained/input/w and initial/next are complete moving
acquisition/retention/response corridors and reference calendars; sameMeasure retains
preparation. E: _categoryMeas/physicalMeas, allocation/routeFraction/hq and matching are the
source's matched disjoint category/physical reference-route calibration. E: normalRead
identifies the common normal-quantile instrument, derivative/derivativeBound and _hε/hL/he give
its stated interior derivative budget, bill charges all eight native failures,
referenceInterior/actualInterior are the entry's explicit probability domain, and margin is its
8 L ε separation. Derives native rate bounds, each cell's 2 L ε sensitivity error, cancellation
of the matched false alarms, strict normal-quantile reference increase and the actual
interaction bound and sign. The mean value theorem proves continuity control; no sensitivity
gain or Lipschitz conclusion is a premise. -/
@[clause "10.24" 4]
theorem result_10_24_clause_4 {K : ℕ} (C : Fin 8 → StateLearning Ω N n T Λ J)
    (contained : ∀ i,(C i).Contained) (input : ∀ i,(C i).control.εu=0)
    (label : Fin 8 → Ω → Fin K → Fin N) (lo hi : Fin 8 → Ω → Fin K → ℝ)
    (w : ∀ i,∀ z∈(C i).run.good,∀ q,
      LearningWindowMargins (C i).run z (label i z q) (lo i z q) (hi i z q))
    (initial : ∀ i z (hz : z∈(C i).run.good) (h : 0<K),(w i z hz ⟨0,h⟩).phase≤0)
    (next : ∀ i z (hz : z∈(C i).run.good) (q : Fin K) (h : q.val+1<K),
      (w i z hz ⟨q.val+1,h⟩).phase≤lo i z q+(C i).run.data.pause false ∧
      hi i z q+(C i).run.data.pause false≤hi i z ⟨q.val+1,h⟩)
    (query : Fin 8 → Fin K) (different : Fin N)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (sameMeasure : ∀ i,(C i).run.data.μ=μ)
    (category : Set Ω) (physical : Fin 4 → Set Ω)
    (_categoryMeas : MeasurableSet category) (physicalMeas : ∀ i,MeasurableSet (physical i))
    (allocation : Disjoint category (physical 0))
    (q : ℝ) (routeFraction : μ.real category=q) (hq : q∈Ioo 0 1)
    (matching : ∀ i z,label i z (query i)=different ↔
      z∈(![category∪physical 0,physical 0,physical 1,physical 1,
        physical 2,physical 2,physical 3,physical 3]:Fin 8→Set Ω) i)
    (Q DQ : ℝ → ℝ)
    (normalRead : ∀ p∈Ioo (0:ℝ) 1,cdf (gaussianReal 0 1) (Q p)=p)
    (ε L e : ℝ) (_hε : 0≤ε) (hL : 0≤L) (he : 0<e)
    (derivative : ∀ p∈Icc e (1-e),HasDerivAt Q (DQ p) p)
    (derivativeBound : ∀ p∈Icc e (1-e),|DQ p|≤L)
    (bill : ∀ i,(C i).control.failure≤ε)
    (referenceInterior : ∀ i,
      (![μ.real (physical 0)+q,μ.real (physical 0),μ.real (physical 1),μ.real (physical 1),
        μ.real (physical 2),μ.real (physical 2),μ.real (physical 3),μ.real (physical 3)] :
          Fin 8→ℝ) i∈Icc e (1-e))
    (actualInterior : ∀ i,μ.real {z |
      (consecutivePlan (C i).run K (label i) (lo i) (hi i)).observed z (query i)=
        Sum.inl different}∈Icc e (1-e))
    (margin : 8*L*ε<Q (μ.real (physical 0)+q)-Q (μ.real (physical 0))) :
    let A := fun i ↦ μ.real {z |
      (consecutivePlan (C i).run K (label i) (lo i) (hi i)).observed z (query i)=
        Sum.inl different}
    let R : Fin 8→ℝ :=
      ![μ.real (physical 0)+q,μ.real (physical 0),μ.real (physical 1),μ.real (physical 1),
        μ.real (physical 2),μ.real (physical 2),μ.real (physical 3),μ.real (physical 3)]
    let interaction := fun v : Fin 8→ℝ ↦
      ((Q (v 0)-Q (v 4))-(Q (v 1)-Q (v 5)))-
        ((Q (v 2)-Q (v 6))-(Q (v 3)-Q (v 7)))
    (∀ i,∀ᵐ z∂μ,z∈(C i).run.good →
      (C i).experiment.OnOwnNoise z (C i).horizon) ∧
    (∀ i,|A i-R i|≤ε) ∧
    (∀ i : Fin 4,
      |(Q (A ⟨i.val,by omega⟩)-Q (A ⟨i.val+4,by omega⟩))-
        (Q (R ⟨i.val,by omega⟩)-Q (R ⟨i.val+4,by omega⟩))|≤2*L*ε) ∧
    interaction R=Q (μ.real (physical 0)+q)-Q (μ.real (physical 0)) ∧
    0 < interaction R ∧ |interaction A-interaction R|≤8*L*ε ∧ 0 < interaction A :=
  Concepts.native_sensitivity C contained input label lo hi w initial next query different μ
      sameMeasure category physical _categoryMeas physicalMeas allocation q routeFraction hq
      matching Q DQ normalRead ε L e _hε hL he derivative derivativeBound bill referenceInterior
      actualInterior margin

end
end MindFormal


namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
open Concepts
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
section ReconstructionL40b
variable {P G : Type*} [DecidableEq P] {K : ℕ}
    (C : Fin 4 → StateLearning Ω N n T Λ J)
    (contained : ∀ i,(C i).Contained) (input : ∀ i,(C i).control.εu=0)
    (label : Fin 4 → Ω → Fin K → Fin N) (lo hi : Fin 4 → Ω → Fin K → ℝ)
    (w : ∀ i,∀ z∈(C i).run.good,∀ q,
      LearningWindowMargins (C i).run z (label i z q) (lo i z q) (hi i z q))
    (initial : ∀ i z (hz : z∈(C i).run.good) (h : 0<K),(w i z hz ⟨0,h⟩).phase≤0)
    (next : ∀ i z (hz : z∈(C i).run.good) (q : Fin K) (h : q.val+1<K),
      (w i z hz ⟨q.val+1,h⟩).phase≤lo i z q+(C i).run.data.pause false ∧
      hi i z q+(C i).run.data.pause false≤hi i z ⟨q.val+1,h⟩)
    (code : Ω → (ℕ → Fin N ⊕ Unit) → ℝ)
    (meas : Measurable (Function.uncurry code))
    (single : Fin 4 → Ω → Finset P) (groups : Fin 4 → Ω → Finset G)
    (piecesOf : Fin 4 → Ω → G → Finset P) (pieces : ℝ)
    (hpieces : 0≤pieces) (range : ∀ z v,code z v∈Icc 0 pieces)
    (refMeas : ∀ i,Measurable (fun z ↦
      ((recoveredPlacements (single i z) (groups i z) (piecesOf i z)).card : ℝ)))
    (refRange : ∀ i z,
      ((recoveredPlacements (single i z) (groups i z) (piecesOf i z)).card : ℝ)∈Icc 0 pieces)
    (locality : ∀ i z v,(∀ q : Fin K,v q.val=Sum.inl (label i z q)) →
      code z v=((recoveredPlacements (single i z) (groups i z) (piecesOf i z)).card : ℝ))

include contained input w initial next meas hpieces range refMeas refRange locality

/-- 10.23 clause 1; ORDER L40b. P: the four native experience/board preparations C, full reference
labels/windows, the common first-completed-board code, random singleton/group placement sets
single/groups/piecesOf, finite pieces bound and final completion output done. E:
contained/input and w retain complete viewing, acquired forward/return, placement, overwrite,
rival and completion margins; initial/next propagate the reference calendar. E:
meas/range/hpieces specify the bounded common score; refMeas/refRange and locality identify the
overlap-aware random reference coverage count, with locality valid for every continuation that
has the certified prefix. E: game is this clause's own IL6.3 mean margin. E: completion is the
entry's explicit almost-sure completion condition for interpreting an untimed score, not a
derived finite-deadline success assumption. Derives each untimed native mean bound and this
clause's strict game advantage, charging every missed finite horizon to failure. No
independence or zero residual skill advantage on random boards is assumed. -/
@[clause "10.23" 1]
theorem result_10_23_clause_1
    (game : pieces*((C 0).control.failure+(C 1).control.failure)<
      (∫ z,((recoveredPlacements (single 0 z) (groups 0 z) (piecesOf 0 z)).card : ℝ)
        ∂(C 0).run.data.μ)-
      (∫ z,((recoveredPlacements (single 1 z) (groups 1 z) (piecesOf 1 z)).card : ℝ)
        ∂(C 1).run.data.μ))
    (done : Fin N)
    (completion : ∀ i,∀ᵐ z∂(C i).run.data.μ,∃ k t,
      ((C i).experiment.supportHistory z).event false k=some (t,done)) :
    (∀ i,∀ᵐ z∂(C i).run.data.μ,∃ k t,
      ((C i).experiment.supportHistory z).event false k=some (t,done)) ∧
    (let A := fun i ↦ ∫ z,code z (fun k ↦
      ((C i).experiment.supportHistory z).event false k |>.elim
        (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)) ∂(C i).run.data.μ
    let R := fun i ↦ ∫ z,
      ((recoveredPlacements (single i z) (groups i z) (piecesOf i z)).card : ℝ)
        ∂(C i).run.data.μ
    (∀ i,|A i-R i|≤pieces*(C i).control.failure) ∧
    R 0-R 1-pieces*((C 0).control.failure+(C 1).control.failure)≤A 0-A 1 ∧
    0 < A 0-A 1) := by
  refine ⟨completion,?_⟩
  exact Concepts.native_reconstruction_game C contained input label lo hi w initial next code meas
    single groups piecesOf pieces hpieces range refMeas refRange locality game

/-- 10.23 clause 2; ORDER L40b. P: the four native experience/board preparations C, full reference
labels/windows, the common first-completed-board code, random singleton/group placement sets
single/groups/piecesOf, finite pieces bound and final completion output done. E:
contained/input and w retain complete viewing, acquired forward/return, placement, overwrite,
rival and completion margins; initial/next propagate the reference calendar. E:
meas/range/hpieces specify the bounded common score; refMeas/refRange and locality identify the
overlap-aware random reference coverage count, with locality valid for every continuation that
has the certified prefix. E: randomized is this clause's own IL6.3 mean margin. E: completion
is the entry's explicit almost-sure completion condition for interpreting an untimed score, not
a derived finite-deadline success assumption. Derives each untimed native mean bound and this
clause's strict four-arm randomization interaction, charging every missed finite horizon to
failure. No independence or zero residual skill advantage on random boards is assumed. -/
@[clause "10.23" 2]
theorem result_10_23_clause_2
    (randomized : pieces*(∑ i,(C i).control.failure)<
      ((∫ z,((recoveredPlacements (single 0 z) (groups 0 z) (piecesOf 0 z)).card : ℝ)
        ∂(C 0).run.data.μ)-
       (∫ z,((recoveredPlacements (single 1 z) (groups 1 z) (piecesOf 1 z)).card : ℝ)
        ∂(C 1).run.data.μ))-
      ((∫ z,((recoveredPlacements (single 2 z) (groups 2 z) (piecesOf 2 z)).card : ℝ)
        ∂(C 2).run.data.μ)-
       (∫ z,((recoveredPlacements (single 3 z) (groups 3 z) (piecesOf 3 z)).card : ℝ)
        ∂(C 3).run.data.μ)))
    (done : Fin N)
    (completion : ∀ i,∀ᵐ z∂(C i).run.data.μ,∃ k t,
      ((C i).experiment.supportHistory z).event false k=some (t,done)) :
    (∀ i,∀ᵐ z∂(C i).run.data.μ,∃ k t,
      ((C i).experiment.supportHistory z).event false k=some (t,done)) ∧
    (let A := fun i ↦ ∫ z,code z (fun k ↦
      ((C i).experiment.supportHistory z).event false k |>.elim
        (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)) ∂(C i).run.data.μ
    let R := fun i ↦ ∫ z,
      ((recoveredPlacements (single i z) (groups i z) (piecesOf i z)).card : ℝ)
        ∂(C i).run.data.μ
    (∀ i,|A i-R i|≤pieces*(C i).control.failure) ∧
    (R 0-R 1)-(R 2-R 3)-pieces*(∑ i,(C i).control.failure)≤
      (A 0-A 1)-(A 2-A 3) ∧ A 2-A 3 < A 0-A 1) := by
  refine ⟨completion,?_⟩
  exact Concepts.native_reconstruction_randomization C contained input label lo hi w initial
      next code meas
    single groups piecesOf pieces hpieces range refMeas refRange locality randomized
end ReconstructionL40b

end
end MindFormal


namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
open Concepts
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- 10.26 clause 13; ORDER L40b. P: four load/assignment continuations C, actual prefix lengths r
and current streaks s, task answers and reference labels/windows, received display variables
and common preparation μ. E: contained/input/w and initial/next retain the complete moving
state, feedback, response-rival, native-clock and carried-prefix margins. E: hs/hsr,
unfinished/previous/streak identify each source prefix and its unfinished criterion; samePrefix
keeps the same prefix in both load arms; correct is the source's independently acquired-support
reference pattern, not an actual response. E: meas/sameMeasure/independent/balanced specify
only the entry's independent uniform received-display stream; pattern identifies its
unloaded-VI reference correctness. Derives the native criterion's exact 32-s additional trials,
individual and two-assignment probability bounds with their own failures, an actually emitted
VI error before criterion, preservation of each prefix and the exact total-error difference and
tie iff. No native response independence, reset, conditional chance or uncensored mean error
count is supplied. -/
theorem result_10_26_clause_13
    (C : Bool → Fin 2 → StateLearning Ω N n T Λ J)
    (contained : ∀ d i,(C d i).Contained) (input : ∀ d i,(C d i).control.εu=0)
    (r s : Fin 2 → ℕ) (hs : ∀ i,s i<32) (hsr : ∀ i,s i≤r i)
    (answer : Fin 2 → Ω → ℕ → Fin N)
    (label : ∀ d : Bool,∀ i : Fin 2,Ω → Fin (r i+(32-s i)) → Fin N)
    (lo hi : ∀ d : Bool,∀ i : Fin 2,Ω → Fin (r i+(32-s i)) → ℝ)
    (w : ∀ d i,∀ z∈(C d i).run.good,∀ q,
      LearningWindowMargins (C d i).run z (label d i z q) (lo d i z q) (hi d i z q))
    (initial : ∀ d i z (hz : z∈(C d i).run.good) (h : 0<r i+(32-s i)),
      (w d i z hz ⟨0,h⟩).phase≤0)
    (next : ∀ d i z (hz : z∈(C d i).run.good) (q : Fin (r i+(32-s i)))
      (h : q.val+1<r i+(32-s i)),
      (w d i z hz ⟨q.val+1,h⟩).phase≤lo d i z q+(C d i).run.data.pause false ∧
      hi d i z q+(C d i).run.data.pause false≤hi d i z ⟨q.val+1,h⟩)
    (unfinished : ∀ d i z k,k≤r i → ¬criterion32
      (fun j ↦ ∃ hj:j<r i+(32-s i),label d i z ⟨j,hj⟩=answer i z j) k)
    (previous : ∀ d i z,(h : s i<r i) →
      label d i z ⟨r i-s i-1,by have := hs i; omega⟩≠answer i z (r i-s i-1))
    (streak : ∀ d i z k,(_hl : r i-s i≤k) → (hk : k<r i) →
      label d i z ⟨k,by have := hs i; omega⟩=answer i z k)
    (samePrefix : ∀ i z (q : Fin (r i+(32-s i))),q.val<r i →
      label false i z q=label true i z q)
    (correct : ∀ d i,d=true ∨ i=0 → ∀ z (q : Fin (r i+(32-s i))),
      r i≤q.val → label d i z q=answer i z q.val)
    (display : Fin (32-s 1) → Ω → Bool) (meas : ∀ j,Measurable (display j))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (sameMeasure : ∀ d i,(C d i).run.data.μ=μ)
    (independent : iIndepFun display μ)
    (balanced : ∀ j,μ {z | display j z=true}=ENNReal.ofReal (1/2:ℝ))
    (pattern : ∀ z (q : Fin (r 1+(32-s 1))) (hqr : r 1≤q.val),
      (label false 1 z q=answer 1 z q.val ↔
        display ⟨q.val-r 1,by omega⟩ z=true)) :
    let ok := fun d i z k ↦ ∃ _hk:k<r i+(32-s i),
      (((C d i).experiment.supportHistory z).event false k).elim
        (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)=Sum.inl (answer i z k)
    let complete := fun d i z ↦
      (∀ q : Fin (r i+(32-s i)),q.val<r i →
        (((C d i).experiment.supportHistory z).event false q.val).elim
          (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)=Sum.inl (label d i z q)) ∧
      criterion32 (ok d i z) (r i+(32-s i)) ∧
      (∀ k<r i+(32-s i),¬criterion32 (ok d i z) k) ∧
      errorsUntil (ok d i z) (r i+(32-s i))=errorsUntil (ok d i z) (r i)
    (∀ d i,d=true ∨ i=0 →
      1-(C d i).control.failure≤μ.real {z | complete d i z}) ∧
    (1-(1/2:ℝ)^(32-s 1)-(C false 1).control.failure≤μ.real {z |
      ∃ q : Fin (r 1+(32-s 1)),r 1≤q.val ∧
        (∃ t o,((C false 1).experiment.supportHistory z).event false q.val=some (t,o) ∧
          o≠answer 1 z q.val) ∧ ∀ k≤q.val,¬criterion32 (ok false 1 z) k}) ∧
    (1-(C true 0).control.failure-(C true 1).control.failure≤
      μ.real {z | complete true 0 z ∧ complete true 1 z}) ∧
    (1-(1/2:ℝ)^(32-s 1)-(C false 0).control.failure-(C false 1).control.failure≤
      μ.real {z | complete false 0 z ∧
        ∃ q : Fin (r 1+(32-s 1)),r 1≤q.val ∧
          (∃ t o,((C false 1).experiment.supportHistory z).event false q.val=some (t,o) ∧
            o≠answer 1 z q.val) ∧ ∀ k≤q.val,¬criterion32 (ok false 1 z) k}) ∧
    (∀ z,complete true 0 z → complete true 1 z →
      ((errorsUntil (ok true 1 z) (r 1+(32-s 1)):ℤ)-
        (errorsUntil (ok true 0 z) (r 0+(32-s 0)):ℤ)=
        (errorsUntil (ok true 1 z) (r 1):ℤ)-(errorsUntil (ok true 0 z) (r 0):ℤ)) ∧
      (errorsUntil (ok true 1 z) (r 1+(32-s 1))=
        errorsUntil (ok true 0 z) (r 0+(32-s 0)) ↔
        errorsUntil (ok true 1 z) (r 1)=errorsUntil (ok true 0 z) (r 0))) ∧
    (∀ᵐ z∂μ,(∀ d i,z∈(C d i).run.good) → ∀ i k,k<r i →
      (((C false i).experiment.supportHistory z).event false k).elim
        (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)=
      (((C true i).experiment.supportHistory z).event false k).elim
        (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)) :=
  Concepts.native_sorting_criterion C contained input r s hs hsr answer label lo hi w initial
      next unfinished
    previous streak samePrefix correct display meas μ sameMeasure independent balanced pattern

/-- 10.26 clause 7; ORDER L40b. P: four load/assignment continuations C, actual prefix lengths r
and current streaks s, task answers and reference labels/windows, received display variables
and common preparation μ. E: contained/input/w and initial/next retain the complete moving
state, feedback, response-rival, native-clock and carried-prefix margins. E: hs/hsr,
unfinished/previous/streak identify each source prefix and its unfinished criterion; samePrefix
keeps the same prefix in both load arms; correct is the source's independently acquired-support
reference pattern, not an actual response. E: meas/sameMeasure/independent/balanced specify
only the entry's independent uniform received-display stream; pattern identifies its
unloaded-VI reference correctness. Derives the native criterion's exact 32-s additional trials,
individual and two-assignment probability bounds with their own failures, an actually emitted
VI error before criterion, preservation of each prefix and the exact total-error difference and
tie iff. No native response independence, reset, conditional chance or uncensored mean error
count is supplied. E: loadedMargin/unloadedMargin are the strict nontrivial paired failure
budgets; the two actual comparison events have positive probability. -/
theorem result_10_26_clause_7
    (C : Bool → Fin 2 → StateLearning Ω N n T Λ J)
    (contained : ∀ d i,(C d i).Contained) (input : ∀ d i,(C d i).control.εu=0)
    (r s : Fin 2 → ℕ) (hs : ∀ i,s i<32) (hsr : ∀ i,s i≤r i)
    (answer : Fin 2 → Ω → ℕ → Fin N)
    (label : ∀ d : Bool,∀ i : Fin 2,Ω → Fin (r i+(32-s i)) → Fin N)
    (lo hi : ∀ d : Bool,∀ i : Fin 2,Ω → Fin (r i+(32-s i)) → ℝ)
    (w : ∀ d i,∀ z∈(C d i).run.good,∀ q,
      LearningWindowMargins (C d i).run z (label d i z q) (lo d i z q) (hi d i z q))
    (initial : ∀ d i z (hz : z∈(C d i).run.good) (h : 0<r i+(32-s i)),
      (w d i z hz ⟨0,h⟩).phase≤0)
    (next : ∀ d i z (hz : z∈(C d i).run.good) (q : Fin (r i+(32-s i)))
      (h : q.val+1<r i+(32-s i)),
      (w d i z hz ⟨q.val+1,h⟩).phase≤lo d i z q+(C d i).run.data.pause false ∧
      hi d i z q+(C d i).run.data.pause false≤hi d i z ⟨q.val+1,h⟩)
    (unfinished : ∀ d i z k,k≤r i → ¬criterion32
      (fun j ↦ ∃ hj:j<r i+(32-s i),label d i z ⟨j,hj⟩=answer i z j) k)
    (previous : ∀ d i z,(h : s i<r i) →
      label d i z ⟨r i-s i-1,by have := hs i; omega⟩≠answer i z (r i-s i-1))
    (streak : ∀ d i z k,(_hl : r i-s i≤k) → (hk : k<r i) →
      label d i z ⟨k,by have := hs i; omega⟩=answer i z k)
    (samePrefix : ∀ i z (q : Fin (r i+(32-s i))),q.val<r i →
      label false i z q=label true i z q)
    (correct : ∀ d i,d=true ∨ i=0 → ∀ z (q : Fin (r i+(32-s i))),
      r i≤q.val → label d i z q=answer i z q.val)
    (display : Fin (32-s 1) → Ω → Bool) (meas : ∀ j,Measurable (display j))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (sameMeasure : ∀ d i,(C d i).run.data.μ=μ)
    (independent : iIndepFun display μ)
    (balanced : ∀ j,μ {z | display j z=true}=ENNReal.ofReal (1/2:ℝ))
    (pattern : ∀ z (q : Fin (r 1+(32-s 1))) (hqr : r 1≤q.val),
      (label false 1 z q=answer 1 z q.val ↔
        display ⟨q.val-r 1,by omega⟩ z=true))
    (loadedMargin : (C true 0).control.failure+(C true 1).control.failure < 1)
    (unloadedMargin : (C false 0).control.failure+(C false 1).control.failure <
      1-(1/2:ℝ)^(32-s 1)) :
    let ok := fun d i z k ↦ ∃ _hk:k<r i+(32-s i),
      (((C d i).experiment.supportHistory z).event false k).elim
        (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)=Sum.inl (answer i z k)
    let complete := fun d i z ↦
      (∀ q : Fin (r i+(32-s i)),q.val<r i →
        (((C d i).experiment.supportHistory z).event false q.val).elim
          (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)=Sum.inl (label d i z q)) ∧
      criterion32 (ok d i z) (r i+(32-s i)) ∧
      (∀ k<r i+(32-s i),¬criterion32 (ok d i z) k) ∧
      errorsUntil (ok d i z) (r i+(32-s i))=errorsUntil (ok d i z) (r i)
    (∀ d i,d=true ∨ i=0 →
      1-(C d i).control.failure≤μ.real {z | complete d i z}) ∧
    (1-(1/2:ℝ)^(32-s 1)-(C false 1).control.failure≤μ.real {z |
      ∃ q : Fin (r 1+(32-s 1)),r 1≤q.val ∧
        (∃ t o,((C false 1).experiment.supportHistory z).event false q.val=some (t,o) ∧
          o≠answer 1 z q.val) ∧ ∀ k≤q.val,¬criterion32 (ok false 1 z) k}) ∧
    (0 < μ.real {z | complete true 0 z ∧ complete true 1 z}) ∧
    (0 < μ.real {z | complete false 0 z ∧
        ∃ q : Fin (r 1+(32-s 1)),r 1≤q.val ∧
          (∃ t o,((C false 1).experiment.supportHistory z).event false q.val=some (t,o) ∧
            o≠answer 1 z q.val) ∧ ∀ k≤q.val,¬criterion32 (ok false 1 z) k}) ∧
    (∀ z,complete true 0 z → complete true 1 z →
      ((errorsUntil (ok true 1 z) (r 1+(32-s 1)):ℤ)-
        (errorsUntil (ok true 0 z) (r 0+(32-s 0)):ℤ)=
        (errorsUntil (ok true 1 z) (r 1):ℤ)-(errorsUntil (ok true 0 z) (r 0):ℤ)) ∧
      (errorsUntil (ok true 1 z) (r 1+(32-s 1))=
        errorsUntil (ok true 0 z) (r 0+(32-s 0)) ↔
        errorsUntil (ok true 1 z) (r 1)=errorsUntil (ok true 0 z) (r 0))) ∧
    (∀ᵐ z∂μ,(∀ d i,z∈(C d i).run.good) → ∀ i k,k<r i →
      (((C false i).experiment.supportHistory z).event false k).elim
        (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)=
      (((C true i).experiment.supportHistory z).event false k).elim
        (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)) :=
  Concepts.native_sorting_criterion_robust C contained input r s hs hsr answer label lo hi w
      initial next unfinished
    previous streak samePrefix correct display meas μ sameMeasure independent balanced pattern
        loadedMargin unloadedMargin

/-- 10.26 clause 8; ORDER L40b. P: four load/assignment continuations C, actual prefix lengths r
and current streaks s, task answers and reference labels/windows, received display variables
and common preparation μ. E: contained/input/w and initial/next retain the complete moving
state, feedback, response-rival, native-clock and carried-prefix margins. E: hs/hsr,
unfinished/previous/streak identify each source prefix and its unfinished criterion; samePrefix
keeps the same prefix in both load arms; correct is the source's independently acquired-support
reference pattern, not an actual response. E: meas/sameMeasure/independent/balanced specify
only the entry's independent uniform received-display stream; pattern identifies its
unloaded-VI reference correctness. Derives the native criterion's exact 32-s additional trials,
individual and two-assignment probability bounds with their own failures, an actually emitted
VI error before criterion, preservation of each prefix and the exact total-error difference and
tie iff. No native response independence, reset, conditional chance or uncensored mean error
count is supplied. Equal loaded totals hold exactly when the charged prefix counts agree;
unequal prefixes retain their difference. -/
theorem result_10_26_clause_8
    (C : Bool → Fin 2 → StateLearning Ω N n T Λ J)
    (contained : ∀ d i,(C d i).Contained) (input : ∀ d i,(C d i).control.εu=0)
    (r s : Fin 2 → ℕ) (hs : ∀ i,s i<32) (hsr : ∀ i,s i≤r i)
    (answer : Fin 2 → Ω → ℕ → Fin N)
    (label : ∀ d : Bool,∀ i : Fin 2,Ω → Fin (r i+(32-s i)) → Fin N)
    (lo hi : ∀ d : Bool,∀ i : Fin 2,Ω → Fin (r i+(32-s i)) → ℝ)
    (w : ∀ d i,∀ z∈(C d i).run.good,∀ q,
      LearningWindowMargins (C d i).run z (label d i z q) (lo d i z q) (hi d i z q))
    (initial : ∀ d i z (hz : z∈(C d i).run.good) (h : 0<r i+(32-s i)),
      (w d i z hz ⟨0,h⟩).phase≤0)
    (next : ∀ d i z (hz : z∈(C d i).run.good) (q : Fin (r i+(32-s i)))
      (h : q.val+1<r i+(32-s i)),
      (w d i z hz ⟨q.val+1,h⟩).phase≤lo d i z q+(C d i).run.data.pause false ∧
      hi d i z q+(C d i).run.data.pause false≤hi d i z ⟨q.val+1,h⟩)
    (unfinished : ∀ d i z k,k≤r i → ¬criterion32
      (fun j ↦ ∃ hj:j<r i+(32-s i),label d i z ⟨j,hj⟩=answer i z j) k)
    (previous : ∀ d i z,(h : s i<r i) →
      label d i z ⟨r i-s i-1,by have := hs i; omega⟩≠answer i z (r i-s i-1))
    (streak : ∀ d i z k,(_hl : r i-s i≤k) → (hk : k<r i) →
      label d i z ⟨k,by have := hs i; omega⟩=answer i z k)
    (samePrefix : ∀ i z (q : Fin (r i+(32-s i))),q.val<r i →
      label false i z q=label true i z q)
    (correct : ∀ d i,d=true ∨ i=0 → ∀ z (q : Fin (r i+(32-s i))),
      r i≤q.val → label d i z q=answer i z q.val)
    (display : Fin (32-s 1) → Ω → Bool) (meas : ∀ j,Measurable (display j))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (sameMeasure : ∀ d i,(C d i).run.data.μ=μ)
    (independent : iIndepFun display μ)
    (balanced : ∀ j,μ {z | display j z=true}=ENNReal.ofReal (1/2:ℝ))
    (pattern : ∀ z (q : Fin (r 1+(32-s 1))) (hqr : r 1≤q.val),
      (label false 1 z q=answer 1 z q.val ↔
        display ⟨q.val-r 1,by omega⟩ z=true)) :
    let ok := fun d i z k ↦ ∃ _hk:k<r i+(32-s i),
      (((C d i).experiment.supportHistory z).event false k).elim
        (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)=Sum.inl (answer i z k)
    let complete := fun d i z ↦
      (∀ q : Fin (r i+(32-s i)),q.val<r i →
        (((C d i).experiment.supportHistory z).event false q.val).elim
          (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)=Sum.inl (label d i z q)) ∧
      criterion32 (ok d i z) (r i+(32-s i)) ∧
      (∀ k<r i+(32-s i),¬criterion32 (ok d i z) k) ∧
      errorsUntil (ok d i z) (r i+(32-s i))=errorsUntil (ok d i z) (r i)
    (∀ d i,d=true ∨ i=0 →
      1-(C d i).control.failure≤μ.real {z | complete d i z}) ∧
    (1-(1/2:ℝ)^(32-s 1)-(C false 1).control.failure≤μ.real {z |
      ∃ q : Fin (r 1+(32-s 1)),r 1≤q.val ∧
        (∃ t o,((C false 1).experiment.supportHistory z).event false q.val=some (t,o) ∧
          o≠answer 1 z q.val) ∧ ∀ k≤q.val,¬criterion32 (ok false 1 z) k}) ∧
    (1-(C true 0).control.failure-(C true 1).control.failure≤
      μ.real {z | complete true 0 z ∧ complete true 1 z}) ∧
    (1-(1/2:ℝ)^(32-s 1)-(C false 0).control.failure-(C false 1).control.failure≤
      μ.real {z | complete false 0 z ∧
        ∃ q : Fin (r 1+(32-s 1)),r 1≤q.val ∧
          (∃ t o,((C false 1).experiment.supportHistory z).event false q.val=some (t,o) ∧
            o≠answer 1 z q.val) ∧ ∀ k≤q.val,¬criterion32 (ok false 1 z) k}) ∧
    (∀ z,complete true 0 z → complete true 1 z →
      ((errorsUntil (ok true 1 z) (r 1+(32-s 1)):ℤ)-
        (errorsUntil (ok true 0 z) (r 0+(32-s 0)):ℤ)=
        (errorsUntil (ok true 1 z) (r 1):ℤ)-(errorsUntil (ok true 0 z) (r 0):ℤ)) ∧
      (errorsUntil (ok true 1 z) (r 1+(32-s 1))=
        errorsUntil (ok true 0 z) (r 0+(32-s 0)) ↔
        errorsUntil (ok true 1 z) (r 1)=errorsUntil (ok true 0 z) (r 0))) ∧
    (∀ᵐ z∂μ,(∀ d i,z∈(C d i).run.good) → ∀ i k,k<r i →
      (((C false i).experiment.supportHistory z).event false k).elim
        (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)=
      (((C true i).experiment.supportHistory z).event false k).elim
        (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)) :=
  Concepts.native_sorting_criterion C contained input r s hs hsr answer label lo hi w initial
      next unfinished
    previous streak samePrefix correct display meas μ sameMeasure independent balanced pattern

end
end MindFormal


namespace MindFormal
noncomputable section
open Set MeasureTheory Filter Real
open scoped BigOperators Topology NNReal

open Concepts

/-- 10.27, clause 1; ORDER L41. Complete-pool useful-share and activation tests, at every moving
state. Scope: the complete entry conditions; no additional held part. target_rise: P: C,
[Fintype C], J dJ, f g, i. E: hP, hQ. The complete typed inventory and scope are on L41.md. U:
none. An underscore prefix on an unused universally quantified binder retains the same P/E
sort. Each universally quantified component states a proved part of the same clause; no
component is a premise. -/
@[clause "10.27" 1]
theorem result_10_27_clause_1_L41 {C : Type*} [Fintype C]
    (J dJ : C → ℝ) (f g : ℝ) (i : C)
    (hP : 0 < pool f J) (hQ : 0 < pool f (fun j ↦ J j + dJ j)) :
    normalizedTarget f g J i < normalizedTarget f g (fun j ↦ J j + dJ j) i ↔
      J i / pool f J * (∑ j, dJ j) < dJ i ∧
      g * pool f (fun j ↦ J j + dJ j) < J i + dJ i := by
  exact MindFormal.Concepts.target_rise J dJ f g i hP hQ

/-- 10.27, clause 2; ORDER L41. Exact complete-pool share increment and the outer-clipped target
change. Scope: the complete entry conditions; no additional held part. target_increment: P: C,
[Fintype C], J dJ, f g, i. E: hP, hQ. The complete typed inventory and scope are on L41.md. U:
none. An underscore prefix on an unused universally quantified binder retains the same P/E
sort. Each universally quantified component states a proved part of the same clause; no
component is a premise. -/
@[clause "10.27" 2]
theorem result_10_27_clause_2_L41 {C : Type*} [Fintype C]
    (J dJ : C → ℝ) (f g : ℝ) (i : C)
    (hP : pool f J ≠ 0) (hQ : pool f (fun j ↦ J j+dJ j) ≠ 0) :
    (J i+dJ i)/pool f (fun j ↦ J j+dJ j)-J i/pool f J =
      (pool f J*dJ i-J i*(∑ j,dJ j))/(pool f J*pool f (fun j ↦ J j+dJ j)) ∧
    normalizedTarget f g (fun j ↦ J j+dJ j) i-normalizedTarget f g J i =
      max ((J i+dJ i)/pool f (fun j ↦ J j+dJ j)-g) 0-max (J i/pool f J-g) 0 := by
  exact MindFormal.Concepts.target_increment J dJ f g i hP hQ

/-- 10.27, clause 3; ORDER L41. The normalized return mixture and monotone clipped coordinate
displacement toward its pattern. Scope: the complete entry conditions; no additional held
part. return_mixture: P: C, [Fintype C], J dJ, f, i. E: hf, hJ, hd, hL. clipped_pull_monotone:
P: b p g, v w. E: hv, hw, hvw. The complete typed inventory and scope are on L41.md. U: none.
An underscore prefix on an unused universally quantified binder retains the same P/E sort.
Each universally quantified component states a proved part of the same clause; no component is
a premise. -/
@[clause "10.27" 3]
theorem result_10_27_clause_3_L41 :
    (∀ {C : Type*} [Fintype C]
        (J dJ : C → ℝ) (f : ℝ) (i : C) (_hf : 0 < f)
        (_hJ : ∀ j,0 ≤ J j) (_hd : ∀ j,0 ≤ dJ j) (_hL : 0 < ∑ j,dJ j),
      let v := (∑ j,dJ j)/(pool f J+∑ j,dJ j)
      0 < v ∧ v < 1 ∧
      (J i+dJ i)/pool f (fun j ↦ J j+dJ j) =
        (1-v)*(J i/pool f J)+v*(dJ i/(∑ j,dJ j)) ∧
      (∑ j,dJ j/(∑ k,dJ k))=1 ∧ (∀ j,0 ≤ dJ j/(∑ k,dJ k))) ∧
    (∀ (b p g : ℝ) {v w : ℝ}
        (_hv : 0 ≤ v) (_hw : w ≤ 1) (_hvw : v ≤ w),
      |max ((1-v)*b+v*p-g) 0-max (b-g) 0| ≤
        |max ((1-w)*b+w*p-g) 0-max (b-g) 0|) := by
  exact ⟨@MindFormal.Concepts.return_mixture,
    @MindFormal.Concepts.clipped_pull_monotone⟩

/-- 10.27, clause 4; ORDER L41. Matched-pattern target contraction, with equality on positive
branches. Scope: the complete entry conditions; no additional held part. within_contraction:
P: C, [Fintype C], a b p, g v. E: hv, ha, hb. The complete typed inventory and scope are on
L41.md. U: none. An underscore prefix on an unused universally quantified binder retains the
same P/E sort. Each universally quantified component states a proved part of the same clause;
no component is a premise. -/
@[clause "10.27" 4]
theorem result_10_27_clause_4_L41 {C : Type*} [Fintype C]
    (a b p : C → ℝ) (g v : ℝ) (hv : v ∈ Icc (0:ℝ) 1)
    (ha : ∀ i,g ≤ a i) (hb : ∀ i,g ≤ b i) :
    (∑ i,(max ((1-v)*(a i-g)+v*(p i-g)) 0 -
      max ((1-v)*(b i-g)+v*(p i-g)) 0)^2) ≤
      (1-v)^2 * ∑ i,(max (a i-g) 0-max (b i-g) 0)^2 ∧
    ((∀ i,0 ≤ (1-v)*(a i-g)+v*(p i-g)) →
      (∀ i,0 ≤ (1-v)*(b i-g)+v*(p i-g)) →
      (∑ i,(max ((1-v)*(a i-g)+v*(p i-g)) 0 -
        max ((1-v)*(b i-g)+v*(p i-g)) 0)^2) =
        (1-v)^2 * ∑ i,(max (a i-g) 0-max (b i-g) 0)^2) := by
  exact MindFormal.Concepts.within_contraction a b p g v hv ha hb

/-- 10.27, clause 5; ORDER L41. The finite held activity read and the exact BF1.5 signed widening
test. Scope: the named held comparison. held_across_widening: P: C, [Fintype C], ν, b0 b1 p0
p1, v t. E: hν. The complete typed inventory and scope are on L41.md. U: none. An underscore
prefix on an unused universally quantified binder retains the same P/E sort. Each universally
quantified component states a proved part of the same clause; no component is a premise. -/
@[clause "10.27" 5]
theorem result_10_27_clause_5_L41 {C : Type*} [Fintype C] {ν : ℝ} (hν : 0<ν)
    (b0 b1 p0 p1 : C → ℝ) (v t : ℝ) :
    let w := v*(1-Real.exp (-ν*t))
    let x := fun b p i ↦ expConv ν (b i) (fun _ ↦ (1-v)*b i+v*p i) t
    (∑ i,(x b0 p0 i-x b1 p1 i)^2)-(∑ i,(b0 i-b1 i)^2)=
      2*w*(∑ i,(b0 i-b1 i)*((p0 i-p1 i)-(b0 i-b1 i)))+
        w^2*(∑ i,((p0 i-p1 i)-(b0 i-b1 i))^2) ∧
    ((∑ i,(b0 i-b1 i)^2)<(∑ i,(x b0 p0 i-x b1 p1 i)^2) ↔
      0<2*w*(∑ i,(b0 i-b1 i)*((p0 i-p1 i)-(b0 i-b1 i)))+
        w^2*(∑ i,((p0 i-p1 i)-(b0 i-b1 i))^2)) := by
  exact MindFormal.Concepts.held_across_widening hν b0 b1 p0 p1 v t

/-- 10.27, clause 7; ORDER L41. Equal-baseline aligned geometry, the complete native feature
transfer, and the acquired sequential common-response probability gap. The geometry,
projection/threshold and response margins are separate E obligations, as in the entry. Scope:
the complete entry conditions; no additional held part. aligned_held_feature_read: P: F,
[Fintype F], B P, ν H v c. E: hν, hH, hv0, hv1, hc, within, baseline, separated, alignment.
native_feature_response: P: Ω, [MeasurableSpace Ω], N n K, T Λ J, [Fintype T], [Fintype Λ],
[Fintype J], A, μ, feature, H, bar0, barT, Δ, δ χ, t, Q, C, label, lo hi, query, different
same. E: sameMeasure, contained, input, window, hδ, hχ, hΔ0, hT, hΔ, entrance, targets, noise,
ht, sameResponse, cContained, cInput, w, initial, next, distinct, across, within. The complete
typed inventory and scope are on L41.md. U: none. An underscore prefix on an unused
universally quantified binder retains the same P/E sort. Each universally quantified component
states a proved part of the same clause; no component is a premise. -/
@[clause "10.27" 7]
theorem result_10_27_clause_7_L41 :
    (∀ {F : Type*} [Fintype F]
        (B P : Fin 4 → EuclideanSpace ℝ F) {ν H v c : ℝ}
        (_hν : 0<ν) (_hH : 0<H) (_hv0 : 0<v) (_hv1 : v<1) (_hc : 1<c)
        (_within : P 2=P 3) (_baseline : ‖B 0-B 1‖=‖B 2-B 3‖)
        (_separated : 0<‖B 0-B 1‖) (_alignment : P 0-P 1=c • (B 0-B 1)),
      let w := v*(1-Real.exp (-ν*H))
      let x := fun i ↦ WithLp.toLp 2 (fun f ↦ expConv ν (B i f)
        (fun _ ↦ (1-v)*B i f+v*P i f) H)
      0<w ∧ w<1 ∧ (∀ i,x i=(1-w) • B i+w • P i) ∧
        ‖x 2-x 3‖=(1-w)*‖B 0-B 1‖ ∧
        ‖x 0-x 1‖=(1+w*(c-1))*‖B 0-B 1‖ ∧
        ‖x 2-x 3‖<‖B 0-B 1‖ ∧ ‖B 0-B 1‖<‖x 0-x 1‖) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {N n K : ℕ}
        {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
        (A : Fin 4 → StateLearning Ω N n T Λ J) (μ : Measure Ω)
        (_sameMeasure : ∀ i,(A i).run.data.μ=μ)
        (_contained : ∀ i,(A i).Contained) (_input : ∀ i,(A i).control.εu=0)
        (feature : Fin 4 → Fin K → Fin N) {H : ℝ}
        (_window : ∀ i,H ≤ ((A i).horizon:ℝ))
        (bar0 : Fin 4 → Fin K → ℝ) (barT : Fin 4 → Fin K → ℝ → ℝ)
        (Δ : Fin 4 → ℝ → ℝ) (δ χ : Fin 4 → ℝ)
        (_hδ : ∀ i,0 ≤ δ i) (_hχ : ∀ i,0 ≤ χ i)
        (_hΔ0 : ∀ i,∀ s ∈ Icc 0 H,0 ≤ Δ i s)
        (_hT : ∀ i f,IntervalIntegrable (barT i f) volume 0 H)
        (_hΔ : ∀ i,IntervalIntegrable (Δ i) volume 0 H)
        (_entrance : ∀ i z,z ∈ (A i).run.good → ∀ f,
          |mindActivity (((A i).run.data.toPhysicalNoiseData.globalData z).state 0)
            (feature i f)-bar0 i f| ≤ δ i)
        (_targets : ∀ i z,z ∈ (A i).run.good → ∀ s ∈ Icc 0 H,∀ f,
          |((A i).run.data.toPhysicalNoiseData.globalData z).target (feature i f) s-
            barT i f s| ≤ Δ i s)
        (_noise : ∀ i z,z ∈ (A i).run.good → ∀ s ∈ Icc 0 H,∀ f,
          |((A i).run.data.toPhysicalNoiseData.globalData z).driver s.toNNReal
            (.inr (.inl (feature i f)))| ≤ χ i) {t : ℝ} (_ht : t ∈ Icc 0 H)
        {Q : ℕ} (C : Fin 2 → StateLearning Ω N n T Λ J)
        (_sameResponse : ∀ k,(C k).run.data.μ=μ)
        (_cContained : ∀ k,(C k).Contained) (_cInput : ∀ k,(C k).control.εu=0)
        (label : Fin 2 → Ω → Fin Q → Fin N) (lo hi : Fin 2 → Ω → Fin Q → ℝ)
        (w : ∀ i,∀ z∈(C i).run.good,∀ q,
          LearningWindowMargins (C i).run z (label i z q) (lo i z q) (hi i z q))
        (_initial : ∀ i z (hz : z∈(C i).run.good) (h : 0<Q),(w i z hz ⟨0,h⟩).phase≤0)
        (_next : ∀ i z (hz : z∈(C i).run.good) (q : Fin Q) (h : q.val+1<Q),
          (w i z hz ⟨q.val+1,h⟩).phase≤lo i z q+(C i).run.data.pause false ∧
          hi i z q+(C i).run.data.pause false≤hi i z ⟨q.val+1,h⟩)
        (query : Fin Q) (different same : Fin N) (_distinct : different≠same)
        (_across : ∀ z,label 0 z query=different) (_within : ∀ z,label 1 z query=same),
      let G := fun i z ↦ (A i).run.data.toPhysicalNoiseData.globalData z
      let actual := fun z i ↦ WithLp.toLp 2 (fun f ↦ mindActivity ((G i z).state t) (feature i f))
      let reference := fun z i ↦ WithLp.toLp 2
        (fun f ↦ expConv (G i z).data.activity.ν (bar0 i f) (barT i f) t)
      let error := fun z i ↦ Real.sqrt (K:ℝ)*
        (Real.exp (-(G i z).data.activity.ν*t)*δ i+
          (G i z).data.activity.ν*(∫ s in (0:ℝ)..t,
            Real.exp (-(G i z).data.activity.ν*(t-s))*Δ i s)+2*χ i)
          let observed := fun k z ↦
            (consecutivePlan (C k).run Q (label k) (lo k) (hi k)).observed z query
          let p := fun k ↦ μ.real {z | observed k z=Sum.inl different}
          (∃ good : Set Ω,MeasurableSet good ∧
            1-(∑ i,(A i).run.control.failure)-(∑ k,(C k).run.control.failure) ≤ μ.real good ∧
            (∀ i,∀ᵐ z ∂μ,z ∈ good → (A i).experiment.OnOwnNoise z H.toNNReal) ∧
            (∀ k,∀ᵐ z ∂μ,z ∈ good → (C k).experiment.OnOwnNoise z (C k).horizon) ∧
            ∀ z ∈ good,(∀ i,‖actual z i-reference z i‖ ≤ error z i) ∧
              (∀ i j,|‖actual z i-actual z j‖-‖reference z i-reference z j‖| ≤ error z i+error z
                j) ∧
              (‖reference z 0-reference z 1‖-‖reference z 2-reference z 3‖>∑ i,error z i →
                ‖actual z 2-actual z 3‖<‖actual z 0-actual z 1‖) ∧
              observed 0 z=Sum.inl different ∧ observed 1 z=Sum.inl same) ∧
            1-(C 0).control.failure ≤ p 0 ∧ p 1 ≤ (C 1).control.failure ∧
            1-(C 0).control.failure-(C 1).control.failure ≤ p 0-p 1 ∧
            ((C 0).control.failure+(C 1).control.failure<1 → p 1<p 0)) := by
  exact ⟨@MindFormal.Concepts.aligned_held_feature_read,
    @MindFormal.Concepts.native_feature_response⟩

/-- 10.27, clause 8; ORDER L41. BF1.4 at constant comparison targets, retaining the arbitrary
entrance term. Scope: the named held comparison. held_feature_read: P: ν t, b p v x0. E: hν.
The complete typed inventory and scope are on L41.md. U: none. An underscore prefix on an
unused universally quantified binder retains the same P/E sort. Each universally quantified
component states a proved part of the same clause; no component is a premise. -/
@[clause "10.27" 8]
theorem result_10_27_clause_8_L41 {ν t : ℝ} (hν : 0<ν) (b p v x0 : ℝ) :
    expConv ν x0 (fun _ ↦ (1-v)*b+v*p) t =
      (1-v*(1-Real.exp (-ν*t)))*b+v*(1-Real.exp (-ν*t))*p+
        Real.exp (-ν*t)*(x0-b) := by
  exact MindFormal.Concepts.held_feature_read hν b p v x0

/-- 10.27, clause 9; ORDER L41. BF1.6 and BF1.7 on all four moving native probes, their joint
failure bill, and the full sequential native response bounds. Scope: the complete entry
conditions; no additional held part. native_feature_response: P: Ω, [MeasurableSpace Ω], N n
K, T Λ J, [Fintype T], [Fintype Λ], [Fintype J], A, μ, feature, H, bar0, barT, Δ, δ χ, t, Q,
C, label, lo hi, query, different same. E: sameMeasure, contained, input, window, hδ, hχ, hΔ0,
hT, hΔ, entrance, targets, noise, ht, sameResponse, cContained, cInput, w, initial, next,
distinct, across, within. The complete typed inventory and scope are on L41.md. U: none. An
underscore prefix on an unused universally quantified binder retains the same P/E sort. Each
universally quantified component states a proved part of the same clause; no component is a
premise. -/
@[clause "10.27" 9]
theorem result_10_27_clause_9_L41 {Ω : Type*} [MeasurableSpace Ω] {N n K : ℕ}
    {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    (A : Fin 4 → StateLearning Ω N n T Λ J) (μ : Measure Ω)
    (sameMeasure : ∀ i,(A i).run.data.μ=μ)
    (contained : ∀ i,(A i).Contained) (input : ∀ i,(A i).control.εu=0)
    (feature : Fin 4 → Fin K → Fin N) {H : ℝ}
    (window : ∀ i,H ≤ ((A i).horizon:ℝ))
    (bar0 : Fin 4 → Fin K → ℝ) (barT : Fin 4 → Fin K → ℝ → ℝ)
    (Δ : Fin 4 → ℝ → ℝ) (δ χ : Fin 4 → ℝ)
    (hδ : ∀ i,0 ≤ δ i) (hχ : ∀ i,0 ≤ χ i)
    (hΔ0 : ∀ i,∀ s ∈ Icc 0 H,0 ≤ Δ i s)
    (hT : ∀ i f,IntervalIntegrable (barT i f) volume 0 H)
    (hΔ : ∀ i,IntervalIntegrable (Δ i) volume 0 H)
    (entrance : ∀ i z,z ∈ (A i).run.good → ∀ f,
      |mindActivity (((A i).run.data.toPhysicalNoiseData.globalData z).state 0)
        (feature i f)-bar0 i f| ≤ δ i)
    (targets : ∀ i z,z ∈ (A i).run.good → ∀ s ∈ Icc 0 H,∀ f,
      |((A i).run.data.toPhysicalNoiseData.globalData z).target (feature i f) s-
        barT i f s| ≤ Δ i s)
    (noise : ∀ i z,z ∈ (A i).run.good → ∀ s ∈ Icc 0 H,∀ f,
      |((A i).run.data.toPhysicalNoiseData.globalData z).driver s.toNNReal
        (.inr (.inl (feature i f)))| ≤ χ i) {t : ℝ} (ht : t ∈ Icc 0 H)
    {Q : ℕ} (C : Fin 2 → StateLearning Ω N n T Λ J)
    (sameResponse : ∀ k,(C k).run.data.μ=μ)
    (cContained : ∀ k,(C k).Contained) (cInput : ∀ k,(C k).control.εu=0)
    (label : Fin 2 → Ω → Fin Q → Fin N) (lo hi : Fin 2 → Ω → Fin Q → ℝ)
    (w : ∀ i,∀ z∈(C i).run.good,∀ q,
      LearningWindowMargins (C i).run z (label i z q) (lo i z q) (hi i z q))
    (initial : ∀ i z (hz : z∈(C i).run.good) (h : 0<Q),(w i z hz ⟨0,h⟩).phase≤0)
    (next : ∀ i z (hz : z∈(C i).run.good) (q : Fin Q) (h : q.val+1<Q),
      (w i z hz ⟨q.val+1,h⟩).phase≤lo i z q+(C i).run.data.pause false ∧
      hi i z q+(C i).run.data.pause false≤hi i z ⟨q.val+1,h⟩)
    (query : Fin Q) (different same : Fin N) (distinct : different≠same)
    (across : ∀ z,label 0 z query=different) (within : ∀ z,label 1 z query=same) :
    let G := fun i z ↦ (A i).run.data.toPhysicalNoiseData.globalData z
    let actual := fun z i ↦ WithLp.toLp 2 (fun f ↦ mindActivity ((G i z).state t) (feature i f))
    let reference := fun z i ↦ WithLp.toLp 2
      (fun f ↦ expConv (G i z).data.activity.ν (bar0 i f) (barT i f) t)
    let error := fun z i ↦ Real.sqrt (K:ℝ)*
      (Real.exp (-(G i z).data.activity.ν*t)*δ i+
        (G i z).data.activity.ν*(∫ s in (0:ℝ)..t,
          Real.exp (-(G i z).data.activity.ν*(t-s))*Δ i s)+2*χ i)
        let observed := fun k z ↦
          (consecutivePlan (C k).run Q (label k) (lo k) (hi k)).observed z query
        let p := fun k ↦ μ.real {z | observed k z=Sum.inl different}
        (∃ good : Set Ω,MeasurableSet good ∧
          1-(∑ i,(A i).run.control.failure)-(∑ k,(C k).run.control.failure) ≤ μ.real good ∧
          (∀ i,∀ᵐ z ∂μ,z ∈ good → (A i).experiment.OnOwnNoise z H.toNNReal) ∧
          (∀ k,∀ᵐ z ∂μ,z ∈ good → (C k).experiment.OnOwnNoise z (C k).horizon) ∧
          ∀ z ∈ good,(∀ i,‖actual z i-reference z i‖ ≤ error z i) ∧
            (∀ i j,|‖actual z i-actual z j‖-‖reference z i-reference z j‖| ≤ error z i+error z j) ∧
            (‖reference z 0-reference z 1‖-‖reference z 2-reference z 3‖>∑ i,error z i →
              ‖actual z 2-actual z 3‖<‖actual z 0-actual z 1‖) ∧
            observed 0 z=Sum.inl different ∧ observed 1 z=Sum.inl same) ∧
          1-(C 0).control.failure ≤ p 0 ∧ p 1 ≤ (C 1).control.failure ∧
          1-(C 0).control.failure-(C 1).control.failure ≤ p 0-p 1 ∧
          ((C 0).control.failure+(C 1).control.failure<1 → p 1<p 0) := by
  exact MindFormal.Concepts.native_feature_response A μ sameMeasure contained input feature
    window bar0 barT Δ δ χ hδ hχ hΔ0 hT hΔ entrance targets noise ht C sameResponse cContained
    cInput label lo hi w initial next query different same distinct across within

/-- 10.28, clause 1; ORDER L41. Full II starts the forward link at a positive drift from an
entirely zero receiver row. Scope: the complete entry conditions; no additional held part.
forward_zero_row: P: N n, T Λ J, [Fintype T], [Fintype Λ], [Fintype J], I, A, u q, s, h i. E:
hrow, hp, hx, he. The complete typed inventory and scope are on L41.md. U: none. An underscore
prefix on an unused universally quantified binder retains the same P/E sort. Each universally
quantified component states a proved part of the same clause; no component is a premise. -/
@[clause "10.28" 1]
theorem result_10_28_clause_1_L41 {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (h i : Fin N)
    (hrow : ∀ j,mindRelation s h j=0)
    (hp : 0 < I.presence (mindTrace s i)) (hx : 0 < mindActivity s h)
    (he : 0 ≤ I.drive (u h) (q h) (mindValue s h)) :
    0 < assembledDrift I.drift u q s (.inl (h,i)) := by
  exact MindFormal.Concepts.forward_zero_row A u q s h i hrow hp hx he

/-- 10.28, clause 2; ORDER L41. The separate reverse receiver has the corresponding complete
positive drift. Scope: the complete entry conditions; no additional held part.
return_zero_row: P: N n, T Λ J, [Fintype T], [Fintype Λ], [Fintype J], I, A, u q, s, h i. E:
hrow, hp, hx, he. The complete typed inventory and scope are on L41.md. U: none. An underscore
prefix on an unused universally quantified binder retains the same P/E sort. Each universally
quantified component states a proved part of the same clause; no component is a premise. -/
@[clause "10.28" 2]
theorem result_10_28_clause_2_L41 {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (h i : Fin N)
    (hrow : ∀ j,mindRelation s i j=0)
    (hp : 0 < I.presence (mindTrace s h)) (hx : 0 < mindActivity s i)
    (he : 0 ≤ I.drive (u i) (q i) (mindValue s i)) :
    0 < assembledDrift I.drift u q s (.inl (i,h)) := by
  exact MindFormal.Concepts.return_zero_row A u q s h i hrow hp hx he

/-- 10.28, clause 3; ORDER L41. BF2.2 with arbitrary adapted moving damping and the actual
relation innovation, retaining both writers and the factor two. Scope: the complete entry
conditions; no additional held part. native_writer_growth: P: Ω, [MeasurableSpace Ω], N n, T Λ
J, [Fintype T], [Fintype Λ], [Fintype J], E, z, i j, H Wlow χ. E: hH, reserve, hnoise. The
complete typed inventory and scope are on L41.md. U: none. An underscore prefix on an unused
universally quantified binder retains the same P/E sort. Each universally quantified component
states a proved part of the same clause; no component is a premise. -/
@[clause "10.28" 3]
theorem result_10_28_clause_3_L41 {Ω : Type*} [MeasurableSpace Ω]
    {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (z : Ω) (i j : Fin N)
    {H Wlow χ : ℝ} (hH : 0 ≤ H)
    (reserve : ∀ s ∈ Icc 0 H,
      nativeWriterLoss (E.supportHistory z) i j s*Wlow ≤ 
        nativeWriterForcing (E.supportHistory z) i j s)
    (hnoise : ∀ s ∈ Icc 0 H,|(E.supportHistory z).driver s.toNNReal (.inl (i,j))| ≤ χ) :
    let G := E.supportHistory z
    G.W H i j-G.W 0 i j ≥ (Wlow-G.W 0 i j)*
      (1-Real.exp (-∫ s in (0:ℝ)..H,nativeWriterLoss G i j s))-2*χ := by
  exact MindFormal.Concepts.native_writer_growth E z i j hH reserve hnoise

/-- 10.28, clause 4; ORDER L41. BF2.3 exactly compares relative feedback charge; matched-pattern
clipped displacement and the positive diminishing partial scale derivative follow. Scope: the
complete entry conditions; no additional held part. complete_relative_pull: P: P0 P1 L0 L1, b
p g. E: hP0, hP1, hL0, hL1. The complete typed inventory and scope are on L41.md. U: none. An
underscore prefix on an unused universally quantified binder retains the same P/E sort. Each
universally quantified component states a proved part of the same clause; no component is a
premise. -/
@[clause "10.28" 4]
theorem result_10_28_clause_4_L41 {P0 P1 L0 L1 : ℝ} (hP0 : 0<P0) (hP1 : 0<P1)
    (hL0 : 0 ≤ L0) (hL1 : 0 ≤ L1) (b p g : ℝ) :
    let v0 := L0/(P0+L0)
    let v1 := L1/(P1+L1)
    (v0<v1 ↔ L0/P0<L1/P1) ∧
    (L0/P0 ≤ L1/P1 →
      |max ((1-v0)*b+v0*p-g) 0-max (b-g) 0| ≤
        |max ((1-v1)*b+v1*p-g) 0-max (b-g) 0|) ∧
    (∀ shape z : ℝ,0<shape → 0 ≤ z →
      HasDerivAt (fun q : ℝ ↦ q*shape/(P0+q*shape)) (P0*shape/(P0+z*shape)^2) z ∧
        0<P0*shape/(P0+z*shape)^2 ∧ z*shape/(P0+z*shape)<1 ∧
        (∀ y,z ≤ y → P0*shape/(P0+y*shape)^2 ≤ P0*shape/(P0+z*shape)^2)) := by
  exact MindFormal.Concepts.complete_relative_pull hP0 hP1 hL0 hL1 b p g

/-- 10.28, clause 5; ORDER L41. The constructed zero-row full-II training reference, every
positive-coordinate saturation and the matched-read saturating fraction, at arbitrary gain
dose. Scope: the named held comparison. complete_training_dose: P: C, [Fintype C], presence
activity, β drive receiver, M, H. E: hM, hL. The complete typed inventory and scope are on
L41.md. U: none. An underscore prefix on an unused universally quantified binder retains the
same P/E sort. Each universally quantified component states a proved part of the same clause;
no component is a premise. -/
@[clause "10.28" 5]
theorem result_10_28_clause_5_L41 {C : Type*} [Fintype C]
    (presence activity : C → ℝ) (β drive receiver : ℝ)
    (M : ℝ → ℝ) {H : ℝ} (hM : IntervalIntegrable M volume 0 H)
    (hL : 0<(1-β)*(∑ k,presence k*activity k)+β*receiver) :
    let L := (1-β)*(∑ k,presence k*activity k)+β*receiver
    let F := (1-β)*drive+β*receiver
    (∀ j,trainingDoseRow presence activity β drive receiver M 0 j=0) ∧
    (∀ j,trainingDoseRow presence activity β drive receiver M H j=
      ∫ s in (0:ℝ)..H,M s*((1-β)*presence j*
        (drive-∑ k,trainingDoseRow presence activity β drive receiver M s k*activity k)+
        β*receiver*(presence j-trainingDoseRow presence activity β drive receiver M s j))) ∧
    (∀ j,0<presence j*F/L →
      StrictMono (fun D : ℝ ↦ presence j*F/L*(1-Real.exp (-L*D))) ∧
      (∀ D ∈ Ici (0:ℝ),presence j*F/L*(1-Real.exp (-L*D)) ∈ Ico (0:ℝ) (presence j*F/L)) ∧
      Tendsto (fun D : ℝ ↦ presence j*F/L*(1-Real.exp (-L*D))) atTop (𝓝 (presence j*F/L))) ∧
    (∀ P A : ℝ,0<P → 0<A →
      StrictMonoOn (fun D : ℝ ↦ A*(1-Real.exp (-L*D))/(P+A*(1-Real.exp (-L*D)))) (Ici 0) ∧
      (∀ D ∈ Ici (0:ℝ),A*(1-Real.exp (-L*D))/(P+A*(1-Real.exp (-L*D))) ∈ Ico 0 (A/(P+A))) ∧
      Tendsto (fun D : ℝ ↦ A*(1-Real.exp (-L*D))/(P+A*(1-Real.exp (-L*D))))
        atTop (𝓝 (A/(P+A)))) := by
  exact MindFormal.Concepts.complete_training_dose presence activity β drive receiver M hM hL

/-- 10.28, clause 6; ORDER L41. The source's admitted positive-coactivity control has drift one
half at zero and minus three halves at weight two. Scope: the complete entry conditions; no
additional held part. learning_control_states_physical: P: w V. E: none.
coactivity_surprise_controls: P: none. E: none. The complete typed inventory and scope are on
L41.md. U: none. An underscore prefix on an unused universally quantified binder retains the
same P/E sort. Each universally quantified component states a proved part of the same clause;
no component is a premise. -/
@[clause "10.28" 6]
theorem result_10_28_clause_6_L41 :
    (∀ (w V : ℝ),
      PhysicalMindState (coactiveState w V) ∧ PhysicalMindState (balancedControlState V)) ∧
    (InstanceAdmission learningControl ∧
    assembledDrift learningControl.drift (fun _ ↦ 0) (fun _ ↦ 0)
      (coactiveState 0 0) (.inl (0,1))=1/2 ∧
    assembledDrift learningControl.drift (fun _ ↦ 0) (fun _ ↦ 0)
      (coactiveState 2 0) (.inl (0,1))= -3/2 ∧
    assembledDrift learningControl.drift (fun _ ↦ 0) (fun _ ↦ 0)
      (coactiveState 2 1) (.inl (0,1))= -3) := by
  exact ⟨@MindFormal.Concepts.learning_control_states_physical,
    @MindFormal.Concepts.coactivity_surprise_controls⟩

/-- 10.28, clause 7; ORDER L41. In the source's admitted weight-two state, increasing actual
surprise increases gain and changes the negative drift from minus three halves to minus three.
Scope: the complete entry conditions; no additional held part.
learning_control_states_physical: P: w V. E: none. coactivity_surprise_controls: P: none. E:
none. The complete typed inventory and scope are on L41.md. U: none. An underscore prefix on
an unused universally quantified binder retains the same P/E sort. Each universally quantified
component states a proved part of the same clause; no component is a premise. -/
@[clause "10.28" 7]
theorem result_10_28_clause_7_L41 :
    (∀ (w V : ℝ),
      PhysicalMindState (coactiveState w V) ∧ PhysicalMindState (balancedControlState V)) ∧
    (InstanceAdmission learningControl ∧
    assembledDrift learningControl.drift (fun _ ↦ 0) (fun _ ↦ 0)
      (coactiveState 0 0) (.inl (0,1))=1/2 ∧
    assembledDrift learningControl.drift (fun _ ↦ 0) (fun _ ↦ 0)
      (coactiveState 2 0) (.inl (0,1))= -3/2 ∧
    assembledDrift learningControl.drift (fun _ ↦ 0) (fun _ ↦ 0)
      (coactiveState 2 1) (.inl (0,1))= -3) := by
  exact ⟨@MindFormal.Concepts.learning_control_states_physical,
    @MindFormal.Concepts.coactivity_surprise_controls⟩

/-- 10.28, clause 8; ORDER L41. In the source's admitted full-pool controls the larger return
column has the smaller useful fraction when the remaining pool rises faster. Scope: the
complete entry conditions; no additional held part. learning_control_states_physical: P: w V.
E: none. native_feedback_pool_control: P: none. E: none. The complete typed inventory and
scope are on L41.md. U: none. An underscore prefix on an unused universally quantified binder
retains the same P/E sort. Each universally quantified component states a proved part of the
same clause; no component is a premise. -/
@[clause "10.28" 8]
theorem result_10_28_clause_8_L41 :
    (∀ (w V : ℝ),
      PhysicalMindState (coactiveState w V) ∧ PhysicalMindState (balancedControlState V)) ∧
    (InstanceAdmission learningControl ∧
    assembledInputs learningControl.drift (fun _ ↦ 0) (fun _ ↦ 0)
      (coactiveState 1 0)=(![1,0] : Fin 2 → ℝ) ∧
    assembledInputs learningControl.drift (![0,3]) (fun _ ↦ 0)
      (coactiveState 2 1)=(![2,3] : Fin 2 → ℝ) ∧
    normalizedTarget learningControl.activity.σ learningControl.activity.g
      (assembledInputs learningControl.drift (![0,3]) (fun _ ↦ 0) (coactiveState 2 1)) 0<
    normalizedTarget learningControl.activity.σ learningControl.activity.g
      (assembledInputs learningControl.drift (fun _ ↦ 0) (fun _ ↦ 0) (coactiveState 1 0)) 0) := by
  exact ⟨@MindFormal.Concepts.learning_control_states_physical,
    @MindFormal.Concepts.native_feedback_pool_control⟩

/-- 10.28, clause 9; ORDER L41. The same admitted controls also raise actual surprise and gain
while the feedback target falls. Scope: the complete entry conditions; no additional held
part. learning_control_states_physical: P: w V. E: none. native_feedback_pool_control: P:
none. E: none. The complete typed inventory and scope are on L41.md. U: none. An underscore
prefix on an unused universally quantified binder retains the same P/E sort. Each universally
quantified component states a proved part of the same clause; no component is a premise. -/
@[clause "10.28" 9]
theorem result_10_28_clause_9_L41 :
    (∀ (w V : ℝ),
      PhysicalMindState (coactiveState w V) ∧ PhysicalMindState (balancedControlState V)) ∧
    (InstanceAdmission learningControl ∧
    assembledInputs learningControl.drift (fun _ ↦ 0) (fun _ ↦ 0)
      (coactiveState 1 0)=(![1,0] : Fin 2 → ℝ) ∧
    assembledInputs learningControl.drift (![0,3]) (fun _ ↦ 0)
      (coactiveState 2 1)=(![2,3] : Fin 2 → ℝ) ∧
    normalizedTarget learningControl.activity.σ learningControl.activity.g
      (assembledInputs learningControl.drift (![0,3]) (fun _ ↦ 0) (coactiveState 2 1)) 0<
    normalizedTarget learningControl.activity.σ learningControl.activity.g
      (assembledInputs learningControl.drift (fun _ ↦ 0) (fun _ ↦ 0) (coactiveState 1 0)) 0) := by
  exact ⟨@MindFormal.Concepts.learning_control_states_physical,
    @MindFormal.Concepts.native_feedback_pool_control⟩

/-- 10.28, clause 10; ORDER L41. The source's zero-II-balance state is physical and coactive, yet
its full activity drift is nonzero. Scope: the complete entry conditions; no additional held
part. learning_control_states_physical: P: w V. E: none. coactivity_not_balance: P: V. E:
none. The complete typed inventory and scope are on L41.md. U: none. An underscore prefix on
an unused universally quantified binder retains the same P/E sort. Each universally quantified
component states a proved part of the same clause; no component is a premise. -/
@[clause "10.28" 10]
theorem result_10_28_clause_10_L41 :
    (∀ (w V : ℝ),
      PhysicalMindState (coactiveState w V) ∧ PhysicalMindState (balancedControlState V)) ∧
    (∀ (V : ℝ),
      InstanceAdmission learningControl ∧
      (∀ i j,assembledDrift learningControl.drift (fun _ ↦ 0) (fun _ ↦ 0)
        (balancedControlState V) (.inl (i,j))=0) ∧
      assembledDrift learningControl.drift (fun _ ↦ 0) (fun _ ↦ 0)
        (balancedControlState V) (.inr (.inl 0))= -57/70) := by
  exact ⟨@MindFormal.Concepts.learning_control_states_physical,
    @MindFormal.Concepts.coactivity_not_balance⟩

/-- 10.28, clause 12; ORDER L41. At the source's relation-balanced physical state, nonzero
surprise produces a nonzero full value drift. Scope: the complete entry conditions; no
additional held part. learning_control_states_physical: P: w V. E: none. surprise_not_balance:
P: none. E: none. The complete typed inventory and scope are on L41.md. U: none. An underscore
prefix on an unused universally quantified binder retains the same P/E sort. Each universally
quantified component states a proved part of the same clause; no component is a premise. -/
@[clause "10.28" 12]
theorem result_10_28_clause_12_L41 :
    (∀ (w V : ℝ),
      PhysicalMindState (coactiveState w V) ∧ PhysicalMindState (balancedControlState V)) ∧
    (InstanceAdmission learningControl ∧
    (∀ i j,assembledDrift learningControl.drift (fun _ ↦ 0) (fun _ ↦ 0)
      (balancedControlState 1) (.inl (i,j))=0) ∧
    assembledResidual learningControl.drift (fun _ ↦ 0) (balancedControlState 1) () 0= -1 ∧
    assembledDrift learningControl.drift (fun _ ↦ 0) (fun _ ↦ 0)
      (balancedControlState 1) (.inr (.inr (.inl (0,0,()))))= -1) := by
  exact ⟨@MindFormal.Concepts.learning_control_states_physical,
    @MindFormal.Concepts.surprise_not_balance⟩

end
end MindFormal

namespace MindFormal

/-- 10.20.1; ORDER L67. P: full original experiment family, finite common feature map/counts,
complete banks, common learned anchors and seven-point coding. E: the source learned-input
residual, positive full-pool/branch/signed support margins, sustained full-target aperture,
carried starts, raw-receiver calibration, complete coefficient/loading/input/read bounds and
finite rating gap. Each activity and native-mean step is derived. Holds are confined to the
declared calibration comparison; the actual mind continues all writers, native focus and
returns. See Chapters/L67.md for the exhaustive source and hypothesis inventory. -/
@[clause "10.20" 1]
theorem result_10_20_familiar_ratings_L67 :
    (type_of% @Concepts.GradedOddness.familiar_input_order) ∧
    (type_of% @Concepts.GradedOddness.familiar_reference_support) ∧
    (type_of% @Concepts.GradedOddness.durable_reference_gap) ∧
    (type_of% @Concepts.GradedOddness.durable_native_ratings) :=
  ⟨@Concepts.GradedOddness.familiar_input_order,
    @Concepts.GradedOddness.familiar_reference_support,
    @Concepts.GradedOddness.durable_reference_gap,
    @Concepts.GradedOddness.durable_native_ratings⟩

/-- 10.20.2; ORDER L67. P only: a completed Brownian ground. The admitted fifteen-content bank,
common scale, feature/category and independent definition/YES routes, positive innovations,
unequal value rates and returned primary input are constructed. Native rating bins are 2 and
5, both membership reports are YES, and the common failure bill is below one millionth. No
enclosure, reference winner or native event is supplied. See Chapters/L67.md for the
exhaustive source and hypothesis inventory. -/
@[clause "10.20" 2]
theorem result_10_20_odd_pair_L67 :
    (type_of% @Concepts.GradedOddness.odd_pair) ∧
    (type_of% @ReasoningPreparations.odd_routes) :=
  ⟨@Concepts.GradedOddness.odd_pair,
    @ReasoningPreparations.odd_routes⟩

/-- 10.20.3; ORDER L67. P: arbitrary complete support vectors or the original own-noise states. E:
positive pools and the named unclipped branches. Complete signed pool algebra retains all rows
and all moving fields. See Chapters/L67.md for the exhaustive source and hypothesis inventory. -/
@[clause "10.20" 3]
theorem result_10_20_signed_support_L67 :
    (type_of% @Concepts.GradedOddness.signed_support) ∧
    (type_of% @Concepts.GradedOddness.own_signed_support) :=
  ⟨@Concepts.GradedOddness.signed_support,
    @Concepts.GradedOddness.own_signed_support⟩

/-- 10.20.4; ORDER L67. P: original finite experiment family, horizons, common probability ground
and total seven-point read. E: full source stream/start/coefficient/loading/clearance/native
margins. The own-noise event, native records, six-point mean bound and paid strict ordering
are conclusions. See Chapters/L67.md for the exhaustive source and hypothesis inventory. -/
@[clause "10.20" 4]
theorem result_10_20_rating_margin_L67 :
    (type_of% @Concepts.GradedOddness.rating_transfer) :=
  @Concepts.GradedOddness.rating_transfer

/-- 10.20.5; ORDER L67. P: the original family and independent membership output content. E: its
own complete source stream/start/coefficient/loading/read margins. Every membership record and
their joint agreement probability are derived separately from the rating route. See
Chapters/L67.md for the exhaustive source and hypothesis inventory. -/
@[clause "10.20" 5]
theorem result_10_20_membership_margin_L67 :
    (type_of% @Concepts.GradedOddness.membership_transfer) :=
  @Concepts.GradedOddness.membership_transfer

end MindFormal


namespace MindFormal
noncomputable section

/-- 10.10 entry only; L79. P: an ordered index type, extended nonnegative arrival
 times, a probability space and arbitrary events. E: fast/actual/slow time order,
 the split time bounded by the horizon, and event inclusions on a common good
 event. Priority gives strict tests against earlier rivals and weak tests against
 later rivals; the nonexclusive tests are all weak. One failure is paid. Zero
 times, ties and zero horizons are retained. Independent Stieltjes evaluation,
 actual scalar-reference attachment and the probability split bound remain U;
 this event arithmetic does not close clause 8 or acquired clause 11. -/
@[clause "10.10"]
theorem result_10_10_priority_events_L79 :
    (type_of% @Concepts.L79.exclusive_iff_priority) ∧
    (type_of% @Concepts.L79.exclusive_brackets) ∧
    (type_of% @Concepts.L79.nonexclusive_brackets) ∧
    (type_of% @Concepts.L79.probability_brackets) ∧
    (type_of% @Concepts.L79.split_event) :=
  ⟨@Concepts.L79.exclusive_iff_priority, @Concepts.L79.exclusive_brackets,
    @Concepts.L79.nonexclusive_brackets, @Concepts.L79.probability_brackets,
    @Concepts.L79.split_event⟩

/-- 10.12 clause 7; L79. P: finite real row matrices and episode types, a frequency
 parameter, all query activities, drive including value effects, residue, the
 nonnegative input transform and a positive pool floor. E: differentiable full
 averaged row matrices/sources, invertibility at the parameter, differentiable
 query fields and transform at every complete input; target derivatives require
 a branch away from clipping equality. Every equilibrium row derivative and
 every transformed share derivative is derived, including all rivals and query
 fields. The finite episode adapter computes both II writers from declared
 differentiable masses, gains, presences, activities and drives. The worked
 two-episode averaged case has positive masses at frequency 1/2, equilibrium
 1+frequency and share/positive-target derivative 4/25. This is the named averaged
 comparison, with its smooth branch conditions; it does not identify a noisy
 mean, supply a finite-calendar averaging price or assert beneficial frequency
 effects for arbitrary learning or passage experiments. -/
@[clause "10.12" 7]
theorem result_10_12_clause_7_L79 :
    (type_of% @Concepts.L79.averaged_full_derivative) ∧
    (type_of% @Concepts.L79.episode_writer_identity) ∧
    (type_of% @Concepts.L79.episode_equilibrium_derivative) ∧
    (type_of% @Concepts.L79.averaged_frequency_case) ∧
    (type_of% @Concepts.L79.averaged_frequency_query_case) ∧
    (type_of% @Concepts.L79.transformed_frequency_case) :=
  ⟨@Concepts.L79.averaged_full_derivative, @Concepts.L79.episode_writer_identity,
    @Concepts.L79.episode_equilibrium_derivative,
    @Concepts.L79.averaged_frequency_case, @Concepts.L79.averaged_frequency_query_case,
    @Concepts.L79.transformed_frequency_case⟩

/-- 10.17 entry only; L79. P: two complete physical global runs, their native
 gain, full both-writer coefficients and actual innovations. E: a nonnegative
 horizon/damping cap, positive gain gap and baseline bracket, arbitrary signed
 remainder allowance zeta, nonnegative bounded gain, zero entering difference,
 full path coefficient bounds and a cumulative innovation allowance. The signed
 clamped bound follows for either direction, including negative zeta and zero
 damping; forcing and damping integrability are derived from the native world.
 The sign parameter gives the reverse with the same damping. A strict endpoint
 sign additionally needs a positive final lower bound. The numerical negative
 zeta coefficient case is checked. The source's particular fully active native
 compatibility experiment is still U, so clause 6 receives no full tag. -/
@[clause "10.17"]
theorem result_10_17_clamped_native_partial_L79 :
    (type_of% @Concepts.L79.native_clamped_bound) ∧
    (type_of% @Concepts.L79.negative_zeta_coefficient_case) :=
  ⟨@Concepts.L79.native_clamped_bound, @Concepts.L79.negative_zeta_coefficient_case⟩

/-- 10.18 entry only; L79. P: two complete physical global runs and their actual
 writer innovations; the finite algebra uses the source mixed-writer beta.
 E: nonnegative entering signed difference, net forcing at least gamma>=0,
 damping in [0,L], horizon>=0 and the stated innovation allowance. The generic
 signed bound includes the retained entering term, reverse and L=0. Native
 integrability is derived. A zero-row matched positive seed/drive and positive
 gain/coactivity ranges derive the strict source direction; a blank return edge
 is positive when its complete surprise/receiver term is positive, with other
 learned links retained. A compatible acquired native seed/return interval and
 its read battery remain U, so this is no full clause-5 construction. -/
@[clause "10.18"]
theorem result_10_18_native_seed_partial_L79 :
    (type_of% @Concepts.L79.native_signed_bound) ∧
    (type_of% @Concepts.L79.zero_row_seed_direction) ∧
    (type_of% @Concepts.L79.blank_return_direction) :=
  ⟨@Concepts.L79.native_signed_bound, @Concepts.L79.zero_row_seed_direction,
    @Concepts.L79.blank_return_direction⟩

end
end MindFormal


namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- 10.11.3, L436, CC2.3 in the held scalar comparison specified by 10.11's
Claim/Boundary and the reached 11.11 SE7 martingale paragraph. P: H>0, nu>0,
chi>0, 0<epsilon<1/2, nonnegative entering activity, a probability ground with
its original scalar Brownian source, and a measurable continuous version of
that same centered chi-loaded source. The entering clearance is
alpha-start > B = sqrt(8 V log(2/epsilon)); it implies start<alpha. Targets
are nonnegative constants, as in the named action-independent, constant-gain,
no-primary-delivery, held value/input/attention scalar comparison. E: the
predictable integrand chi exp(nu*s), exact V=chi^2(exp(2nu H)-1)/(2nu), its
simultaneous original integral identity and exact path bracket; both signed
exponential tails; the actual integrating-factor reflection and its minimal
floor regulator; B and the positive deadline denominator d=1-exp(-nu H).
FeatureWidth.Claim derives both deadline implications at Tneed plus or minus B/d,
includes the entering AND endpoint maximum for the lower target, encloses
every intermediate-probability target in that open outer interval, and gives
its width 2B/d, its fixed-pool input-margin width 2 pool B/d and its linear
chi scaling. Pool width is an algebraic identity for every real pool, hence
in particular every positive held pool. U: none for this named scalar clause.
Boundary: this is a by-deadline raw-evocation probability, not a judgment or
endpoint membership probability. The outer interval need not consist of
intermediate probabilities; no inverse continuity or strictness (10.11.2)
is assumed. Variable pools require normalized margins. General loading and
continuing learning require CC1's independently paid full-state probability
envelopes; this held formula alone supplies no thin-margin actual-mind or
empirical typicality conclusion. No frozen-learning whole-mind experiment
or desired good event is supplied as a premise. -/
@[clause "10.11" 3]
theorem result_10_11_clause_3_L436 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : Unit → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
    {H : ℝ≥0} (hH : 0 < H) (ν : ℝ≥0) (hν : 0 < (ν : ℝ))
    {χ ε start α : ℝ} (hχ : 0 < χ) (hε : 0 < ε) (hε' : ε < 1/2)
    (hs : 0 ≤ start) (w : Ω → C(HorizonTime (H : ℝ),ℝ)) (hw : Measurable w)
    (he : ∀ᵐ ω ∂μ, ∀ t : HorizonTime (H : ℝ),
      w ω t = χ*(B () ⟨t,t.property.1⟩ ω-B () 0 ω))
    (hclear : FeatureWidth.allowance ν χ H ε < α-start) :
    FeatureWidth.Claim ν χ H ε start α (fun target ↦
      μ.real {ω | scalarHit α (scalarOU H.coe_nonneg ν target start (w ω))}) :=
  FeatureWidth.full_claim hB hH ν hν hχ hε hε' hs w hw he hclear

end
end MindFormal
