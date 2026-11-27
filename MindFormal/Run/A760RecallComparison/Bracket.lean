import MindFormal.Run.A760RecallComparison.Exact
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! G14's bracket on EQUATIONS' mind, for any activity loading. Target curves known at the probe
onset bound the actual full target before the first arrival on an enclosure event whose conditional
failure given the onset information is charged. The killed read's conditional probability then
lies between the comparisons' conditional passage probabilities, minus and plus that failure, and
always between the zero-target and the `1 - g` comparisons. Averaging over the actual preparations
gives the two-sided bound on the recall probability. -/

namespace MindFormal.A760RecallComparison
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld GivenCompleteHistory
open MindFormal.A699Shared MindFormal.A739PassageEvaluation
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Target curves known at the probe onset that bound the actual full target of the sought
content at every probe time before its first arrival, on the enclosure event `G`. -/
def ProbeEnclosure (a : A) (i : Fin (N a)) (p ℓ : ℝ≥0) (α : ℝ) (lo hi : Ω → ℝ → ℝ)
    (G : Set Ω) : Prop :=
  ∀ ω ∈ G, ∀ s : ℝ≥0, s ≤ ℓ → (∀ r : ℝ≥0, r < s → activity E.observed a (p + r) ω i < α) →
    lo ω s ≤ target E.observed a (p + s) ω i ∧ target E.observed a (p + s) ω i ≤ hi ω s

/-- The recall probability: the chance that the actual activity reaches `α` in the probe. -/
def probeRead (a : A) (i : Fin (N a)) (p ℓ : ℝ≥0) (α : ℝ) : ℝ :=
  μ.real (probeHit E a i p ℓ α)

omit [Fintype J] in
/-- The recall probability is the average over the actual preparations of the killed read, the
conditional probability of arrival given everything known at the onset. -/
theorem probeRead_eq_average (a : A) (i : Fin (N a)) (p ℓ : ℝ≥0) (α : ℝ) :
    probeRead E a i p ℓ α = ∫ ω, condProb (ℱ p) μ (probeHit E a i p ℓ α) ω ∂μ :=
  (integral_condProb (ℱ.le p) (probeHit_measurable E a i p ℓ α)).symm

omit [Fintype J] in
/-- The universal targets: the actual full target lies in `[0, 1 - g)` at every time. -/
theorem target_bounds (a : A) (i : Fin (N a)) (t : ℝ≥0) (ω : Ω) :
    0 ≤ target E.observed a t ω i ∧
      target E.observed a t ω i < 1 - (E.observed.member a).activity.g :=
  assembledTarget_bounds (E.observed.member a).drift _ _ _ i

omit [Fintype J] in
/-- G14's bracket, for any activity loading: almost surely the killed read lies between the lower
comparison's conditional passage probability minus the conditional failure and the upper
comparison's plus it, and within `[0, 1]`. -/
theorem probe_bracket (a : A) (i : Fin (N a))
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) (p ℓ : ℝ≥0) (α : ℝ)
    (lo hi : Ω → ℝ → ℝ) (hloi : ∀ ω, IntervalIntegrable (lo ω) volume 0 ℓ)
    (hhii : ∀ ω, IntervalIntegrable (hi ω) volume 0 ℓ)
    (hlom : StronglyMeasurable[(ℱ p).prod (borel ℝ)] (Function.uncurry lo))
    (hhim : StronglyMeasurable[(ℱ p).prod (borel ℝ)] (Function.uncurry hi))
    {G : Set Ω} (hG : MeasurableSet G) (hencl : ProbeEnclosure E a i p ℓ α lo hi G)
    {ε : Ω → ℝ} (hε : condProb (ℱ p) μ Gᶜ ≤ᵐ[μ] ε) :
    ∀ᵐ ω ∂μ, max 0 (condProb (ℱ p) μ (comparisonHit E a i p ℓ α lo hloi) ω - ε ω) ≤
        condProb (ℱ p) μ (probeHit E a i p ℓ α) ω ∧
      condProb (ℱ p) μ (probeHit E a i p ℓ α) ω ≤
        min 1 (condProb (ℱ p) μ (comparisonHit E a i p ℓ α hi hhii) ω + ε ω) := by
  have hd := probe_dynamics E a i hlo hup p ℓ
  refine condProb_bracket (ℱ.le p) (probeHit_measurable E a i p ℓ α)
    (comparisonHit_measurable E a i p ℓ α lo hloi hlom)
    (comparisonHit_measurable E a i p ℓ α hi hhii hhim) hG ?_ ?_ hε
  · filter_upwards [hd] with ω hω hL hGω
    exact (probe_prefix E a i p ℓ α (lo ω) (hi ω) (hloi ω) (hhii ω) ω hω
      (hencl ω hGω)).1 hL
  · filter_upwards [hd] with ω hω hP hGω
    exact (probe_prefix E a i p ℓ α (lo ω) (hi ω) (hloi ω) (hhii ω) ω hω
      (hencl ω hGω)).2 hP

/-- The zero target curve. -/
def zeroCurve : Ω → ℝ → ℝ := fun _ _ ↦ 0

/-- The constant target curve `1 - g`. -/
def ceilingCurve (a : A) : Ω → ℝ → ℝ := fun _ _ ↦ 1 - (E.observed.member a).activity.g

omit [Fintype J] in
/-- The universal comparisons: almost surely the killed read lies between the zero-target and the
`1 - g` comparisons' conditional passage probabilities, with no enclosure charge. -/
theorem probe_universal (a : A) (i : Fin (N a))
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) (p ℓ : ℝ≥0) (α : ℝ) :
    ∀ᵐ ω ∂μ, condProb (ℱ p) μ (comparisonHit E a i p ℓ α zeroCurve
        (fun _ ↦ intervalIntegrable_const)) ω ≤ condProb (ℱ p) μ (probeHit E a i p ℓ α) ω ∧
      condProb (ℱ p) μ (probeHit E a i p ℓ α) ω ≤
        condProb (ℱ p) μ (comparisonHit E a i p ℓ α (ceilingCurve E a)
          (fun _ ↦ intervalIntegrable_const)) ω := by
  have hε : condProb (ℱ p) μ univᶜ ≤ᵐ[μ] (fun _ ↦ (0 : ℝ)) := by
    refine ae_of_all _ fun ω ↦ le_of_eq ?_
    simp [condProb, compl_univ]
  have h := probe_bracket E a i hlo hup p ℓ α zeroCurve (ceilingCurve E a)
    (fun _ ↦ intervalIntegrable_const) (fun _ ↦ intervalIntegrable_const)
    stronglyMeasurable_const stronglyMeasurable_const MeasurableSet.univ
    (fun ω _ s _ _ ↦ ⟨(target_bounds E a i _ ω).1, (target_bounds E a i _ ω).2.le⟩) hε
  filter_upwards [h] with ω hω
  simp only [sub_zero, add_zero] at hω
  exact ⟨(le_max_right _ _).trans hω.1, hω.2.trans (min_le_right _ _)⟩

omit [Fintype J] in
/-- The averaged bracket, (RC1.4): the recall probability lies between the average over the actual
preparations of `max(𝔉[0], [𝔉[lo] - ε]₊)` and of `min(𝔉[1-g], 𝔉[hi] + ε, 1)`, each `𝔉` the
comparison's conditional passage probability at the preparation. -/
theorem probe_average_bracket (a : A) (i : Fin (N a))
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) (p ℓ : ℝ≥0) (α : ℝ)
    (lo hi : Ω → ℝ → ℝ) (hloi : ∀ ω, IntervalIntegrable (lo ω) volume 0 ℓ)
    (hhii : ∀ ω, IntervalIntegrable (hi ω) volume 0 ℓ)
    (hlom : StronglyMeasurable[(ℱ p).prod (borel ℝ)] (Function.uncurry lo))
    (hhim : StronglyMeasurable[(ℱ p).prod (borel ℝ)] (Function.uncurry hi))
    {G : Set Ω} (hG : MeasurableSet G) (hencl : ProbeEnclosure E a i p ℓ α lo hi G)
    {ε : Ω → ℝ} (hεm : StronglyMeasurable[ℱ p] ε) (hε : condProb (ℱ p) μ Gᶜ ≤ᵐ[μ] ε) :
    let F := fun c hc ↦ condProb (ℱ p) μ (comparisonHit E a i p ℓ α c hc)
    let L := fun ω ↦ max (F zeroCurve (fun _ ↦ intervalIntegrable_const) ω)
      (max 0 (F lo hloi ω - ε ω))
    let U := fun ω ↦ min (F (ceilingCurve E a) (fun _ ↦ intervalIntegrable_const) ω)
      (min 1 (F hi hhii ω + ε ω))
    (∀ᵐ ω ∂μ, L ω ≤ condProb (ℱ p) μ (probeHit E a i p ℓ α) ω ∧
      condProb (ℱ p) μ (probeHit E a i p ℓ α) ω ≤ U ω) ∧
    ∫ ω, L ω ∂μ ≤ probeRead E a i p ℓ α ∧ probeRead E a i p ℓ α ≤ ∫ ω, U ω ∂μ := by
  intro F L U
  have hb := probe_bracket E a i hlo hup p ℓ α lo hi hloi hhii hlom hhim hG hencl hε
  have hu := probe_universal E a i hlo hup p ℓ α
  have hae : ∀ᵐ ω ∂μ, L ω ≤ condProb (ℱ p) μ (probeHit E a i p ℓ α) ω ∧
      condProb (ℱ p) μ (probeHit E a i p ℓ α) ω ≤ U ω := by
    filter_upwards [hb, hu] with ω hbω huω
    exact ⟨max_le huω.1 hbω.1, le_min huω.2 hbω.2⟩
  have hm (c : Ω → ℝ → ℝ) (hc) : StronglyMeasurable (F c hc) :=
    stronglyMeasurable_condExp.mono (ℱ.le p)
  have hεm' : StronglyMeasurable ε := hεm.mono (ℱ.le p)
  have hP0 := condProb_nonneg (m := ℱ p) (μ := μ) (probeHit E a i p ℓ α)
  have hP1 := condProb_le_one (μ := μ) (ℱ.le p) (probeHit_measurable E a i p ℓ α)
  have hLi : Integrable L μ := by
    refine Integrable.of_bound ?_ 1 ?_
    · exact ((hm _ _).sup ((stronglyMeasurable_const).sup ((hm _ _).sub hεm'))).aestronglyMeasurable
    · filter_upwards [hae, hP1, condProb_nonneg (m := ℱ p) (μ := μ) (comparisonHit E a i p ℓ α
        zeroCurve (fun _ ↦ intervalIntegrable_const))] with ω h h1 h0
      rw [Real.norm_eq_abs, abs_of_nonneg ((h0.trans (le_max_left _ _)))]
      exact h.1.trans h1
  have hUi : Integrable U μ := by
    refine Integrable.of_bound ?_ 1 ?_
    · exact ((hm _ _).inf ((stronglyMeasurable_const).inf ((hm _ _).add hεm'))).aestronglyMeasurable
    · filter_upwards [hae, hP0] with ω h h0
      rw [Real.norm_eq_abs, abs_of_nonneg (h0.trans h.2)]
      exact (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨hae, ?_, ?_⟩
  · exact le_real_of_le_condProb (ℱ.le p) (probeHit_measurable E a i p ℓ α) hLi
      (hae.mono fun _ h ↦ h.1)
  · exact real_le_of_condProb_le (ℱ.le p) (probeHit_measurable E a i p ℓ α) hUi
      (hae.mono fun _ h ↦ h.2)

/-- (RC1.4) at a constant activity-noise norm: the brackets are G10's exact passage function
`𝔉_ℓ[c](x)` (SE4–SE6) at the actual entering activity, conditionally at almost every preparation
and on average. -/
theorem probe_exact_bracket (a : A) (i : Fin (N a))
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) (p ℓ : ℝ≥0) (α : ℝ)
    (lo hi : Ω → ℝ → ℝ) (hloi : ∀ ω, IntervalIntegrable (lo ω) volume 0 ℓ)
    (hhii : ∀ ω, IntervalIntegrable (hi ω) volume 0 ℓ)
    (hlom : StronglyMeasurable[(ℱ p).prod (borel ℝ)] (Function.uncurry lo))
    (hhim : StronglyMeasurable[(ℱ p).prod (borel ℝ)] (Function.uncurry hi))
    {G : Set Ω} (hG : MeasurableSet G) (hencl : ProbeEnclosure E a i p ℓ α lo hi G)
    {ε : Ω → ℝ} (hεm : StronglyMeasurable[ℱ p] ε) (hε : condProb (ℱ p) μ Gᶜ ≤ᵐ[μ] ε)
    {χ : ℝ} (hχ : 0 < χ) (hn : ConstantNorm E a i χ) :
    let x := fun ω ↦ activity E.observed a p ω i
    let 𝔉 := fun (c : ℝ → ℝ) (hc : IntervalIntegrable c volume 0 ℓ) (x0 : ℝ) ↦
      actualPassage E a i ℓ c hc x0 α
    let L := fun ω ↦ max (𝔉 (fun _ ↦ 0) intervalIntegrable_const (x ω))
      (max 0 (𝔉 (lo ω) (hloi ω) (x ω) - ε ω))
    let U := fun ω ↦ min (𝔉 (fun _ ↦ 1 - (E.observed.member a).activity.g) intervalIntegrable_const
      (x ω)) (min 1 (𝔉 (hi ω) (hhii ω) (x ω) + ε ω))
    (∀ᵐ ω ∂μ, L ω ≤ condProb (ℱ p) μ (probeHit E a i p ℓ α) ω ∧
      condProb (ℱ p) μ (probeHit E a i p ℓ α) ω ≤ U ω) ∧
    ∫ ω, L ω ∂μ ≤ probeRead E a i p ℓ α ∧ probeRead E a i p ℓ α ≤ ∫ ω, U ω ∂μ := by
  intro x 𝔉 L U
  have hb := probe_average_bracket E a i hlo hup p ℓ α lo hi hloi hhii hlom hhim hG hencl hεm hε
  simp only at hb
  have e0 := condProb_comparison_exact E a i hχ hn p ℓ α zeroCurve
    (fun _ ↦ intervalIntegrable_const)
    stronglyMeasurable_const
  have e1 := condProb_comparison_exact E a i hχ hn p ℓ α lo hloi hlom
  have e2 := condProb_comparison_exact E a i hχ hn p ℓ α (ceilingCurve E a)
    (fun _ ↦ intervalIntegrable_const) stronglyMeasurable_const
  have e3 := condProb_comparison_exact E a i hχ hn p ℓ α hi hhii hhim
  have hL : (fun ω ↦ max (condProb (ℱ p) μ (comparisonHit E a i p ℓ α zeroCurve
      (fun _ ↦ intervalIntegrable_const)) ω) (max 0 (condProb (ℱ p) μ
        (comparisonHit E a i p ℓ α lo hloi) ω - ε ω))) =ᵐ[μ] L := by
    filter_upwards [e0, e1] with ω h0 h1
    simp only [L, 𝔉, x, h0, h1]
    rfl
  have hU : (fun ω ↦ min (condProb (ℱ p) μ (comparisonHit E a i p ℓ α (ceilingCurve E a)
      (fun _ ↦ intervalIntegrable_const)) ω) (min 1 (condProb (ℱ p) μ
        (comparisonHit E a i p ℓ α hi hhii) ω + ε ω))) =ᵐ[μ] U := by
    filter_upwards [e2, e3] with ω h2 h3
    simp only [U, 𝔉, x, h2, h3]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hb.1, hL, hU] with ω h hl hu
    rw [← hl, ← hu]
    exact h
  · rw [← integral_congr_ae hL]; exact hb.2.1
  · rw [← integral_congr_ae hU]; exact hb.2.2

/-- How the learned state enters the target bounds: the share `X/(X + G)` increases with the
useful support and decreases with the competing load, so certified support and load bounds give
`[X⁻/(X⁻ + G⁺) - g]₊ ≤ [X/(X + G) - g]₊ ≤ [X⁺/(X⁺ + G⁻) - g]₊`. -/
theorem share_target_bounds {X Xlo Xhi L Llo Lhi : ℝ} (hXlo : 0 ≤ Xlo) (hLlo : 0 < Llo)
    (hX : Xlo ≤ X ∧ X ≤ Xhi) (hL : Llo ≤ L ∧ L ≤ Lhi) (g : ℝ) :
    max (Xlo / (Xlo + Lhi) - g) 0 ≤ max (X / (X + L) - g) 0 ∧
      max (X / (X + L) - g) 0 ≤ max (Xhi / (Xhi + Llo) - g) 0 := by
  have hX0 : 0 ≤ X := hXlo.trans hX.1
  have hL0 : 0 < L := hLlo.trans_le hL.1
  have hLhi : 0 < Lhi := hL0.trans_le hL.2
  have hXhi : 0 ≤ Xhi := hX0.trans hX.2
  have h1 : Xlo / (Xlo + Lhi) ≤ X / (X + L) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [hX.1, hL.2, mul_nonneg hXlo hL0.le, mul_nonneg hX0 hLlo.le]
  have h2 : X / (X + L) ≤ Xhi / (Xhi + Llo) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [hX.2, hL.1, mul_nonneg hX0 hLlo.le, mul_nonneg hXhi hLlo.le]
  exact ⟨max_le_max (by linarith) le_rfl, max_le_max (by linarith) le_rfl⟩

/-- The sought content's transformed input, its useful support. -/
def usefulSupport (a : A) (t : ℝ≥0) (ω : Ω) (i : Fin (N a)) : ℝ :=
  support E.observed a t ω i

/-- The pool floor plus every competitor's transformed input, its competing load. -/
def competingLoad (a : A) (t : ℝ≥0) (ω : Ω) (i : Fin (N a)) : ℝ :=
  (E.observed.member a).activity.σ + ∑ j ∈ Finset.univ.erase i, support E.observed a t ω j

omit [Fintype J] in
/-- The actual full target is the clipped share of the useful support against the competing load. -/
theorem target_eq_share (a : A) (t : ℝ≥0) (ω : Ω) (i : Fin (N a)) :
    target E.observed a t ω i = max (usefulSupport E a t ω i /
      (usefulSupport E a t ω i + competingLoad E a t ω i) -
        (E.observed.member a).activity.g) 0 := by
  simp only [target, normalizedTarget, pool, usefulSupport, competingLoad]
  congr 3
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  ring

omit [Fintype J] in
/-- Certified support and load bounds known at the onset, holding before the first arrival on an
enclosure event, give a probe enclosure with RC1.4's target bounds. -/
theorem enclosure_of_support_load (a : A) (i : Fin (N a)) (p ℓ : ℝ≥0) (α : ℝ)
    (Xlo Xhi Llo Lhi : Ω → ℝ → ℝ) (hXlo : ∀ ω s, 0 ≤ Xlo ω s) (hLlo : ∀ ω s, 0 < Llo ω s)
    {G : Set Ω} (h : ∀ ω ∈ G, ∀ s : ℝ≥0, s ≤ ℓ →
      (∀ r : ℝ≥0, r < s → activity E.observed a (p + r) ω i < α) →
        (Xlo ω s ≤ usefulSupport E a (p + s) ω i ∧ usefulSupport E a (p + s) ω i ≤ Xhi ω s) ∧
        (Llo ω s ≤ competingLoad E a (p + s) ω i ∧ competingLoad E a (p + s) ω i ≤ Lhi ω s)) :
    ProbeEnclosure E a i p ℓ α
      (fun ω s ↦ max (Xlo ω s / (Xlo ω s + Lhi ω s) - (E.observed.member a).activity.g) 0)
      (fun ω s ↦ max (Xhi ω s / (Xhi ω s + Llo ω s) - (E.observed.member a).activity.g) 0) G := by
  intro ω hω s hs hb
  rw [target_eq_share]
  obtain ⟨hX, hL⟩ := h ω hω s hs hb
  exact share_target_bounds (hXlo ω s) (hLlo ω s) hX hL _

omit [Fintype J] in
/-- At awareness level zero, or below, the recall read and every comparison's conditional passage
probability are one: both bounds are one. -/
theorem probe_aware_one (a : A) (i : Fin (N a)) (p ℓ : ℝ≥0) {α : ℝ} (hα : α ≤ 0) :
    probeRead E a i p ℓ α = 1 ∧ (∀ᵐ ω ∂μ, condProb (ℱ p) μ (probeHit E a i p ℓ α) ω = 1) ∧
      ∀ (c : Ω → ℝ → ℝ) (hc : ∀ ω, IntervalIntegrable (c ω) volume 0 ℓ),
        StronglyMeasurable[(ℱ p).prod (borel ℝ)] (Function.uncurry c) →
        ∀ᵐ ω ∂μ, condProb (ℱ p) μ (comparisonHit E a i p ℓ α c hc) ω = 1 := by
  have hx0 : ∀ᵐ ω ∂μ, 0 ≤ activity E.observed a p ω i := by
    filter_upwards [E.observed.physical] with ω hω
    exact (hω a p).1 i
  have hone {S : Set Ω} (hS : MeasurableSet S) (h : ∀ᵐ ω ∂μ, ω ∈ S) :
      ∀ᵐ ω ∂μ, condProb (ℱ p) μ S ω = 1 := by
    have hu : condProb (ℱ p) μ univ = fun _ ↦ 1 := by
      simp only [condProb, indicator_univ]
      exact condExp_const (ℱ.le p) 1
    have hm := condProb_mono (m := ℱ p) (μ := μ) MeasurableSet.univ hS
      (h.mono fun ω hω _ ↦ hω)
    filter_upwards [hm, condProb_le_one (μ := μ) (ℱ.le p) hS] with ω h1 h2
    rw [hu] at h1
    exact le_antisymm h2 h1
  have hhit : ∀ᵐ ω ∂μ, ω ∈ probeHit E a i p ℓ α := by
    filter_upwards [hx0] with ω hω
    exact ⟨0, zero_le, by simpa using hα.trans hω⟩
  refine ⟨?_, hone (probeHit_measurable E a i p ℓ α) hhit, fun c hc hm ↦ ?_⟩
  · rw [probeRead, measureReal_congr (ae_eq_univ.mpr (ae_iff.mp hhit))]
    simp
  · refine hone (comparisonHit_measurable E a i p ℓ α c hc hm) ?_
    filter_upwards [hx0] with ω hω
    refine ⟨⟨0, le_rfl, ℓ.coe_nonneg⟩, ?_⟩
    rw [probeComparison, movingScalar_initial ℓ.coe_nonneg _ _ _ hω]
    exact hα.trans hω

end
end MindFormal.A760RecallComparison
