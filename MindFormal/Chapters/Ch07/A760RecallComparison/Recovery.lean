import MindFormal.Chapters.Ch07.A760RecallComparison.Spread
import MindFormal.Chapters.Ch07.ClauseProofs
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! G14's recovery comparison. Recall recovers after a delay at the criterion `π` exactly when the
actual recall probability reaches `π`; RC1.4's lower certificate reaching `π` proves recovery, its
upper certificate below `π` throughout a set of delays proves no recovery anywhere on it, and a
failed lower certificate alone proves nothing, since a valid certificate is zero. On the reference
of the native member, recall returns exactly when RC2.4's complete probe margin is nonnegative,
and the former weight returns exactly under RC5.8's net-write condition. -/

namespace MindFormal.A760RecallComparison
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld GivenCompleteHistory
open MindFormal.A699Shared MindFormal.A739PassageEvaluation
open scoped NNReal ENNReal

/-- The criterion's logic for any certificates: a lower certificate at or above `π` proves
recovery; an upper certificate below `π` throughout a set of delays proves no recovery anywhere on
it. -/
theorem criterion_of_certificates {𝒟 : Type*} (F L U : 𝒟 → ℝ) (π : ℝ)
    (h : ∀ d, L d ≤ F d ∧ F d ≤ U d) :
    (∀ d, π ≤ L d → π ≤ F d) ∧ ∀ D : Set 𝒟, (∀ d ∈ D, U d < π) → ∀ d ∈ D, ¬ π ≤ F d :=
  ⟨fun d hd ↦ hd.trans (h d).1, fun _ hD d hd hπ ↦ absurd ((hπ.trans (h d).2).trans_lt (hD d hd))
    (lt_irrefl _)⟩

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

omit [Fintype J] in
/-- A failed lower certificate is not a no-recovery proof: with the enclosure event empty and the
failure one, RC1.4's lower certificate is a valid certificate and equals zero, below every
positive criterion, at every delay, whether or not recall recovers. -/
theorem lower_certificate_trivial
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) (a : A)
    (i : Fin (N a)) (p ℓ : ℝ≥0) (α : ℝ) (lo hi : Ω → ℝ → ℝ)
    (hloi : ∀ ω, IntervalIntegrable (lo ω) volume 0 ℓ)
    (hlom : StronglyMeasurable[(ℱ p).prod (borel ℝ)] (Function.uncurry lo)) :
    ProbeEnclosure E a i p ℓ α lo hi ∅ ∧ condProb (ℱ p) μ ∅ᶜ ≤ᵐ[μ] (fun _ ↦ (1 : ℝ)) ∧
      ∫ ω, max 0 (condProb (ℱ p) μ (comparisonHit E a i p ℓ α lo hloi) ω - 1) ∂μ = 0 := by
  refine ⟨fun ω hω ↦ absurd hω (notMem_empty ω), ?_, ?_⟩
  · rw [compl_empty]
    exact condProb_le_one (μ := μ) (ℱ.le p) MeasurableSet.univ
  · rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_]
    · simp
    · filter_upwards [condProb_le_one (μ := μ) (ℱ.le p)
        (comparisonHit_measurable E a i p ℓ α lo hloi hlom)] with ω hω
      exact max_eq_left (by linarith [hω])

/-- RC2.4 on any continuing reference of a drift: over the probe the reference activity is the
exact convolution of the complete share target, and it reaches `α` exactly when the complete probe
margin is nonnegative. -/
theorem reference_recall {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0} (R : LearningReference d H) (i : Fin N)
    {α p ℓ : ℝ} (hp : 0 ≤ p) (hℓ : 0 ≤ ℓ) (hpℓ : p + ℓ ≤ H) :
    (∀ τ ∈ Icc 0 ℓ, mindActivity (R.path.IccExtend H.coe_nonneg (p + τ)) i =
      Real.exp (-d.activity.ν * τ) * mindActivity (R.path.IccExtend H.coe_nonneg p) i +
      d.activity.ν * ∫ u in (0:ℝ)..τ, Real.exp (-d.activity.ν * (τ - u)) *
        max (R.useful i (p + u) / (R.useful i (p + u) + R.rest i (p + u)) - d.activity.g) 0) ∧
    ((∃ τ ∈ Icc 0 ℓ, α ≤ mindActivity (R.path.IccExtend H.coe_nonneg (p + τ)) i) ↔
      0 ≤ R.probeMargin i α p ℓ) :=
  ⟨fun τ hτ ↦ R.activity_from i hp hτ.1 (by linarith [hτ.2]),
    (R.probeMargin_spec i α p ℓ hℓ).1⟩

/-- RC5.8 on any continuing reference of a regular drift, restarted at the end of cue-only
practice: the former weight is restored by `t` exactly when
`e^{-𝒬(t)}[W_post + ∫₀ᵗ e^{𝒬}𝔥] ≥ W_acq`; a lost weight is not restored where the net delay write is
nonpositive; a zero coefficient balance leaves the weight unchanged. -/
theorem reference_weight {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    {d : MindDriftData (Fin N) n T Λ} (hd : PhysicalCoefficientRegularity d) {H : ℝ≥0}
    (R : LearningReference d H) (i j : Fin N) {t : ℝ} (ht0 : 0 ≤ t) (htH : t ≤ H) (Wacq : ℝ) :
    let W := fun s ↦ mindRelation (R.path.IccExtend H.coe_nonneg s) i j
    let net := ∫ s in (0:ℝ)..t, Real.exp (R.linkDose i j s) *
      (R.linkForcing i j s - R.linkLoss i j s * W 0)
    (Wacq ≤ W t ↔ Wacq ≤ Real.exp (-R.linkDose i j t) *
      (W 0 + ∫ s in (0:ℝ)..t, Real.exp (R.linkDose i j s) * R.linkForcing i j s)) ∧
    (net ≤ 0 → W 0 < Wacq → W t < Wacq) ∧
    ((fun s ↦ R.linkForcing i j s - R.linkLoss i j s * W 0) =ᵐ[volume.restrict (Icc 0 t)] 0 →
      W t = W 0) := by
  intro W net
  have hf := R.link_formula hd i j ht0 htH
  have hn : W t - W 0 = Real.exp (-R.linkDose i j t) * net := R.link_net hd i j ht0 htH
  have hE := Real.exp_pos (-R.linkDose i j t)
  refine ⟨by rw [show W t = _ from hf], ?_, ?_⟩
  · intro hnet h0
    have := mul_nonpos_of_nonneg_of_nonpos hE.le hnet
    linarith
  · intro hz
    have hnet : net = 0 := by
      have : net = ∫ s in (0:ℝ)..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        rw [uIoc_of_le ht0]
        have hz' := (ae_restrict_iff' measurableSet_Icc).mp hz
        filter_upwards [hz'] with s hs hsI
        rw [hs ⟨hsI.1.le, hsI.2⟩, Pi.zero_apply, mul_zero]
      rw [this, intervalIntegral.integral_zero]
    rw [hnet, mul_zero] at hn
    linarith

omit [Fintype J] in
/-- RC2.4 on any continuing reference of the native member's drift. -/
theorem member_reference_recall
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) (a : A)
    {H : ℝ≥0} (R : LearningReference (E.observed.member a).drift H) (i : Fin (N a))
    {α p ℓ : ℝ} (hp : 0 ≤ p) (hℓ : 0 ≤ ℓ) (hpℓ : p + ℓ ≤ H) :
    let ν := (E.observed.member a).drift.activity.ν
    let g := (E.observed.member a).drift.activity.g
    (∀ τ ∈ Icc 0 ℓ, mindActivity (R.path.IccExtend H.coe_nonneg (p + τ)) i =
      Real.exp (-ν * τ) * mindActivity (R.path.IccExtend H.coe_nonneg p) i +
      ν * ∫ u in (0:ℝ)..τ, Real.exp (-ν * (τ - u)) *
        max (R.useful i (p + u) / (R.useful i (p + u) + R.rest i (p + u)) - g) 0) ∧
    ((∃ τ ∈ Icc 0 ℓ, α ≤ mindActivity (R.path.IccExtend H.coe_nonneg (p + τ)) i) ↔
      0 ≤ R.probeMargin i α p ℓ) :=
  reference_recall R i hp hℓ hpℓ

omit [Fintype J] in
/-- RC5.8 on any continuing reference of the native member's drift, whose regularity is the
member's admission. -/
theorem member_reference_weight
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) (a : A)
    {H : ℝ≥0} (R : LearningReference (E.observed.member a).drift H) (i j : Fin (N a)) {t : ℝ}
    (ht0 : 0 ≤ t) (htH : t ≤ H) (Wacq : ℝ) :
    let W := fun s ↦ mindRelation (R.path.IccExtend H.coe_nonneg s) i j
    let net := ∫ s in (0:ℝ)..t, Real.exp (R.linkDose i j s) *
      (R.linkForcing i j s - R.linkLoss i j s * W 0)
    (Wacq ≤ W t ↔ Wacq ≤ Real.exp (-R.linkDose i j t) *
      (W 0 + ∫ s in (0:ℝ)..t, Real.exp (R.linkDose i j s) * R.linkForcing i j s)) ∧
    (net ≤ 0 → W 0 < Wacq → W t < Wacq) ∧
    ((fun s ↦ R.linkForcing i j s - R.linkLoss i j s * W 0) =ᵐ[volume.restrict (Icc 0 t)] 0 →
      W t = W 0) :=
  reference_weight (E.admitted a).physical_regular R i j ht0 htH Wacq

omit [Fintype J] in
/-- Recovery at the criterion `π` over a family of delays, each a complete native experiment on
the same original ground with its own history, delay and probe: recovery at `d` is the actual recall
probability reaching `π`; RC1.4's averaged certificates (with the universal comparisons) bracket
it; a lower certificate at or above `π` proves recovery; an upper certificate below `π` throughout
a set of delays proves none on it. -/
theorem recovery_at_criterion {𝒟 : Type*}
    (E : 𝒟 → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) (a : A)
    (i : Fin (N a)) (hlo : ∀ d, ((E d).normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : ∀ d, ((E d).normal.range a).upper (.inr (.inl i)) = none) (p ℓ : 𝒟 → ℝ≥0) (α π : ℝ)
    (lo hi : 𝒟 → Ω → ℝ → ℝ) (hloi : ∀ d ω, IntervalIntegrable (lo d ω) volume 0 (ℓ d))
    (hhii : ∀ d ω, IntervalIntegrable (hi d ω) volume 0 (ℓ d))
    (hlom : ∀ d, StronglyMeasurable[(ℱ (p d)).prod (borel ℝ)] (Function.uncurry (lo d)))
    (hhim : ∀ d, StronglyMeasurable[(ℱ (p d)).prod (borel ℝ)] (Function.uncurry (hi d)))
    (G : 𝒟 → Set Ω) (hG : ∀ d, MeasurableSet (G d))
    (hencl : ∀ d, ProbeEnclosure (E d) a i (p d) (ℓ d) α (lo d) (hi d) (G d))
    (ε : 𝒟 → Ω → ℝ) (hεm : ∀ d, StronglyMeasurable[ℱ (p d)] (ε d))
    (hε : ∀ d, condProb (ℱ (p d)) μ (G d)ᶜ ≤ᵐ[μ] ε d) :
    let F := fun d ↦ probeRead (E d) a i (p d) (ℓ d) α
    let 𝔉 := fun d (c : Ω → ℝ → ℝ) (hc : ∀ ω, IntervalIntegrable (c ω) volume 0 (ℓ d)) ↦
      condProb (ℱ (p d)) μ (comparisonHit (E d) a i (p d) (ℓ d) α c hc)
    let L := fun d ↦ ∫ ω, max (𝔉 d zeroCurve (fun _ ↦ intervalIntegrable_const) ω)
      (max 0 (𝔉 d (lo d) (hloi d) ω - ε d ω)) ∂μ
    let U := fun d ↦ ∫ ω, min (𝔉 d (ceilingCurve (E d) a) (fun _ ↦ intervalIntegrable_const) ω)
      (min 1 (𝔉 d (hi d) (hhii d) ω + ε d ω)) ∂μ
    (∀ d, L d ≤ F d ∧ F d ≤ U d) ∧ (∀ d, π ≤ L d → π ≤ F d) ∧
      ∀ D : Set 𝒟, (∀ d ∈ D, U d < π) → ∀ d ∈ D, ¬ π ≤ F d := by
  intro F 𝔉 L U
  have h (d : 𝒟) : L d ≤ F d ∧ F d ≤ U d :=
    (probe_average_bracket (E d) a i (hlo d) (hup d) (p d) (ℓ d) α (lo d) (hi d) (hloi d)
      (hhii d) (hlom d) (hhim d) (hG d) (hencl d) (hεm d) (hε d)).2
  exact ⟨h, criterion_of_certificates F L U π h⟩

end
end MindFormal.A760RecallComparison
