import MindFormal.Run.A775KilledProbe.History
import MindFormal.Run.A760RecallComparison.Probe

set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

/-! The probe killed at first target awareness, and the complete-history recall product.

A probe of duration `ℓ` from the onset `p` is a segment whose record event is the target's arrival
by `ℓ` (`hitSet`, read from the record's path by L769's `recordArrival`). Its killed transition
`Q` keeps the paths with no hit while every coordinate moves normally on them (`killed`); its hit
transition is the rest (`hitTransition`); `1 - Q 1` is the success function (`success`). On the
actual continuation the record event is exactly L760's recall read (`cut_hit`).

Proved: the recall read given everything at the onset is the success function at the actual
complete information (`recall_conditional`), almost surely one on an initially aware target
(`success_aware`); the recall probability is the history product applied to the success function
and integrated against the entering law, RC1.3 (`recall_product`); and a second probe after a
specified intervening continuation, conditional on the first, is the product through the first
probe's hit transition, carrying the complete information after it, RC1.5 (`second_recall`). -/

namespace MindFormal.A775KilledProbe
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A699Shared A759CompleteRestart
  A769RestartConsumers A764RetentionMonotone A760RecallComparison GivenCompleteHistory
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- The probe's record event: content `i` of member `a` reaches `α` by elapsed time `ℓ`. -/
def hitSet (a : A) (i : Fin (N a)) (α : ℝ) (ℓ : ℝ≥0) : Set (ContRecord A N n V Λ) :=
  {ρ | recordArrival a i α ρ ≤ (ℓ : ℝ≥0∞)}

omit [Fintype A] [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] in
theorem hitSet_measurable [∀ a, Finite (V a)] [∀ a, Finite (Λ a)] (a : A) (i : Fin (N a)) (α : ℝ)
    (ℓ : ℝ≥0) :
    MeasurableSet (hitSet (n := n) (V := V) (Λ := Λ) a i α ℓ) :=
  measurableSet_le (recordArrival_measurable a i α) measurable_const

section Coupling
variable {memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
  {u : Program A N} {p ℓ : ℝ≥0}
  (P : WellPosed hB memb (afterRespond (n := n) (V := V) (Λ := Λ) u p)
    (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓ))
  (a : A) (i : Fin (N a)) (α : ℝ)

/-- The probe's killed transition `Q`: the complete information after the probe on the paths
with no hit, every coordinate moving normally on those paths. -/
def killed : Kernel (Info A N n V Λ) (Info A N n V Λ) :=
  kill (segment P) (hitSet_measurable a i α ℓ)

/-- The probe's hit transition `K - Q`: the complete information after the probe on the paths
that hit. -/
def hitTransition : Kernel (Info A N n V Λ) (Info A N n V Λ) :=
  hitPart (segment P) (hitSet_measurable a i α ℓ)

/-- The success function `1 - Q 1`. -/
def success (z : Info A N n V Λ) : ℝ := 1 - (killed P a i α z).real univ

instance hitTransition_finite : IsFiniteKernel (hitTransition P a i α) := by
  unfold hitTransition; infer_instance

theorem success_eq (z : Info A N n V Λ) :
    success P a i α z = (segment P z).real (hitSet a i α ℓ ×ˢ univ) :=
  one_sub_kill (segment P) (hitSet_measurable a i α ℓ) z

theorem hitTransition_le_one (z : Info A N n V Λ) : hitTransition P a i α z univ ≤ 1 :=
  hitPart_le_one _ _ z

theorem success_bounded : BoundedRead (success P a i α) := by
  refine ⟨measurable_const.sub (Kernel.measurable_coe _ MeasurableSet.univ).ennreal_toReal,
    1, fun z ↦ ?_⟩
  rw [success_eq, abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

/-- The killed transition and the hit transition make up the probe's state marginal. -/
theorem killed_add_hit (z : Info A N n V Λ) {S : Set (Info A N n V Λ)} (hS : MeasurableSet S) :
    killed P a i α z S + hitTransition P a i α z S = stateKernel (segment P) z S :=
  kill_add_hitPart _ _ z hS

theorem integral_success (z : Info A N n V Λ) :
    ∫ y, (hitSet a i α ℓ).indicator (1 : ContRecord A N n V Λ → ℝ) y.1 ∂(segment P z) =
      success P a i α z := by
  rw [success_eq]
  have he : (fun y : ContRecord A N n V Λ × Info A N n V Λ ↦
      (hitSet a i α ℓ).indicator (1 : ContRecord A N n V Λ → ℝ) y.1) =
      (hitSet a i α ℓ ×ˢ univ).indicator 1 := by
    funext y
    by_cases hy : y.1 ∈ hitSet a i α ℓ
    · simp [Set.indicator, hy]
    · simp [Set.indicator, hy]
  rw [he, integral_indicator_one ((hitSet_measurable a i α ℓ).prod MeasurableSet.univ)]

end Coupling

variable {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}

omit [Fintype J] in
/-- On the actual continuation after the onset the record event is L760's recall read. -/
theorem cut_hit (a : A) (i : Fin (N a)) (α : ℝ) (p ℓ : ℝ≥0) :
    contRecord (cutAt E p) ⁻¹' hitSet a i α ℓ = probeHit E a i p ℓ α := by
  ext ω
  simp only [mem_preimage, hitSet, mem_ofPred_eq, probeHit]
  rw [arrival_record, GivenHistoryRecords.arrival_le_iff]
  constructor
  · rintro ⟨t, ht, h⟩
    refine ⟨t.toNNReal, Real.toNNReal_le_iff_le_coe.mpr ht.2, ?_⟩
    simpa [GivenCompleteHistory.state, GivenCompleteHistory.activity, cutAt, cutObserved] using h
  · rintro ⟨s, hs, h⟩
    refine ⟨s, ⟨s.coe_nonneg, by exact_mod_cast hs⟩, ?_⟩
    simpa [GivenCompleteHistory.state, GivenCompleteHistory.activity, cutAt, cutObserved] using h

omit [Fintype J] in
/-- The recall read of a probe ending at `p + ℓ` is known at `p + ℓ`. -/
theorem probeHit_known (a : A) (i : Fin (N a)) (α : ℝ) (p ℓ : ℝ≥0) :
    MeasurableSet[ℱ (p + ℓ)] (probeHit E a i p ℓ α) := by
  have hσ := const_stopping (ℱ := ℱ) (Ω := Ω) p
  have hT := isStoppingTime_levelHit (GivenCompleteHistory.activity_adapted (cutAt E p) a i)
    (fun ω ↦ GivenCompleteHistory.activity_continuous (cutAt E p) a ω i) α
  have hm := hT.measurableSet_le ℓ
  have hF : cutFiltration hσ ℓ = ℱ (p + ℓ) := IsStoppingTime.measurableSpace_const ℱ (p + ℓ)
  rw [hF] at hm
  convert hm using 1
  ext ω
  simp only [probeHit, mem_ofPred_eq]
  rw [levelHit_le_iff (X := fun t ω ↦ GivenCompleteHistory.activity (cutAt E p) a t ω i) (ω := ω)
    (GivenCompleteHistory.activity_continuous (cutAt E p) a ω i)]
  exact Iff.rfl

variable (floor : A674GeneralNoise.FloorOnly E) {u : Program A N} (hu : Exogenous E u)
include floor hu

section Onset
variable {p ℓ : ℝ≥0}
  (P : WellPosed hB E.observed.member (afterRespond (n := n) (V := V) (Λ := Λ) u p)
    (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓ))
  (a : A) (i : Fin (N a)) (α : ℝ)

/-- On every event known at the onset, the recall read integrates to the success function at the
actual complete information. -/
theorem recall_setIntegral {F : Set Ω} (hF : MeasurableSet[ℱ p] F) :
    ∫ ω in F, (probeHit E a i p ℓ α).indicator 1 ω ∂μ =
      ∫ ω in F, success P a i α (info E.observed p ω) ∂μ := by
  have hg : Measurable fun q : Info A N n V Λ × (ContRecord A N n V Λ × Info A N n V Λ) ↦
      (hitSet a i α ℓ).indicator (1 : ContRecord A N n V Λ → ℝ) q.2.1 :=
    (measurable_const.indicator (hitSet_measurable a i α ℓ)).comp measurable_snd.fst
  have h := segment_setIntegral floor hu p ℓ P hF hg (C := 1) (fun q ↦ by
    by_cases hq : q.2.1 ∈ hitSet a i α ℓ <;> simp [Set.indicator, hq])
  have he : (probeHit E a i p ℓ α).indicator (1 : Ω → ℝ) =
      fun ω ↦ (hitSet a i α ℓ).indicator 1 (contRecord (cutAt E p) ω) := by
    rw [← cut_hit]
    funext ω
    by_cases hω : contRecord (cutAt E p) ω ∈ hitSet a i α ℓ <;> simp [Set.indicator, hω]
  simp only at h
  rw [he]
  exact h.trans (setIntegral_congr_fun ((ℱ.le p) _ hF) fun ω _ ↦ integral_success P a i α _)

/-- **The killed read.** Given everything at the onset, the recall read is the success function
`1 - Q 1` at the actual complete information. -/
theorem recall_conditional :
    μ[(probeHit E a i p ℓ α).indicator (fun _ ↦ (1 : ℝ)) | ℱ p] =ᵐ[μ]
      fun ω ↦ success P a i α (info E.observed p ω) := by
  have hm : MeasurableSet (probeHit E a i p ℓ α) := probeHit_measurable E a i p ℓ α
  have hs := success_bounded P a i α
  have hg : Measurable[ℱ p] fun ω ↦ success P a i α (info E.observed p ω) :=
    hs.1.comp (info_known E.observed p)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le p)
    ((integrable_const (1 : ℝ)).indicator hm) (fun s _ _ ↦ ?_) (fun F hF _ ↦ ?_)
    hg.aestronglyMeasurable).symm
  · exact (hs.integrable (μ.map (info E.observed p))).comp_measurable
      (info_measurable _ _) |>.integrableOn
  · exact (recall_setIntegral floor hu P a i α hF).symm

/-- **RC1.3 at the onset.** The recall probability is the success function integrated against
the actual law of the complete preparation. -/
theorem recall_at_onset :
    μ.real (probeHit E a i p ℓ α) =
      ∫ z, success P a i α z ∂(μ.map (info E.observed p)) := by
  have h := recall_setIntegral floor hu P a i α (F := univ) MeasurableSet.univ
  rw [integral_indicator_one (probeHit_measurable E a i p ℓ α)] at h
  simp only [Measure.restrict_univ] at h
  rw [h, integral_map (info_measurable _ _).aemeasurable
    (success_bounded P a i α).1.aestronglyMeasurable]

/-- **An initially aware target.** Almost surely, where the target is aware at the onset, the
success function at the actual complete information is one. -/
theorem success_aware :
    ∀ᵐ ω ∂μ, α ≤ activity E.observed a p ω i → success P a i α (info E.observed p ω) = 1 := by
  set A₀ := {ω | α ≤ activity E.observed a p ω i} with hA₀
  have hA : MeasurableSet[ℱ p] A₀ :=
    measurableSet_le measurable_const (activity_measurable_at E a i p)
  have hAm : MeasurableSet A₀ := (ℱ.le p) _ hA
  have hsub : A₀ ⊆ probeHit E a i p ℓ α := fun ω hω ↦ ⟨0, zero_le, by rw [add_zero]; exact hω⟩
  have hs := success_bounded P a i α
  have hle : ∀ z, success P a i α z ≤ 1 := fun z ↦ by
    rw [success_eq]; exact measureReal_le_one
  have hint : Integrable (fun ω ↦ success P a i α (info E.observed p ω)) μ :=
    (hs.integrable (μ.map (info E.observed p))).comp_measurable (info_measurable _ _)
  have h := recall_setIntegral floor hu P a i α hA
  have h1 : ∫ ω in A₀, (probeHit E a i p ℓ α).indicator 1 ω ∂μ = μ.real A₀ := by
    rw [integral_indicator_one (probeHit_measurable E a i p ℓ α), Measure.real,
      Measure.restrict_apply (probeHit_measurable E a i p ℓ α), inter_eq_right.mpr hsub]
    rfl
  have h0 : ∫ ω in A₀, (1 - success P a i α (info E.observed p ω)) ∂μ = 0 := by
    rw [integral_sub (integrable_const _) hint.integrableOn, setIntegral_const, ← h, h1,
      smul_eq_mul, mul_one, sub_self]
  have hz := (setIntegral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun ω ↦ sub_nonneg.mpr (hle _)) ((integrable_const _).sub hint).integrableOn).mp h0
  rw [Filter.EventuallyEq, ae_restrict_iff' hAm] at hz
  filter_upwards [hz] with ω hω hα
  have := hω hα
  simp only [Pi.zero_apply] at this
  linarith

end Onset

/-- **RC1.3, the complete-history product.** For an exogenous history ending at the onset, the
recall probability is the history's chronological product of complete transitions applied to the
probe's success function `1 - Q 1` and integrated against the complete entering law; equivalently
the success function integrated against the entering law carried by the history. -/
theorem recall_product {m : ℕ} (H : ExogenousHistory E u m) {ℓ : ℝ≥0}
    (P : WellPosed hB E.observed.member (afterRespond (n := n) (V := V) (Λ := Λ) u H.last)
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓ))
    (a : A) (i : Fin (N a)) (α : ℝ) :
    μ.real (probeHit E a i H.last ℓ α) =
        ∫ z, actUpTo H.factor m (success P a i α) z ∂(entering₀ E) ∧
      μ.real (probeHit E a i H.last ℓ α) =
        ∫ z, success P a i α z ∂(pushUpTo H.factor m (entering₀ E)) := by
  have h := recall_at_onset floor hu P a i α
  refine ⟨?_, by rw [h, ← history_law floor hu H le_rfl]; rfl⟩
  rw [integral_actUpTo _ _ (success_bounded P a i α), h, ← history_law floor hu H le_rfl]
  rfl

/-- **RC1.5, the second probe.** After the history, a first probe of duration `ℓ₁`, a specified
intervening continuation of duration `j` and a second probe of duration `ℓ₂`, the chance that both
probes hit is the history product applied to the first probe's hit transition, then the
intervening continuation, then the second probe's success function, integrated against the
entering law; the second recall conditional on the first is that over the first recall
probability (RC1.3). The first probe's hit transition carries the complete information after the
first probe on its hit paths, with every write, trace, value and clock of that test. -/
theorem second_recall {m : ℕ} (H : ExogenousHistory E u m) {ℓ₁ j ℓ₂ : ℝ≥0}
    (P₁ : WellPosed hB E.observed.member (afterRespond (n := n) (V := V) (Λ := Λ) u H.last)
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓ₁))
    (PJ : WellPosed hB E.observed.member
      (afterRespond (n := n) (V := V) (Λ := Λ) u (H.last + ℓ₁))
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) j))
    (P₂ : WellPosed hB E.observed.member
      (afterRespond (n := n) (V := V) (Λ := Λ) u (H.last + ℓ₁ + j))
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓ₂))
    (a : A) (i : Fin (N a)) (α : ℝ) :
    μ.real (probeHit E a i H.last ℓ₁ α ∩ probeHit E a i (H.last + ℓ₁ + j) ℓ₂ α) =
        ∫ z, actUpTo H.factor m (act (hitTransition P₁ a i α)
          (act (stateKernel (segment PJ)) (success P₂ a i α))) z ∂(entering₀ E) ∧
      (μ[|probeHit E a i H.last ℓ₁ α]).real (probeHit E a i (H.last + ℓ₁ + j) ℓ₂ α) =
        (∫ z, actUpTo H.factor m (act (hitTransition P₁ a i α)
          (act (stateKernel (segment PJ)) (success P₂ a i α))) z ∂(entering₀ E)) /
        ∫ z, actUpTo H.factor m (success P₁ a i α) z ∂(entering₀ E) := by
  have hH₁ : MeasurableSet[ℱ (H.last + ℓ₁)] (probeHit E a i H.last ℓ₁ α) :=
    probeHit_known a i α H.last ℓ₁
  have hH₁q : MeasurableSet[ℱ (H.last + ℓ₁ + j)] (probeHit E a i H.last ℓ₁ α) :=
    ℱ.mono le_self_add _ hH₁
  have hH₁m : MeasurableSet (probeHit E a i H.last ℓ₁ α) := probeHit_measurable E a i _ ℓ₁ α
  have hH₂m : MeasurableSet (probeHit E a i (H.last + ℓ₁ + j) ℓ₂ α) :=
    probeHit_measurable E a i _ ℓ₂ α
  have hs₂ := success_bounded P₂ a i α
  have hG : BoundedRead (act (stateKernel (segment PJ)) (success P₂ a i α)) := hs₂.act
  have hK : BoundedRead (act (hitTransition P₁ a i α)
      (act (stateKernel (segment PJ)) (success P₂ a i α))) :=
    boundedRead_act_sub _ (hitTransition_le_one P₁ a i α) hG
  have hJ : ∀ z, ∫ y, success P₂ a i α y.2 ∂(segment PJ z) =
      act (stateKernel (segment PJ)) (success P₂ a i α) z := fun z ↦ by
    rw [act, stateKernel, Kernel.map_apply _ measurable_snd,
      integral_map measurable_snd.aemeasurable hs₂.1.aestronglyMeasurable]
  -- the second probe, given everything at its onset
  have s1 : μ.real (probeHit E a i H.last ℓ₁ α ∩ probeHit E a i (H.last + ℓ₁ + j) ℓ₂ α) =
      ∫ ω in probeHit E a i H.last ℓ₁ α,
        success P₂ a i α (info E.observed (H.last + ℓ₁ + j) ω) ∂μ := by
    have h := recall_setIntegral floor hu P₂ a i α hH₁q
    rw [integral_indicator_one hH₂m, Measure.real, Measure.restrict_apply hH₂m] at h
    rw [Measure.real, inter_comm]
    exact h
  -- the intervening continuation, given everything at its onset
  have s2 : ∫ ω in probeHit E a i H.last ℓ₁ α,
        success P₂ a i α (info E.observed (H.last + ℓ₁ + j) ω) ∂μ =
      ∫ ω in probeHit E a i H.last ℓ₁ α,
        act (stateKernel (segment PJ)) (success P₂ a i α) (info E.observed (H.last + ℓ₁) ω) ∂μ := by
    have hg : Measurable fun q : Info A N n V Λ × (ContRecord A N n V Λ × Info A N n V Λ) ↦
        success P₂ a i α q.2.2 := hs₂.1.comp measurable_snd.snd
    obtain ⟨C, hC⟩ := hs₂.2
    have h := segment_setIntegral floor hu (H.last + ℓ₁) j PJ hH₁ hg (C := C) (fun q ↦ hC _)
    simpa only [hJ] using h
  -- the first probe, given everything at the onset
  have s3 : ∫ ω in probeHit E a i H.last ℓ₁ α,
        act (stateKernel (segment PJ)) (success P₂ a i α) (info E.observed (H.last + ℓ₁) ω) ∂μ =
      ∫ z, act (hitTransition P₁ a i α) (act (stateKernel (segment PJ)) (success P₂ a i α)) z
        ∂(μ.map (info E.observed H.last)) := by
    set G := act (stateKernel (segment PJ)) (success P₂ a i α) with hGdef
    have hg : Measurable fun q : Info A N n V Λ × (ContRecord A N n V Λ × Info A N n V Λ) ↦
        (hitSet a i α ℓ₁).indicator (1 : ContRecord A N n V Λ → ℝ) q.2.1 * G q.2.2 :=
      ((measurable_const.indicator (hitSet_measurable a i α ℓ₁)).comp measurable_snd.fst).mul
        (hG.1.comp measurable_snd.snd)
    obtain ⟨C, hC⟩ := hG.2
    have hb : ∀ q : Info A N n V Λ × (ContRecord A N n V Λ × Info A N n V Λ),
        |(hitSet a i α ℓ₁).indicator (1 : ContRecord A N n V Λ → ℝ) q.2.1 * G q.2.2| ≤ C := by
      intro q
      by_cases hq : q.2.1 ∈ hitSet a i α ℓ₁
      · simpa [Set.indicator, hq] using hC q.2.2
      · simp only [Set.indicator, hq, ite_false, zero_mul, abs_zero]
        exact (abs_nonneg _).trans (hC q.2.2)
    have h := segment_setIntegral floor hu H.last ℓ₁ P₁ (F := univ) MeasurableSet.univ hg hb
    simp only [Measure.restrict_univ] at h
    have hl : ∫ ω in probeHit E a i H.last ℓ₁ α, G (info E.observed (H.last + ℓ₁) ω) ∂μ =
        ∫ ω, (hitSet a i α ℓ₁).indicator (1 : ContRecord A N n V Λ → ℝ)
          (contRecord (cutAt E H.last) ω) * G (info E.observed (H.last + ℓ₁) ω) ∂μ := by
      rw [← integral_indicator hH₁m]
      congr 1
      funext ω
      have hc := congrArg (ω ∈ ·) (cut_hit (E := E) a i α H.last ℓ₁)
      simp only [mem_preimage] at hc
      by_cases hω : ω ∈ probeHit E a i H.last ℓ₁ α
      · have : contRecord (cutAt E H.last) ω ∈ hitSet a i α ℓ₁ := hc.mpr hω
        simp [Set.indicator, hω, this]
      · have : contRecord (cutAt E H.last) ω ∉ hitSet a i α ℓ₁ := fun h ↦ hω (hc.mp h)
        simp [Set.indicator, hω, this]
    rw [hl, h, integral_map (info_measurable _ _).aemeasurable hK.1.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    change _ = ∫ y, G y ∂(hitPart (segment P₁) (hitSet_measurable a i α ℓ₁) _)
    rw [integral_hitPart _ _ _ hG.1]
  have hnum : μ.real (probeHit E a i H.last ℓ₁ α ∩ probeHit E a i (H.last + ℓ₁ + j) ℓ₂ α) =
      ∫ z, actUpTo H.factor m (act (hitTransition P₁ a i α)
        (act (stateKernel (segment PJ)) (success P₂ a i α))) z ∂(entering₀ E) := by
    rw [s1, s2, s3, integral_actUpTo _ _ hK, ← history_law floor hu H le_rfl]
    rfl
  refine ⟨hnum, ?_⟩
  rw [← hnum, ← (recall_product floor hu H P₁ a i α).1, Measure.real, cond_apply hH₁m,
    ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
  rfl

end
end MindFormal.A775KilledProbe
