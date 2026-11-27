import MindFormal.Run.A759CompleteRestart.Restart
import MindFormal.Run.GivenHistoryRecords.Awareness

set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

/-! The continuation of a native run after a cut, read from L759's
complete-history restart at that one cut.

Takes: a complete native experiment `E` on its original finite Brownian
ground with the activity-only zero floor; a finite stopping cut `σ`; the
world after the cut as one response of the complete retained state and of
the world's data, with the conditional law of those data given everything
at the cut and the future innovations; a declared instrument and the
measurably pathwise well-posed coupling `WellPosed` of L759's contract.

Provides (proved): `cut_edge`, the conditional law of the complete
continuation record given the whole information at the cut is one computed
kernel `cutKernel` read at the actual retained state (fresh innovations of
the original Wiener law, then the world's law, then the coupling's
response); `presentation_cut`, the same for a declared action-independent
presentation, whose world after the cut is the presentation read at the
absolute time, with no world data; `continuation_arrival`, for every event
`F` known at the cut and every content, the chance that it arrives by a
deadline at or after the cut is the integral over `F` of a function of the
complete history at the cut: one if it has already arrived, otherwise the
kernel's chance that the continuation reaches the level within the
remaining time. Nothing is reset at the cut and no ordinary-state Markov
property is assumed. -/

namespace MindFormal.A773ChangeOfMeasure
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A699Shared A759CompleteRestart
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

section Kernel
variable (hB : BrownianFiltration μ ℱ B)
  {Zw Ξ Rec : Type*} [MeasurableSpace Zw] [MeasurableSpace Ξ] [MeasurableSpace Rec]

/-- The continuation kernel at one cut: fresh innovations with the original
Wiener law, the world's data by its specified law given the retained state
and those innovations, then the coupling's complete continuation record. -/
def cutKernel (law : Kernel ((MindsEntering A N n V Λ × Zw) × Sources J) Ξ)
    {memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
    {world : ℝ≥0 → MindsEntering A N n V Λ × Zw → Ξ →
      ((a : A) → FiniteActionHistory (Fin (N a))) → GroupInput A N}
    {I : Instrument A N n V Λ Zw Ξ Rec} (P : WellPosed hB memb world I) :
    Kernel (MindsEntering A N n V Λ × Zw) (ContRecord A N n V Λ) :=
  A759CompleteRestart.respond (Kernel.const _ (wiener B μ) ⊗ₖ law) (fun p ↦ (P.response p).1)

omit [Countable J] in
instance cutKernel_markov (law : Kernel ((MindsEntering A N n V Λ × Zw) × Sources J) Ξ)
    [IsMarkovKernel law]
    {memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
    {world : ℝ≥0 → MindsEntering A N n V Λ × Zw → Ξ →
      ((a : A) → FiniteActionHistory (Fin (N a))) → GroupInput A N}
    {I : Instrument A N n V Λ Zw Ξ Rec} (P : WellPosed hB memb world I) :
    IsMarkovKernel (cutKernel hB law P) :=
  respond_markov _ P.measurable.fst

end Kernel

variable (hB : BrownianFiltration μ ℱ B)
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  {Zw Ξ Rec : Type*} [MeasurableSpace Zw] [MeasurableSpace Ξ] [MeasurableSpace Rec]

/-- The complete retained state at the cut: every mind's state, both remaining
releases and live pulses, and the world's retained state. -/
def cutRetained {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)))
    (zw : Ω → Zw) (ω : Ω) : MindsEntering A N n V Λ × Zw :=
  (entering (cutObserved E.observed hσ) ω, zw ω)

omit [Countable J] in
theorem cutRetained_known {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)))
    {zw : Ω → Zw} (hzw : Measurable[hσ.measurableSpace] zw) :
    Measurable[hσ.measurableSpace] (cutRetained hB E hσ zw) := by
  have he := entering_measurable (cutObserved E.observed hσ)
  rw [cutFiltration_zero] at he
  exact he.prodMk hzw

variable [Finite J]

/-- One cut of the complete-history restart: given everything at the cut,
the complete continuation record has the computed kernel at the actual
retained state. -/
theorem cut_edge (floor : A674GeneralNoise.FloorOnly E)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)))
    (world : ℝ≥0 → MindsEntering A N n V Λ × Zw → Ξ →
      ((a : A) → FiniteActionHistory (Fin (N a))) → GroupInput A N)
    {zw : Ω → Zw} (hzw : Measurable[hσ.measurableSpace] zw)
    {ξ : Ω → Ξ} (hξ : Measurable ξ)
    (law : Kernel ((MindsEntering A N n V Λ × Zw) × Sources J) Ξ) [IsMarkovKernel law]
    (hlaw : EdgeLaw hσ.measurableSpace μ
      (fun ω ↦ (cutRetained hB E hσ zw ω, BrownianFiltration.futureAt B σ ω)) ξ law)
    (hact : ∀ t h ω, cutEmit E.observed E.receipts σ t h ω =
      world t (cutRetained hB E hσ zw ω) (ξ ω) h)
    (I : Instrument A N n V Λ Zw Ξ Rec) (P : WellPosed hB E.observed.member world I) :
    EdgeLaw hσ.measurableSpace μ (cutRetained hB E hσ zw)
      (contRecord (cutObserved E.observed hσ)) (cutKernel hB law P) := by
  set z := cutRetained hB E hσ zw with hzdef
  have hG := hσ.measurableSpace_le
  have hZ : Measurable[hσ.measurableSpace] z := cutRetained_known hB E hσ hzw
  have hZm : Measurable z := hZ.mono hG le_rfl
  have hfa := hB.aemeasurable_futureAt hσ
  set β := hfa.mk _ with hβdef
  have hβ : Measurable β := hfa.measurable_mk
  have hβe : BrownianFiltration.futureAt B σ =ᵐ[μ] β := hfa.ae_eq_mk
  have hind := indep_comap_congr_ae hβe (hB.futureAt_indep hσ)
  have hlawβ : μ.map β = wiener B μ := by
    rw [← Measure.map_congr hβe, hB.map_futureAt_eq_paths hσ]
    rfl
  have h1 : EdgeLaw hσ.measurableSpace μ z β (Kernel.const _ (wiener B μ)) := by
    rw [← hlawβ]
    exact EdgeLaw.of_indep hG hZ hβ hind
  have h2 : EdgeLaw hσ.measurableSpace μ (fun ω ↦ (z ω, β ω)) ξ law :=
    hlaw.congr_ae_left (by
      filter_upwards [hβe] with ω hω
      simp only [hω])
  have h3 := h1.compose hZm hβ hξ h2
  have h4 := h3.respond hZm (hβ.prodMk hξ) P.measurable.fst
  refine h4.congr_ae ?_
  have hnat : CutNative hB E.observed.member hσ (cutObserved E.observed hσ)
      (fun t h ω ↦ world t (z ω) (ξ ω) h) := by
    have h := actual_cutNative hB E floor hσ
    have he : cutEmit E.observed E.receipts σ = fun t h ω ↦ world t (z ω) (ξ ω) h := by
      funext t h ω
      exact hact t h ω
    rw [he] at h
    exact h
  have hwp := P.unique σ hσ (cutObserved E.observed hσ) z ξ hZ hξ (fun _ ↦ rfl) hnat
  filter_upwards [hwp, hβe] with ω hw hb
  change (P.response (z ω, (β ω, ξ ω))).1 = contRecord (cutObserved E.observed hσ) ω
  rw [← hb]
  exact (congrArg Prod.fst hw).symm

/-! ### A declared action-independent presentation -/

/-- The world after a cut under a declared action-independent presentation
`u`: the input is the presentation at the absolute time, the cut time being
the world's retained calendar; there are no world data. -/
def presentationWorld (u : ℝ≥0 → GroupInput A N) :
    ℝ≥0 → MindsEntering A N n V Λ × ℝ≥0 → Unit →
      ((a : A) → FiniteActionHistory (Fin (N a))) → GroupInput A N :=
  fun t z _ _ ↦ u (z.2 + t)

/-- No world data: the point law. -/
def noData : Kernel ((MindsEntering A N n V Λ × ℝ≥0) × Sources J) Unit :=
  Kernel.const _ (Measure.dirac ())

instance noData_markov : IsMarkovKernel (noData (A := A) (N := N) (n := n) (V := V)
    (Λ := Λ) (J := J)) := by
  unfold noData
  infer_instance

omit [Countable J] [Finite J] in
theorem edgeLaw_unit {G : MeasurableSpace Ω} {S : Type*} [MeasurableSpace S] {X : Ω → S}
    (hX : AEMeasurable X μ) :
    EdgeLaw G μ X (fun _ ↦ ()) (Kernel.const S (Measure.dirac ())) := by
  intro F _
  rw [Measure.compProd_const, Measure.prod_dirac,
    AEMeasurable.map_map_of_aemeasurable measurable_prodMk_right.aemeasurable hX.restrict]
  rfl

/-- A declared action-independent presentation `u` (the world's emission is
`u` at the absolute time, whatever the acts and sample) gives one cut of the
restart with the calendar time as the world's retained state. -/
theorem presentation_cut (floor : A674GeneralNoise.FloorOnly E)
    (u : ℝ≥0 → GroupInput A N) (hpres : ∀ t h ω, E.receipts.emit t h ω = u t)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)))
    (I : Instrument A N n V Λ ℝ≥0 Unit Rec)
    (P : WellPosed hB E.observed.member (presentationWorld u) I) :
    EdgeLaw hσ.measurableSpace μ (cutRetained hB E hσ σ)
      (contRecord (cutObserved E.observed hσ)) (cutKernel hB noData P) := by
  have hσm : Measurable[hσ.measurableSpace] σ := by
    simpa only [WithTop.untopD_coe] using hσ.measurable.untopD 0
  have hσm' : Measurable[hσ.measurableSpace] (fun ω ↦ (σ ω : ℝ≥0)) := hσm
  refine cut_edge hB E floor hσ (presentationWorld u) hσm' (ξ := fun _ ↦ ()) measurable_const
    noData ?_ ?_ I P
  · exact edgeLaw_unit (((cutRetained_known hB E hσ hσm').mono hσ.measurableSpace_le
      le_rfl).aemeasurable.prodMk (hB.aemeasurable_futureAt hσ))
  · intro t h ω
    simp only [cutEmit, hpres, presentationWorld, cutRetained]

/-! ### Arrival read from a continuation record -/

/-- The first time content `i` of member `a` reaches `α` in a complete
continuation record, time zero counted. -/
def recordArrival (a : A) (i : Fin (N a)) (α : ℝ) (ρ : ContRecord A N n V Λ) : WithTop ℝ≥0 :=
  levelHit (fun t ρ ↦ mindActivity (((ρ : ContRecord A N n V Λ).1.2.1 a) t) i) α ρ

omit [Fintype A] [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] [Countable J] [Finite J] in
theorem recordArrival_le_iff (a : A) (i : Fin (N a)) (α : ℝ) (ρ : ContRecord A N n V Λ)
    (d : ℝ≥0) :
    recordArrival a i α ρ ≤ d ↔ ∃ t ≤ d, α ≤ mindActivity ((ρ.1.2.1 a) t) i :=
  levelHit_le_iff (X := fun t ρ ↦ mindActivity (((ρ : ContRecord A N n V Λ).1.2.1 a) t) i)
    ((continuous_apply _).comp (ρ.1.2.1 a).continuous) α d

omit [Fintype A] [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] [Countable J] [Finite J] in
theorem measurable_recordArrival [∀ a, Finite (V a)] [∀ a, Finite (Λ a)]
    (a : A) (i : Fin (N a)) (α : ℝ) :
    Measurable (recordArrival (n := n) (V := V) (Λ := Λ) a i α) := by
  let m : MeasurableSpace (ContRecord A N n V Λ) := inferInstance
  have hX : StronglyAdapted (Filtration.const ℝ≥0 m le_rfl)
      (fun t ρ ↦ mindActivity (((ρ : ContRecord A N n V Λ).1.2.1 a) t) i) := by
    intro t
    have hp : Measurable fun ρ : ContRecord A N n V Λ ↦ ρ.1.2.1 a :=
      (measurable_pi_apply a).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
    exact ((measurable_pi_apply (Sum.inr (Sum.inl i))).comp
      ((ContinuousMap.measurable_eval t).comp hp)).stronglyMeasurable
  exact (isStoppingTime_levelHit hX (fun ρ ↦ (continuous_apply _).comp
    (ρ.1.2.1 a).continuous) α).measurable'

omit [Countable J] [Finite J] in
/-- The continuation record of the cut run carries the actual path after the cut. -/
theorem contRecord_cut_path {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)))
    (ω : Ω) (a : A) (t : ℝ≥0) :
    ((contRecord (cutObserved E.observed hσ) ω).1.2.1 a) t = E.observed.path a (σ ω + t) ω := by
  simp [contRecord, ObservedContinuation.offerRecord, offerPath, offerTime,
    ObservedContinuation.pathCode, GroupsWorld.pathCode, cutObserved]

omit [Countable J] [Finite J] in
/-- After a cut, the continuation reaches the level within `d` exactly when the
actual run does within `d` after the cut. -/
theorem recordArrival_cut_le_iff {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0))) (a : A) (i : Fin (N a)) (α : ℝ)
    (ω : Ω) (d : ℝ≥0) :
    recordArrival a i α (contRecord (cutObserved E.observed hσ) ω) ≤ d ↔
      ∃ t ≤ d, α ≤ mindActivity (E.observed.path a (σ ω + t) ω) i := by
  rw [recordArrival_le_iff]
  simp only [contRecord_cut_path hB E hσ]

omit [Countable J] [Finite J] in
/-- Before the deadline, a content not yet arrived at the cut arrives by the
deadline exactly when its continuation does within the remaining time. -/
theorem arrival_after_cut {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)))
    {H : ℝ≥0} (a : A) (i : Fin (N a)) (α : ℝ) (ω : Ω) (hσH : σ ω ≤ H)
    (hnot : ¬ GivenHistoryRecords.arrival E.observed a i α ω ≤ σ ω) :
    GivenHistoryRecords.arrival E.observed a i α ω ≤ H ↔
      recordArrival a i α (contRecord (cutObserved E.observed hσ) ω) ≤ (H - σ ω : ℝ≥0) := by
  have hc := GivenCompleteHistory.activity_continuous E.observed a ω i
  have harr : ∀ T : ℝ≥0, GivenHistoryRecords.arrival E.observed a i α ω ≤ T ↔
      ∃ t ≤ T, α ≤ mindActivity (E.observed.path a t ω) i := fun T ↦
    levelHit_le_iff (X := fun t ω ↦ GivenCompleteHistory.activity E.observed a t ω i) hc α T
  rw [recordArrival_cut_le_iff hB E hσ, harr H]
  rw [harr (σ ω)] at hnot
  push Not at hnot
  constructor
  · rintro ⟨s, hsH, hs⟩
    have hσs : σ ω < s := by
      by_contra h
      push Not at h
      exact absurd hs (not_le.mpr (hnot s h))
    refine ⟨s - σ ω, tsub_le_tsub_right hsH _, ?_⟩
    rwa [add_tsub_cancel_of_le hσs.le]
  · rintro ⟨t, ht, h⟩
    refine ⟨σ ω + t, ?_, h⟩
    calc σ ω + t ≤ σ ω + (H - σ ω) := add_le_add le_rfl ht
      _ = H := add_tsub_cancel_of_le hσH

/-- CC1.6's numerator on any event known at a cut no later than the deadline:
the chance that the event occurs and a content arrives by the deadline is the
integral over the event of a function of the complete history at the cut,
one if the content has already arrived, otherwise the restart kernel's chance
that the continuation from the actual retained state reaches the level within
the remaining time. -/
theorem continuation_arrival (floor : A674GeneralNoise.FloorOnly E)
    (u : ℝ≥0 → GroupInput A N) (hpres : ∀ t h ω, E.receipts.emit t h ω = u t)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)))
    {H : ℝ≥0} (hσH : ∀ ω, σ ω ≤ H)
    (I : Instrument A N n V Λ ℝ≥0 Unit Rec)
    (P : WellPosed hB E.observed.member (presentationWorld u) I)
    (a : A) (i : Fin (N a)) (α : ℝ)
    {F : Set Ω} (hF : MeasurableSet[hσ.measurableSpace] F) :
    μ (F ∩ {ω | GivenHistoryRecords.arrival E.observed a i α ω ≤ H}) =
      ∫⁻ ω in F, (if GivenHistoryRecords.arrival E.observed a i α ω ≤ σ ω then 1 else
        cutKernel hB noData P (cutRetained hB E hσ σ ω)
          {ρ | recordArrival a i α ρ ≤ ((H - (cutRetained hB E hσ σ ω).2 : ℝ≥0) : WithTop ℝ≥0)})
        ∂μ := by
  set τ := GivenHistoryRecords.arrival E.observed a i α with hτdef
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_levelHit
    (GivenCompleteHistory.activity_adapted E.observed a i)
    (fun ω ↦ GivenCompleteHistory.activity_continuous E.observed a ω i) α
  set D := {ω | τ ω ≤ (σ ω : WithTop ℝ≥0)} with hDdef
  have hDσ : MeasurableSet[hσ.measurableSpace] D :=
    IsStoppingTime.measurableSet_stopping_time_le hτ hσ
  have hle := hσ.measurableSpace_le
  have hFm : MeasurableSet F := hle _ hF
  have hDm : MeasurableSet D := hle _ hDσ
  have hτm : Measurable τ := hτ.measurable'
  -- the edge law at the cut, on the part of `F` not yet arrived
  have hedge := presentation_cut hB E floor u hpres hσ I P
  set z := cutRetained hB E hσ σ with hzdef
  set ρ := contRecord (cutObserved E.observed hσ) with hρdef
  have hzm : Measurable z := (cutRetained_known hB E hσ (by
    simpa only [WithTop.untopD_coe] using hσ.measurable.untopD 0)).mono hle le_rfl
  have hρm : Measurable ρ := contRecord_measurable _
  set S : Set ((MindsEntering A N n V Λ × ℝ≥0) × ContRecord A N n V Λ) :=
    {p | recordArrival a i α p.2 ≤ ((H - p.1.2 : ℝ≥0) : WithTop ℝ≥0)} with hSdef
  have hS : MeasurableSet S := measurableSet_le
    ((measurable_recordArrival a i α).comp measurable_snd)
    (WithTop.measurable_coe.comp (measurable_const.sub measurable_fst.snd))
  have hF' : MeasurableSet[hσ.measurableSpace] (F \ D) := hF.diff hDσ
  have hlaw := congrArg (fun m : Measure _ ↦ m S) (hedge _ hF')
  rw [Measure.map_apply (hzm.prodMk hρm) hS, Measure.compProd_apply hS,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hS) hzm,
    Measure.restrict_apply ((hzm.prodMk hρm) hS)] at hlaw
  -- split the event at the already-arrived flag
  have hsplit : F ∩ {ω | τ ω ≤ H} = (F ∩ D) ∪ ((F \ D) ∩ ((fun ω ↦ (z ω, ρ ω)) ⁻¹' S)) := by
    ext ω
    by_cases hd : τ ω ≤ (σ ω : WithTop ℝ≥0)
    · have h1 : τ ω ≤ H := hd.trans (WithTop.coe_le_coe.mpr (hσH ω))
      constructor
      · rintro ⟨hFω, -⟩
        exact Or.inl ⟨hFω, hd⟩
      · rintro (⟨hFω, -⟩ | ⟨⟨hFω, -⟩, -⟩) <;> exact ⟨hFω, h1⟩
    · have h := arrival_after_cut hB E hσ a i α ω (hσH ω) hd
      constructor
      · rintro ⟨hFω, hH⟩
        exact Or.inr ⟨⟨hFω, hd⟩, h.mp hH⟩
      · rintro (⟨-, hD⟩ | ⟨⟨hFω, -⟩, hSω⟩)
        · exact absurd hD hd
        · exact ⟨hFω, h.mpr hSω⟩
  have hdisj : Disjoint (F ∩ D) ((F \ D) ∩ ((fun ω ↦ (z ω, ρ ω)) ⁻¹' S)) :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ h2.1.2 h1.2
  rw [hsplit, measure_union hdisj ((hFm.diff hDm).inter ((hzm.prodMk hρm) hS)),
    ← lintegral_inter_add_sdiff _ F hDm, Set.inter_comm (F \ D), hlaw]
  congr 1
  · rw [eq_comm]
    refine (setLIntegral_congr_fun (hFm.inter hDm) (g := fun _ ↦ 1) fun ω hω ↦
      ite_eq_left_of_eq_true _ _ (eq_true (show τ ω ≤ (σ ω : WithTop ℝ≥0) from hω.2))).trans ?_
    rw [setLIntegral_const, one_mul]
  · exact setLIntegral_congr_fun (hFm.diff hDm) fun ω hω ↦
      (ite_eq_right_of_eq_false _ _ (eq_false (show ¬ τ ω ≤ (σ ω : WithTop ℝ≥0) from hω.2))).symm

end
end MindFormal.A773ChangeOfMeasure
