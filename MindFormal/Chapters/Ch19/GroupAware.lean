import MindFormal.Chapters.Ch19.Enclosure
import MindFormal.Run.FiniteSupportHistory
import MindFormal.Run.AdmittedGroup
import MindFormal.Tools.ConstantRowTail
set_option linter.style.header false

namespace MindFormal.Awareness
noncomputable section
open Set
open MeasureTheory
open scoped BigOperators NNReal
variable {A : Type*} [Fintype A] [Nonempty A] {H : ℝ} {N n : A → ℕ} {T Λ : A → Type*}
  [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]

/-- Every member's full accumulated margin, computed with its own pool,
equations, driver and constructed regulator on the actual assembled history. -/
def groupHistoryMargin (D : PhysicalGroupData A H N n T Λ) (bar : A → ℝ)
    (t : HorizonTime H) (p : (a : A) × Fin (N a)) : ℝ :=
  let S := D.single D.history p.1
  let h := fun c ↦ D.history (p.1,c)
  expConv S.data.activity.ν (FiniteSupport.activity S h p.2 0)
    (fun s ↦ FiniteSupport.target S h p.2 s - FiniteSupport.innovation S h p.2 s) t +
    FiniteSupport.innovation S h p.2 t - bar p.1

/-- AS1.7 in the constructed interacting group: its complete tagged aware
set is exactly the tuple of full-history sign sets. Additive-driver,
ordinary-floor corner. The actual joint histories are
constructed; there is no supplied cross-run coupling or shared denominator. -/
theorem group_history_sign_set_additive_floor_corner
    (D : PhysicalGroupData A H N n T Λ) (bar : A → ℝ) (t : HorizonTime H) :
    groupAware D bar t = {p | 0 ≤ groupHistoryMargin D bar t p} := by
  ext p
  let S := D.single D.history p.1
  let h := fun c ↦ D.history (p.1,c)
  have he := FiniteSupport.activity_history_additive_floor_corner S h p.2 t
  have hx : FiniteSupport.activity S h p.2 t = mindActivity ((D.path p.1) t).val p.2 := by
    change FiniteSupport.activity S h p.2 t = mindActivity (S.response h t) p.2
    unfold FiniteSupport.activity
    rw [show (S.response h).IccExtend S.horizon_nonneg (t : ℝ) = S.response h t from
      Set.IccExtend_of_mem S.horizon_nonneg (S.response h) t.property]
  change bar p.1 ≤ mindActivity ((D.path p.1) t).val p.2 ↔ _
  rw [← hx, he]
  change bar p.1 ≤ _ ↔ 0 ≤ _ - bar p.1
  exact sub_nonneg.symm

/-- AS1.8 for an explicitly calibrated alignment on these same group
paths. Simultaneous membership uses the minimum of current margins, and
any-member membership the maximum; earlier individual visits do not suffice. -/
theorem aligned_group_history_additive_floor_corner
    (D : PhysicalGroupData A H N n T Λ) (bar : A → ℝ) (t : HorizonTime H)
    (alignment : (a : A) → Fin (N a)) :
    (0 ≤ Finset.univ.inf' Finset.univ_nonempty
        (fun a ↦ groupHistoryMargin D bar t ⟨a,alignment a⟩) ↔
      ∀ a, ⟨a,alignment a⟩ ∈ groupAware D bar t) ∧
    (0 ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ groupHistoryMargin D bar t ⟨a,alignment a⟩) ↔
      ∃ a, ⟨a,alignment a⟩ ∈ groupAware D bar t) := by
  rw [group_history_sign_set_additive_floor_corner]
  exact aligned_awareness _

/-- The full target convolution of an actual member. Its input is the
constructed joint-world response, and its physical path is identified with
that member by admittedGroup_member_identification. No envelope is supplied. -/
def groupTargetConvolution {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : AdmittedGroup Ω A N n T Λ J) (ω : Ω) (a : A) (i : Fin (N a)) (t : ℝ) : ℝ :=
  ((E.member a).data.toPhysicalBrownianData.globalData ω).targetConv i t

/-- AS1.10 on the constructed heterogeneous group, in the declared constant
amplitude/ordinary-floor case. The exact full target convolutions enclose
its simultaneous aware incidence set outside one union of actual source
excursions. Both member identification and the sharper 2b error are proved;
there is no identification or target-envelope premise. Loading-row norm
bounds are primitive numerical bounds. Different members may share sources. -/
theorem constructed_group_numeric_enclosure {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : AdmittedGroup Ω A N n T Λ J) (deadline : ℝ≥0)
    (b G : (a : A) → Fin (N a) → ℝ) (hb : ∀ a i, 0 < b a i) (hG : ∀ a i, 0 < G a i)
    (hrow : ∀ a i, ∑ j, ((E.constant a).matrix (.inr (.inl i)) j) ^ 2 ≤ G a i ^ 2) :
    E.ground.μ.real {ω | ¬ ∀ t : HorizonTime deadline, ∀ a i,
      |mindActivity ((((E.data.globalData ω).toFinite deadline).path a) t).val i -
        groupTargetConvolution E ω a i t| ≤ 2 * b a i} ≤
      ∑ a, ∑ i, 2 * Real.exp (-(b a i)^2 / (2 * ((G a i)^2 * deadline))) := by
  have : IsProbabilityMeasure E.ground.μ := E.ground.probability
  let bad (a : A) (i : Fin (N a)) : Set Ω :=
    {ω | ∃ s ≤ deadline, b a i ≤ |∑ j,
      (E.constant a).matrix (.inr (.inl i)) j * E.ground.brownian j s ω|}
  have hB : BrownianFiltration E.ground.μ E.ground.filtration
      E.ground.brownian :=
    ⟨E.ground.isBrownian, E.ground.adapted,
      E.ground.joint_independent, E.ground.future_independent⟩
  have hbad (a : A) : E.ground.μ.real (⋃ i, bad a i) ≤
      ∑ i, 2 * Real.exp (-(b a i)^2 / (2 * ((G a i)^2 * deadline))) := by
    apply (measureReal_iUnion_fintype_le (bad a)).trans
    exact Finset.sum_le_sum (fun i _ ↦ ItoFiltration.constant_row_tail hB
      ((E.constant a).matrix (.inr (.inl i))) deadline (hb a i) (hG a i) (hrow a i))
  apply (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans
    ((measureReal_iUnion_fintype_le (fun a ↦ ⋃ i, bad a i)).trans
      (Finset.sum_le_sum (fun a _ ↦ hbad a)))
  filter_upwards [admittedGroup_member_identification E,
    ae_all_iff.mpr fun a ↦ physicalBrownian_global_identification
      (E.member a).data.toPhysicalBrownianData] with ω hid hsource hfail
  by_contra hn
  have hsmall (a : A) (i : Fin (N a)) (s : ℝ≥0) (hs : s ≤ deadline) :
      |∑ j, (E.constant a).matrix (.inr (.inl i)) j * E.ground.brownian j s ω| ≤ b a i := by
    by_contra h
    exact hn (mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨i, s, hs, (lt_of_not_ge h).le⟩⟩)
  have hen (a : A) (t : HorizonTime deadline) (i : Fin (N a)) :
      |mindActivity ((((E.data.globalData ω).toFinite deadline).path a) t).val i -
        groupTargetConvolution E ω a i t| ≤ 2 * b a i := by
    let P := (E.member a).data.toPhysicalBrownianData.globalData ω
    have hp : P.state t =
        ((((E.data.globalData ω).toFinite deadline).path a) t).val := by
      change (P.path (t : ℝ).toNNReal).val = _
      rw [physicalGlobal_path_eq P deadline (t : ℝ).toNNReal
        (Real.toNNReal_le_iff_le_coe.mpr t.property.2), ← (hid a deadline).2]
      congr 2
      exact Subtype.ext (Real.coe_toNNReal t t.property.1)
    rw [← hp]
    apply P.activity_near_targetConv i (t1 := deadline) ?_ t t.property
    intro s hs
    rw [(hsource a).1]
    exact hsmall a i s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)
  exact hfail (fun t a i ↦ hen a t i)

/-- AS1.10's original sign-set enclosure, now a projection of the same
proved numerical enclosure. Constant amplitude, ordinary activity floor. -/
theorem constructed_group_enclosure {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : AdmittedGroup Ω A N n T Λ J) (deadline : ℝ≥0)
    (b G : (a : A) → Fin (N a) → ℝ) (hb : ∀ a i, 0 < b a i) (hG : ∀ a i, 0 < G a i)
    (hrow : ∀ a i, ∑ j, ((E.constant a).matrix (.inr (.inl i)) j) ^ 2 ≤ G a i ^ 2)
    (bar : A → ℝ) :
    E.ground.μ.real {ω | ¬ ∀ t : HorizonTime deadline,
      {p | bar p.1 + 2 * b p.1 p.2 ≤ groupTargetConvolution E ω p.1 p.2 t} ⊆
        groupAware ((E.data.globalData ω).toFinite deadline) bar t ∧
      groupAware ((E.data.globalData ω).toFinite deadline) bar t ⊆
        {p | bar p.1 - 2 * b p.1 p.2 ≤ groupTargetConvolution E ω p.1 p.2 t}} ≤
      ∑ a, ∑ i, 2 * Real.exp (-(b a i)^2 / (2 * ((G a i)^2 * deadline))) := by
  have := E.ground.probability
  apply (measureReal_mono (μ := E.ground.μ) ?_).trans
    (constructed_group_numeric_enclosure E deadline b G hb hG hrow)
  intro ω hfail hen
  apply hfail
  intro t
  constructor <;> intro p hp <;> have he := abs_le.mp (hen t p.1 p.2)
  · change bar p.1 ≤ mindActivity
      ((((E.data.globalData ω).toFinite deadline).path p.1) t).val p.2
    change bar p.1 + 2 * b p.1 p.2 ≤ groupTargetConvolution E ω p.1 p.2 t at hp
    linarith [he.1]
  · change bar p.1 ≤ mindActivity
      ((((E.data.globalData ω).toFinite deadline).path p.1) t).val p.2 at hp
    change bar p.1 - 2 * b p.1 p.2 ≤ groupTargetConvolution E ω p.1 p.2 t
    linarith [he.2]

/-- Convolve a declared target bound from the actual member's entering
activity, with that member's own activity rate. -/
def groupEnvelopeConvolution {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : AdmittedGroup Ω A N n T Λ J) (ω : Ω) (a : A) (i : Fin (N a))
    (bound : ℝ → ℝ) (t : ℝ) : ℝ :=
  let P := (E.member a).data.toPhysicalBrownianData.globalData ω
  expConv P.data.activity.ν (mindActivity (P.state 0) i) bound t

/-- AS1.10's target holds imply its convolution bounds. Integrability and
pointwise lower/upper bounds on the complete actual target are the entry's
enclosure holds; a convolution envelope is proved, never supplied. -/
theorem group_target_convolution_enclosure {Ω J : Type*}
    [MeasurableSpace Ω] [Fintype J] (E : AdmittedGroup Ω A N n T Λ J)
    (ω : Ω) (a : A) (i : Fin (N a)) {t : ℝ} (ht : 0 ≤ t)
    (lo hi : ℝ → ℝ) (hlo : IntervalIntegrable lo volume 0 t)
    (hhi : IntervalIntegrable hi volume 0 t)
    (targetBounds : ∀ s ∈ Icc 0 t,
      lo s ≤ ((E.member a).data.toPhysicalBrownianData.globalData ω).target i s ∧
      ((E.member a).data.toPhysicalBrownianData.globalData ω).target i s ≤ hi s) :
    groupEnvelopeConvolution E ω a i lo t ≤ groupTargetConvolution E ω a i t ∧
    groupTargetConvolution E ω a i t ≤ groupEnvelopeConvolution E ω a i hi t := by
  let P := (E.member a).data.toPhysicalBrownianData.globalData ω
  exact ⟨expConv_mono P.data.activity.ν_pos ht le_rfl hlo (P.target_integrable i ht)
      (fun s hs ↦ (targetBounds s hs).1),
    expConv_mono P.data.activity.ν_pos ht le_rfl (P.target_integrable i ht) hhi
      (fun s hs ↦ (targetBounds s hs).2)⟩

/-- AS1.10 with bounds on the complete targets of the constructed group.
The shared target-bound failure is charged once. The declared case is
constant member loading at ordinary activity floors. Target bounds are the
entry's enclosure holds; neither native identification nor a convolution
envelope is a premise. No independence between members is required. -/
theorem constructed_group_target_enclosure {Ω J : Type*}
    [MeasurableSpace Ω] [Fintype J] (E : AdmittedGroup Ω A N n T Λ J)
    (deadline : ℝ≥0) (b G : (a : A) → Fin (N a) → ℝ)
    (hb : ∀ a i, 0 < b a i) (hG : ∀ a i, 0 < G a i)
    (hrow : ∀ a i, ∑ j, ((E.constant a).matrix (.inr (.inl i)) j) ^ 2 ≤ G a i ^ 2)
    (bar : A → ℝ) (lo hi : Ω → (a : A) → Fin (N a) → ℝ → ℝ)
    (common : Set Ω) (q : ℝ) (hcommon : E.ground.μ.real common ≤ q)
    (targetBounds : ∀ ω, ω ∉ common → ∀ a i,
      IntervalIntegrable (lo ω a i) volume 0 deadline ∧
      IntervalIntegrable (hi ω a i) volume 0 deadline ∧
      ∀ s ∈ Icc (0 : ℝ) deadline,
        lo ω a i s ≤ ((E.member a).data.toPhysicalBrownianData.globalData ω).target i s ∧
        ((E.member a).data.toPhysicalBrownianData.globalData ω).target i s ≤ hi ω a i s) :
    E.ground.μ.real {ω | ¬ ∀ t : HorizonTime deadline,
      {p | bar p.1 + 2 * b p.1 p.2 ≤
          groupEnvelopeConvolution E ω p.1 p.2 (lo ω p.1 p.2) t} ⊆
        groupAware ((E.data.globalData ω).toFinite deadline) bar t ∧
      groupAware ((E.data.globalData ω).toFinite deadline) bar t ⊆
        {p | bar p.1 - 2 * b p.1 p.2 ≤
          groupEnvelopeConvolution E ω p.1 p.2 (hi ω p.1 p.2) t}} ≤
      q + ∑ a, ∑ i, 2 * Real.exp (-(b a i)^2 / (2 * ((G a i)^2 * deadline))) := by
  have : IsProbabilityMeasure E.ground.μ := E.ground.probability
  let bad : Set Ω := {ω | ¬ ∀ t : HorizonTime deadline,
    {p | bar p.1 + 2 * b p.1 p.2 ≤ groupTargetConvolution E ω p.1 p.2 t} ⊆
      groupAware ((E.data.globalData ω).toFinite deadline) bar t ∧
    groupAware ((E.data.globalData ω).toFinite deadline) bar t ⊆
      {p | bar p.1 - 2 * b p.1 p.2 ≤ groupTargetConvolution E ω p.1 p.2 t}}
  have hbad := constructed_group_enclosure E deadline b G hb hG hrow bar
  apply (measureReal_mono (μ := E.ground.μ) (s₂ := common ∪ bad) ?_).trans
    ((measureReal_union_le common bad).trans (add_le_add hcommon hbad))
  intro ω hfail
  by_contra hn
  have hc : ω ∉ common := fun h ↦ hn (Or.inl h)
  have he : ω ∉ bad := fun h ↦ hn (Or.inr h)
  simp only [bad, mem_ofPred_eq, not_not] at he
  apply hfail
  intro t
  have hen (a : A) (i : Fin (N a)) := targetBounds ω hc a i
  have hsub : uIcc (0 : ℝ) (t : ℝ) ⊆ uIcc 0 (deadline : ℝ) := by
    erw [uIcc_of_le t.property.1, uIcc_of_le deadline.property]
    exact Icc_subset_Icc_right t.property.2
  have hconv (a : A) (i : Fin (N a)) := group_target_convolution_enclosure E ω a i
    t.property.1 (lo ω a i) (hi ω a i) ((hen a i).1.mono_set hsub)
      ((hen a i).2.1.mono_set hsub)
      (fun s hs ↦ (hen a i).2.2 s ⟨hs.1, hs.2.trans t.property.2⟩)
  constructor
  · intro p hp
    exact (he t).1 (hp.trans (hconv p.1 p.2).1)
  · intro p hp
    exact ((he t).2 hp).trans (hconv p.1 p.2).2

end
end MindFormal.Awareness
