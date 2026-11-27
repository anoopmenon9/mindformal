import MindFormal.Chapters.Ch19.MeaningCertificate
set_option linter.style.header false

namespace MindFormal.Awareness
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]

/-- AS2.4 on the constructed constant-loading group, for any selected
members and any fixed collection of observation times, including a whole
interval. The cue and carrier correspondences are fixed. All observations
share one group failure price; strict upper meaning margins certify absence. -/
theorem unrecognized_probability_group
    (E : AdmittedGroup Ω A N n T Λ J) (H : ℝ≥0)
    (b G : (a : A) → Fin (N a) → ℝ) (hb : ∀ a i, 0 < b a i) (hG : ∀ a i, 0 < G a i)
    (hrow : ∀ a i, ∑ j, ((E.constant a).matrix (.inr (.inl i)) j) ^ 2 ≤ G a i ^ 2)
    (bar : A → ℝ) (lo hi : Ω → (a : A) → Fin (N a) → ℝ → ℝ)
    (common : Set Ω) (q : ℝ) (hcommon : E.ground.μ.real common ≤ q)
    (targetBounds : ∀ ω, ω ∉ common → ∀ a i,
      IntervalIntegrable (lo ω a i) volume 0 H ∧
      IntervalIntegrable (hi ω a i) volume 0 H ∧ ∀ s ∈ Icc (0 : ℝ) H,
        lo ω a i s ≤ ((E.member a).data.toPhysicalBrownianData.globalData ω).target i s ∧
        ((E.member a).data.toPhysicalBrownianData.globalData ω).target i s ≤ hi ω a i s)
    {I : Type*} (time : I → HorizonTime (H : ℝ)) (recipients : Finset A)
    (cue : (a : A) → Fin (N a)) (carriers : (a : A) → Finset (Fin (N a))) :
    let price := q + ∑ a, ∑ i, 2 * Real.exp (-(b a i)^2 / (2 * ((G a i)^2 * H)))
    let lower := {ω | ∀ a ∈ recipients, ∀ k,
      0 ≤ groupComparisonMargin E bar b lo false ω (time k) a (cue a) ∧
      ∀ i ∈ carriers a, groupComparisonMargin E bar b hi true ω (time k) a i < 0}
    let upper := {ω | ∀ a ∈ recipients, ∀ k,
      0 ≤ groupComparisonMargin E bar b hi true ω (time k) a (cue a) ∧
      ∀ i ∈ carriers a, groupComparisonMargin E bar b lo false ω (time k) a i < 0}
    let actual := {ω | ∀ a ∈ recipients, ∀ k,
      unrecognized (cue a) (carriers a) (fun i ↦
        mindActivity ((((E.data.globalData ω).toFinite H).path a) (time k)).val i - bar a)}
    max 0 (E.ground.μ.real lower - price) ≤ E.ground.μ.real actual ∧
      E.ground.μ.real actual ≤ min 1 (E.ground.μ.real upper + price) := by
  have := E.ground.probability
  dsimp only
  let good : Set Ω := {ω | ∀ t : HorizonTime H,
    {p | bar p.1 + 2 * b p.1 p.2 ≤ groupEnvelopeConvolution E ω p.1 p.2 (lo ω p.1 p.2) t} ⊆
      groupAware ((E.data.globalData ω).toFinite H) bar t ∧
    groupAware ((E.data.globalData ω).toFinite H) bar t ⊆
      {p | bar p.1 - 2 * b p.1 p.2 ≤ groupEnvelopeConvolution E ω p.1 p.2 (hi ω p.1 p.2) t}}
  have hfail := constructed_group_target_enclosure E H b G hb hG hrow bar lo hi common q
    hcommon targetBounds
  apply criterion_probability_clipped E.ground.μ good _ _ _ hfail
  · intro ω hω a ha k
    have hcue := ((hω.1 (time k)).1 (show (⟨a,cue a⟩ : (a : A) × Fin (N a)) ∈
        {p | bar p.1 + 2 * b p.1 p.2 ≤
          groupEnvelopeConvolution E ω p.1 p.2 (lo ω p.1 p.2) (time k)} from by
      have h := (hω.2 a ha k).1
      dsimp [groupComparisonMargin] at h ⊢
      linarith))
    refine ⟨sub_nonneg.mpr hcue, ?_⟩
    intro i hi'
    apply lt_of_not_ge
    intro hn
    have hm := (hω.1 (time k)).2 (show (⟨a,i⟩ : (a : A) × Fin (N a)) ∈
        groupAware ((E.data.globalData ω).toFinite H) bar (time k) from sub_nonneg.mp hn)
    have h := (hω.2 a ha k).2 i hi'
    change bar a - 2 * b a i ≤
      groupEnvelopeConvolution E ω a i (hi ω a i) (time k) at hm
    simp only [groupComparisonMargin, ite_true] at h
    linarith
  · intro ω hω a ha k
    have hcue := (hω.1 (time k)).2 (show (⟨a,cue a⟩ : (a : A) × Fin (N a)) ∈
        groupAware ((E.data.globalData ω).toFinite H) bar (time k) from
      sub_nonneg.mp (hω.2 a ha k).1)
    constructor
    · change bar a - 2 * b a (cue a) ≤
        groupEnvelopeConvolution E ω a (cue a) (hi ω a (cue a)) (time k) at hcue
      simp only [groupComparisonMargin, ite_true]
      linarith
    · intro i hi'
      apply lt_of_not_ge
      intro hn
      have hm := (hω.1 (time k)).1 (show (⟨a,i⟩ : (a : A) × Fin (N a)) ∈
          {p | bar p.1 + 2 * b p.1 p.2 ≤
            groupEnvelopeConvolution E ω p.1 p.2 (lo ω p.1 p.2) (time k)} from by
        dsimp [groupComparisonMargin] at hn ⊢
        linarith)
      exact (not_le_of_gt ((hω.2 a ha k).2 i hi')) (sub_nonneg.mpr hm)

/-- AS2.7's complete group absence through the horizon. The certificate
pays only the coupled group's price; no isolated run is needed or charged. -/
theorem group_absence_certificate
    (E : AdmittedGroup Ω A N n T Λ J) (H : ℝ≥0)
    (b G : (a : A) → Fin (N a) → ℝ) (hb : ∀ a i, 0 < b a i) (hG : ∀ a i, 0 < G a i)
    (hrow : ∀ a i, ∑ j, ((E.constant a).matrix (.inr (.inl i)) j) ^ 2 ≤ G a i ^ 2)
    (bar : A → ℝ) (lo hi : Ω → (a : A) → Fin (N a) → ℝ → ℝ)
    (common : Set Ω) (q : ℝ) (hcommon : E.ground.μ.real common ≤ q)
    (targetBounds : ∀ ω, ω ∉ common → ∀ a i,
      IntervalIntegrable (lo ω a i) volume 0 H ∧
      IntervalIntegrable (hi ω a i) volume 0 H ∧ ∀ s ∈ Icc (0 : ℝ) H,
        lo ω a i s ≤ ((E.member a).data.toPhysicalBrownianData.globalData ω).target i s ∧
        ((E.member a).data.toPhysicalBrownianData.globalData ω).target i s ≤ hi ω a i s) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (q + ∑ a, ∑ i, 2 * Real.exp (-(b a i)^2 / (2 * ((G a i)^2 * H)))) ≤
        E.ground.μ.real good ∧ ∀ ω ∈ good, ∀ role cue carriers,
        (∀ s ≤ H, ∀ a, roleMargin role (cue a) (carriers a)
          (groupComparisonMargin E bar b hi true ω s a) < (0 : WithBot ℝ)) →
            (H : WithTop ℝ≥0) < groupAnyTime E bar role cue carriers ω := by
  have := E.ground.probability
  let enclosed (ω : Ω) : Prop := ∀ t : HorizonTime H,
    {p | bar p.1 + 2 * b p.1 p.2 ≤ groupEnvelopeConvolution E ω p.1 p.2 (lo ω p.1 p.2) t} ⊆
      groupAware ((E.data.globalData ω).toFinite H) bar t ∧
    groupAware ((E.data.globalData ω).toFinite H) bar t ⊆
      {p | bar p.1 - 2 * b p.1 p.2 ≤ groupEnvelopeConvolution E ω p.1 p.2 (hi ω p.1 p.2) t}
  obtain ⟨good,hm,_,hg,hmass⟩ := finite_certificate_event E.ground.μ univ
    MeasurableSet.univ (ε := 0) (by simp)
    (fun _ : Unit ↦ {ω | ¬ enclosed ω})
    (fun _ : Unit ↦ q + ∑ a, ∑ i, 2 * Real.exp (-(b a i)^2 / (2 * ((G a i)^2 * H))))
    (fun _ ↦ constructed_group_target_enclosure E H b G hb hG hrow bar lo hi common q
      hcommon targetBounds) (Q := fun _ ↦ True) (Filter.Eventually.of_forall fun _ ↦ True.intro)
  refine ⟨good,hm,by simpa using hmass,?_⟩
  intro ω hω role cue carriers habs
  have hen : enclosed ω := not_not.mp ((hg ω hω).2 ())
  apply lt_of_not_ge
  intro hhit
  obtain ⟨s,hs,a,hp⟩ := (groupAnyTime_le_iff E bar role cue carriers ω H).mp hhit
  apply (not_le_of_gt (habs s hs a))
  apply role_present_mono role (cue a) (carriers a) ?_ hp
  intro i hi'
  let tt : HorizonTime (H : ℝ) := ⟨s,s.coe_nonneg,by exact_mod_cast hs⟩
  have ha : (⟨a,i⟩ : (a : A) × Fin (N a)) ∈
      groupAware ((E.data.globalData ω).toFinite H) bar tt := by
    dsimp only [groupActivityMargin] at hi'
    rw [physicalGroupGlobal_path_eq (E.data.globalData ω) H s hs a] at hi'
    exact sub_nonneg.mp hi'
  have hu := (hen tt).2 ha
  change bar a - 2 * b a i ≤ groupEnvelopeConvolution E ω a i (hi ω a i) s at hu
  simp only [groupComparisonMargin, ite_true]
  linarith

end
end MindFormal.Awareness
