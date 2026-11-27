import MindFormal.Chapters.Ch19.MeaningGroup
set_option linter.style.header false

namespace MindFormal.Awareness
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]

/-- AS2.3's group reference margin from a complete-target bound. -/
def groupComparisonMargin (E : AdmittedGroup Ω A N n T Λ J)
    (bar : A → ℝ) (b : (a : A) → Fin (N a) → ℝ)
    (bound : Ω → (a : A) → Fin (N a) → ℝ → ℝ) (upper : Bool)
    (ω : Ω) (t : ℝ) (a : A) (i : Fin (N a)) : ℝ :=
  groupEnvelopeConvolution E ω a i (bound ω a i) t +
    (if upper then 2 * b a i else -(2 * b a i)) - bar a

/-- AS2.7's exact path step. Lower group role margins at the deadline
and strictly negative isolated upper role margins before it imply earlier
simultaneous or any-member entry. This analytic implication is applied to
the event constructed above; no law of a run is a hypothesis. -/
theorem earlier_from_margin_bounds
    (E : AdmittedGroup Ω A N n T Λ J)
    (iso : (a : A) → StateExperiment Ω (N a) (n a) (T a) (Λ a) J)
    (bar : A → ℝ) (ω : Ω) (role : Role)
    (cue : (a : A) → Fin (N a)) (carriers : (a : A) → Finset (Fin (N a)))
    (lower upper : ℝ≥0 → (a : A) → Fin (N a) → ℝ) (t : ℝ≥0)
    (hl : ∀ a i, lower t a i ≤ groupActivityMargin E bar t ω a i)
    (hu : ∀ s ≤ t, ∀ a i, margin (iso a) ω (bar a) s i ≤ upper s a i)
    (habs : ∀ s ≤ t, ∀ a,
      roleMargin role (cue a) (carriers a) (upper s a) < (0 : WithBot ℝ)) :
    ((∀ a, (0 : WithBot ℝ) ≤ roleMargin role (cue a) (carriers a) (lower t a)) →
      groupAllTime E bar role cue carriers ω ≤ t ∧ (t : WithTop ℝ≥0) <
        soloTime iso bar role cue carriers ω) ∧
    ((∃ a, (0 : WithBot ℝ) ≤ roleMargin role (cue a) (carriers a) (lower t a)) →
      groupAnyTime E bar role cue carriers ω ≤ t ∧ (t : WithTop ℝ≥0) <
        soloTime iso bar role cue carriers ω) := by
  have hsolo : (t : WithTop ℝ≥0) < soloTime iso bar role cue carriers ω := by
    apply lt_of_not_ge
    intro hn
    obtain ⟨a,s,hs,hp⟩ := (soloTime_le_iff iso bar role cue carriers ω t).mp hn
    exact (not_le_of_gt (habs s hs a))
      (role_present_mono role (cue a) (carriers a) (fun i hi ↦ hi.trans (hu s hs a i)) hp)
  have hpres (a : A) := role_present_mono role (cue a) (carriers a)
    (fun i hi ↦ hi.trans (hl a i))
  exact ⟨fun hp ↦ ⟨(groupAllTime_le_iff E bar role cue carriers ω t).mpr
    ⟨t,le_rfl,fun a ↦ hpres a (hp a)⟩,hsolo⟩,
    fun ⟨a,hp⟩ ↦ ⟨(groupAnyTime_le_iff E bar role cue carriers ω t).mpr
      ⟨t,le_rfl,a,hpres a hp⟩,hsolo⟩⟩


/-- AS2.3 for the constructed constant-loading group and the own-noise
isolated continuations. The group target-envelope failure is paid once;
each isolated box/comparison is paid once on the same probability space.
Numerical margin enclosures, dynamics and group identification are derived.
The isolated experiments keep their declared primitive data; matching their
preparations is compatible with, but unnecessary for, this enclosure. -/
theorem coupled_isolated_margin_event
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
    (iso : (a : A) → StateExperiment Ω (N a) (n a) (T a) (Λ a) J)
    (hμ : ∀ a, (iso a).ground.μ = E.ground.μ)
    (B : ∀ a, OwnBox (iso a) H) (C : ∀ a, Ω → LoadComparison (B a))
    (hH : ∀ a, H ≤ (iso a).horizon) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (q + (∑ a, ∑ i, 2 * Real.exp (-(b a i)^2 / (2 * ((G a i)^2 * H)))) +
        ∑ a, (B a).errorProbability) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, (∀ t : ℝ≥0, t ≤ H → ∀ a i,
        (groupComparisonMargin E bar b lo false ω t a i ≤ groupActivityMargin E bar t ω a i ∧
          groupActivityMargin E bar t ω a i ≤ groupComparisonMargin E bar b hi true ω t a i) ∧
        (comparisonMargin (C a ω) (bar a) false t i ≤ margin (iso a) ω (bar a) t i ∧
          margin (iso a) ω (bar a) t i ≤ comparisonMargin (C a ω) (bar a) true t i)) ∧
      ∀ role cue carriers,
        (∀ t : ℝ≥0, t ≤ H →
          (∀ s ≤ t, ∀ a, roleMargin role (cue a) (carriers a)
            (comparisonMargin (C a ω) (bar a) true s) < (0 : WithBot ℝ)) →
          ((∀ a, (0 : WithBot ℝ) ≤ roleMargin role (cue a) (carriers a)
            (groupComparisonMargin E bar b lo false ω t a)) →
              groupAllTime E bar role cue carriers ω ≤ t ∧
                (t : WithTop ℝ≥0) < soloTime iso bar role cue carriers ω) ∧
          ((∃ a, (0 : WithBot ℝ) ≤ roleMargin role (cue a) (carriers a)
            (groupComparisonMargin E bar b lo false ω t a)) →
              groupAnyTime E bar role cue carriers ω ≤ t ∧
                (t : WithTop ℝ≥0) < soloTime iso bar role cue carriers ω)) ∧
        ((∀ s ≤ H, ∀ a, roleMargin role (cue a) (carriers a)
          (groupComparisonMargin E bar b hi true ω s a) < (0 : WithBot ℝ)) →
            (H : WithTop ℝ≥0) < groupAnyTime E bar role cue carriers ω) := by
  classical
  have := E.ground.probability
  choose ig ihm imass ie using fun a ↦ meaning_enclosure_own (B a) (C a) (hH a) (bar a)
  let bad : Option A → Set Ω
    | none => common ∪ {ω | ¬ ∀ t : HorizonTime H, ∀ a i,
        |mindActivity ((((E.data.globalData ω).toFinite H).path a) t).val i -
          groupTargetConvolution E ω a i t| ≤ 2 * b a i}
    | some a => (ig a)ᶜ
  let price : Option A → ℝ
    | none => q + ∑ a, ∑ i, 2 * Real.exp (-(b a i)^2 / (2 * ((G a i)^2 * H)))
    | some a => (B a).errorProbability
  have hp : ∀ k, E.ground.μ.real (bad k) ≤ price k := by
    intro k
    cases k with
    | none =>
      exact (measureReal_union_le _ _).trans
        (add_le_add hcommon (constructed_group_numeric_enclosure E H b G hb hG hrow))
    | some a =>
      have ht := probReal_add_probReal_compl (μ := E.ground.μ) (ihm a)
      have hm := imass a
      rw [hμ a] at hm
      change E.ground.μ.real (ig a)ᶜ ≤ (B a).errorProbability
      linarith
  obtain ⟨good, hgm, _, hgood, hmass⟩ := finite_certificate_event E.ground.μ univ
    MeasurableSet.univ (ε := 0) (by simp) bad price hp
    (Q := fun _ ↦ True) (Filter.Eventually.of_forall fun _ ↦ True.intro)
  refine ⟨good, hgm, ?_, ?_⟩
  · simpa only [zero_add, Fintype.sum_option, price] using hmass
  · intro ω hω
    have hen (t : ℝ≥0) (ht : t ≤ H) (a : A) (i : Fin (N a)) :
        (groupComparisonMargin E bar b lo false ω t a i ≤ groupActivityMargin E bar t ω a i ∧
          groupActivityMargin E bar t ω a i ≤ groupComparisonMargin E bar b hi true ω t a i) ∧
        (comparisonMargin (C a ω) (bar a) false t i ≤ margin (iso a) ω (bar a) t i ∧
          margin (iso a) ω (bar a) t i ≤ comparisonMargin (C a ω) (bar a) true t i) := by
      have hnone := (hgood ω hω).2 none
      have hc : ω ∉ common := fun h ↦ hnone (Or.inl h)
      have hn : ∀ s : HorizonTime H, ∀ a i,
          |mindActivity ((((E.data.globalData ω).toFinite H).path a) s).val i -
            groupTargetConvolution E ω a i s| ≤ 2 * b a i := by
        by_contra h
        exact hnone (Or.inr h)
      have htR : (t : ℝ) ≤ H := by exact_mod_cast ht
      let tt : HorizonTime (H : ℝ) := ⟨t,t.coe_nonneg,htR⟩
      have htarget := targetBounds ω hc a i
      have hsub : uIcc (0 : ℝ) (t : ℝ) ⊆ uIcc 0 (H : ℝ) := by
        rw [uIcc_of_le t.coe_nonneg, uIcc_of_le H.coe_nonneg]
        exact Icc_subset_Icc_right htR
      have hconv := group_target_convolution_enclosure E ω a i t.coe_nonneg
        (lo ω a i) (hi ω a i) (htarget.1.mono_set hsub) (htarget.2.1.mono_set hsub)
        (fun s hs ↦ htarget.2.2 s ⟨hs.1,hs.2.trans htR⟩)
      have hnum := abs_le.mp (hn tt a i)
      have hpath := physicalGroupGlobal_path_eq (E.data.globalData ω) H t ht a
      have hia : ω ∈ ig a := by
        by_contra h
        exact (hgood ω hω).2 (some a) h
      have hiso := ie a ω hia t ⟨t.coe_nonneg,htR⟩ i
      constructor
      · dsimp only [groupComparisonMargin, groupActivityMargin, Bool.false_eq_true,
          ite_false, ite_true]
        rw [hpath]
        change groupEnvelopeConvolution E ω a i (lo ω a i) t + -(2 * b a i) - bar a ≤
            mindActivity ((((E.data.globalData ω).toFinite H).path a) tt).val i - bar a ∧
          mindActivity ((((E.data.globalData ω).toFinite H).path a) tt).val i - bar a ≤
            groupEnvelopeConvolution E ω a i (hi ω a i) t + 2 * b a i - bar a
        constructor <;> linarith [hconv.1,hconv.2]
      · simpa only [comparisonMargin, Bool.false_eq_true, ite_false, ite_true,
          sub_eq_add_neg] using hiso
    refine ⟨hen, ?_⟩
    intro role cue carriers
    constructor
    · intro t ht habs
      exact earlier_from_margin_bounds E iso bar ω role cue carriers
        (fun s a ↦ groupComparisonMargin E bar b lo false ω s a)
        (fun s a ↦ comparisonMargin (C a ω) (bar a) true s) t
        (fun a i ↦ (hen t ht a i).1.1)
        (fun s hs a i ↦ (hen s (hs.trans ht) a i).2.2) habs
    · intro habs
      apply lt_of_not_ge
      intro hhit
      obtain ⟨s,hs,a,hp⟩ := (groupAnyTime_le_iff E bar role cue carriers ω H).mp hhit
      exact (not_le_of_gt (habs s hs a))
        (role_present_mono role (cue a) (carriers a)
          (fun i hi ↦ hi.trans (hen s hs a i).1.2) hp)



end
end MindFormal.Awareness
