import MindFormal.Tools.A699Shared.CutFiltration
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}

/-- An event known at deterministic time i is known at the stopping
cut on the part of the experiment where that cut is at or after i. -/
theorem past_event_at_cut {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ)
    (i : ℝ≥0) {s : Set Ω} (hs : MeasurableSet[ℱ i] s) :
    MeasurableSet[hσ.measurableSpace] (s ∩ {ω | (i : WithTop ℝ≥0) ≤ σ ω}) := by
  have hi := isStoppingTime_const ℱ i
  have hs' : MeasurableSet[hi.measurableSpace] s := by
    change MeasurableSet[(isStoppingTime_const ℱ i).measurableSpace] s
    rw [IsStoppingTime.measurableSpace_const]
    exact hs
  exact ((hi.min hσ).measurableSpace_mono hσ (fun _ ↦ min_le_right _ _)) _
    (IsStoppingTime.measurableSet_inter_le hi hσ s hs')

def pastOmega {σ : Ω → WithTop ℝ≥0} (i : ℝ≥0) (ω₀ : Ω) (ω : Ω) : Ω :=
  if (i : WithTop ℝ≥0) ≤ σ ω then ω else ω₀

theorem pastOmega_measurable {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ)
    (i : ℝ≥0) (ω₀ : Ω) :
    @Measurable Ω Ω hσ.measurableSpace (ℱ i) (pastOmega (σ := σ) i ω₀) := by
  intro s hs
  have hp := past_event_at_cut hσ i hs
  have hA := hσ.measurableSet_ge' i
  by_cases h₀ : ω₀ ∈ s
  · convert hp.union hA.compl using 1
    ext ω
    simp only [mem_preimage, pastOmega, mem_union, mem_inter_iff, mem_ofPred_eq,
      mem_compl_iff]
    split_ifs <;> simp_all
  · convert hp using 1
    ext ω
    simp only [mem_preimage, pastOmega, mem_inter_iff, mem_ofPred_eq]
    split_ifs <;> simp_all

/-- Joint evaluation of a progressive stream at any measurable family
of times bounded by a stopping cut is measurable for that cut. The
parameter space is arbitrary; no completion or right continuity is used. -/
theorem progressive_before_cut {P E : Type*} [mP : MeasurableSpace P] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : ℝ≥0 → Ω → E}
    (hX : IsStronglyProgressive ℱ X) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)))
    {θ : P × Ω → ℝ≥0}
    (hr : @Measurable (P × Ω) ℝ≥0 (mP.prod hσ.measurableSpace) inferInstance θ)
    (hle : ∀ z, θ z ≤ σ z.2) :
    @Measurable (P × Ω) E (mP.prod hσ.measurableSpace) inferInstance
      (fun z ↦ X (θ z) z.2) := by
  classical
  by_cases hΩ : Nonempty Ω
  · let ω₀ : Ω := Classical.choice hΩ
    have hEndRaw : Measurable[hσ.measurableSpace] (fun ω ↦ X (σ ω) ω) :=
      GroupsWorld.measurable_progressive_sample hX hσ
    have hpast (i : ℝ≥0) : @Measurable Ω Ω hσ.measurableSpace (ℱ i)
        (pastOmega (σ := fun ω ↦ (σ ω : WithTop ℝ≥0)) i ω₀) :=
      pastOmega_measurable hσ i ω₀
    let : MeasurableSpace Ω := hσ.measurableSpace
    have hσm : Measurable (fun z : P × Ω ↦ σ z.2) :=
      (hσ.measurable.untopD 0).comp measurable_snd
    let qtime (q : ℚ) : ℝ≥0 := (q : ℝ).toNNReal
    let patch (q : ℚ) (z : P × Ω) : E :=
      X (min (θ z) (qtime q))
        (pastOmega (σ := fun ω ↦ (σ ω : WithTop ℝ≥0)) (qtime q) ω₀ z.2)
    have hp (q : ℚ) : Measurable (patch q) := by
      have hu := (hX (qtime q)).measurable
      have htime : Measurable (fun z : P × Ω ↦
          (⟨min (θ z) (qtime q),
            by exact min_le_right (θ z) (qtime q)⟩ : Iic (qtime q))) :=
        (hr.min measurable_const).subtype_mk
      exact hu.comp (htime.prodMk
        ((hpast (qtime q)).comp measurable_snd))
    let D (q : ℚ) : Set (P × Ω) :=
      {z | θ z ≤ qtime q ∧ qtime q ≤ σ z.2}
    have hD (q : ℚ) : MeasurableSet (D q) := by
      exact (measurableSet_le (f := fun z : P × Ω ↦ θ z)
        (g := fun _ ↦ qtime q) hr measurable_const).inter
        (measurableSet_le (f := fun _ ↦ qtime q)
          (g := fun z : P × Ω ↦ σ z.2) measurable_const hσm)
    have hend : Measurable (fun z : P × Ω ↦ X (σ z.2) z.2) :=
      hEndRaw.comp measurable_snd
    have hT : MeasurableSet {z : P × Ω | θ z = σ z.2} :=
      measurableSet_eq_fun hr hσm
    have hm : Measurable (fun z : P × Ω ↦ X (θ z) z.2) := by
      intro s hs
      have he : (fun z : P × Ω ↦ X (θ z) z.2) ⁻¹' s =
          ({z | θ z = σ z.2} ∩ (fun z ↦ X (σ z.2) z.2) ⁻¹' s) ∪
          ⋃ q : ℚ, D q ∩ patch q ⁻¹' s := by
        ext z
        simp only [mem_preimage, mem_union, mem_inter_iff, mem_ofPred_eq, mem_iUnion]
        constructor
        · intro hz
          by_cases hzT : θ z = σ z.2
          · exact Or.inl ⟨hzT, by simpa only [hzT] using hz⟩
          · right
            have hlt : (θ z : ℝ) < σ z.2 :=
              NNReal.coe_lt_coe.mpr (lt_of_le_of_ne (hle z) hzT)
            obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlt
            have hq0 : 0 ≤ (q : ℝ) := (θ z).coe_nonneg.trans hq₁.le
            have heq : (qtime q : ℝ) = q := Real.coe_toNNReal _ hq0
            have hq : θ z ≤ qtime q ∧ qtime q ≤ σ z.2 := by
              constructor <;> apply NNReal.coe_le_coe.mp <;> rw [heq]
              · exact hq₁.le
              · exact hq₂.le
            refine ⟨q, hq, ?_⟩
            simpa only [patch, min_eq_left hq.1, pastOmega,
              ite_eq_left (WithTop.coe_le_coe.mpr hq.2)] using hz
        · rintro (⟨he, hz⟩ | ⟨q, hq, hz⟩)
          · simpa only [he] using hz
          · simpa only [patch, min_eq_left hq.1, pastOmega,
              ite_eq_left (WithTop.coe_le_coe.mpr hq.2)] using hz
      rw [he]
      exact (hT.inter (hend hs)).union (MeasurableSet.iUnion fun q ↦ (hD q).inter (hp q hs))
    exact hm
  · have : IsEmpty Ω := not_nonempty_iff.mp hΩ
    exact StronglyMeasurable.of_subsingleton_dom.measurable


/-- Exact progressive transport of an arbitrary received stream through
any finite stopping cut, with its actual elapsed stopping filtration. -/
theorem cut_progressive {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : ℝ≥0 → Ω → E} (hX : IsStronglyProgressive ℱ X) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    IsStronglyProgressive (cutFiltration hτ) (fun t ω ↦ X (τ ω + t) ω) := by
  intro T
  let hσ := cut_add_stopping hτ T
  have ht : Measurable[hσ.measurableSpace] τ := by
    have h := hτ.measurableSpace_mono hσ
      (fun ω ↦ WithTop.coe_le_coe.mpr (le_self_add : τ ω ≤ τ ω + T))
    exact (hτ.measurable.untopD 0).mono h le_rfl
  have hr : @Measurable (Iic T × Ω) ℝ≥0
      (MeasurableSpace.prod inferInstance hσ.measurableSpace) inferInstance
      (fun z ↦ τ z.2 + z.1) :=
    (ht.comp measurable_snd).add (measurable_subtype_coe.comp measurable_fst)
  exact (progressive_before_cut hX hσ hr
    (fun z ↦ add_le_add le_rfl z.1.property)).stronglyMeasurable

end
end MindFormal.A699Shared
