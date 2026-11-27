import MindFormal.Tools.AgreementClosure.RareHazard
import MindFormal.Tools.BrownianFiltration
set_option linter.style.header false

/-! Rare encounters from actual future Brownian increments. The chance
is uniform on every incoming event in the native ground's filtration. -/

namespace MindFormal.AgreementClosure
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

def meeting (B : J → ℝ≥0 → Ω → ℝ) (j : J) (k : ℕ) : Set Ω :=
  {ω | B j (k + 1) ω - B j k ω ≤ threshold k}

def noMeeting (B : J → ℝ≥0 → Ω → ℝ) (j : J) (m : ℕ) : Set Ω :=
  {ω | ∀ k < m, ω ∉ meeting B j k}

omit [IsProbabilityMeasure μ] in
theorem meeting_known (hB : BrownianFiltration μ ℱ B) (j : J) (k : ℕ)
    {H : ℝ≥0} (hk : (k + 1 : ℝ≥0) ≤ H) :
    MeasurableSet[ℱ H] (meeting B j k) :=
  measurableSet_le ((hB.measurable_le j hk).sub
    (hB.measurable_le j ((le_add_of_nonneg_right zero_le_one).trans hk))) measurable_const

omit [IsProbabilityMeasure μ] in
theorem meeting_measurable (hB : BrownianFiltration μ ℱ B) (j : J) (k : ℕ) :
    MeasurableSet (meeting B j k) :=
  (ℱ.le _) _ (meeting_known hB j k le_rfl)

omit [IsProbabilityMeasure μ] in
theorem meeting_mass (hB : BrownianFiltration μ ℱ B) (j : J) (k : ℕ) :
    μ.real (meeting B j k) = rareHazard k := by
  have hl : HasLaw (fun ω ↦ B j (k + 1) ω - B j k ω) (gaussianReal 0 1) μ := by
    convert (hB.brownian j).hasLaw_sub ((k : ℝ≥0) + 1) (k : ℝ≥0) using 1
    norm_num [Real.nndist_eq, NNReal.coe_add, NNReal.coe_one, add_sub_cancel_left]
  exact (hl.measureReal_eq (measurableSet_Iic (a := threshold k))).trans (threshold_mass k)

/-- Independence from the complete past, not merely from previous coins. -/
theorem meeting_on_history (hB : BrownianFiltration μ ℱ B) (j : J) (k : ℕ)
    {S : Set Ω} (hS : MeasurableSet[ℱ (k : ℝ≥0)] S) :
    μ.real (S ∩ meeting B j k) = μ.real S * rareHazard k := by
  let f : Ω → ℝ := S.indicator (fun _ ↦ 1)
  have hf : Measurable[ℱ (k : ℝ≥0)] f := measurable_const.indicator hS
  have hf' : Measurable f := hf.mono (ℱ.le _) le_rfl
  have hg : Measurable (fun ω ↦ B j (k + 1) ω - B j k ω) :=
    (hB.measurable j _).sub (hB.measurable j _)
  have hi := (indepFun_iff_indepSet_preimage hf' hg).mp
    (hB.indepFun_increment j (le_add_of_nonneg_right zero_le_one) hf)
    {1} (Iic (threshold k)) (measurableSet_singleton _) measurableSet_Iic
  have he : f ⁻¹' {1} = S := by
    ext ω
    by_cases hω : ω ∈ S <;> simp [f, hω]
  rw [he] at hi
  have h := congrArg ENNReal.toReal hi.measure_inter_eq_mul
  simp only [ENNReal.toReal_mul] at h
  change μ.real (S ∩ meeting B j k) = μ.real S * μ.real (meeting B j k) at h
  rwa [meeting_mass hB j k] at h

omit [IsProbabilityMeasure μ] in
theorem noMeeting_known (hB : BrownianFiltration μ ℱ B) (j : J) (m : ℕ) :
    MeasurableSet[ℱ (m : ℝ≥0)] (noMeeting B j m) := by
  simp only [noMeeting, ofPred_forall]
  apply MeasurableSet.iInter
  intro k
  by_cases hk : k < m
  · simp only [hk, iInter_true]
    change MeasurableSet[ℱ (m : ℝ≥0)] (meeting B j k)ᶜ
    exact (meeting_known hB j k (H := (m : ℝ≥0))
      (by exact_mod_cast (Nat.succ_le_iff.mpr hk))).compl
  · simp [hk]

omit [IsProbabilityMeasure μ] in
theorem noMeeting_measurable (hB : BrownianFiltration μ ℱ B) (j : J) (m : ℕ) :
    MeasurableSet (noMeeting B j m) :=
  (ℱ.le _) _ (noMeeting_known hB j m)

omit mΩ in
theorem noMeeting_step (j : J) (m : ℕ) :
    noMeeting B j (m + 1) = noMeeting B j m \ meeting B j m := by
  ext ω
  change (∀ k < m + 1, ω ∉ meeting B j k) ↔
    (∀ k < m, ω ∉ meeting B j k) ∧ ω ∉ meeting B j m
  constructor
  · exact fun h ↦ ⟨fun k hk ↦ h k (by omega), h m (by omega)⟩
  · intro h k hk
    by_cases he : k = m
    · simpa only [he] using h.2
    · exact h.1 k (by omega)

theorem noMeeting_mass (hB : BrownianFiltration μ ℱ B) (j : J) (m : ℕ) :
    μ.real (noMeeting B j m) = (m + 2 : ℝ) / (2 * (m + 1)) := by
  suffices μ.real (noMeeting B j m) = SparseAgreement.survivalProduct rareHazard m by
    rw [this, rare_product]
  induction m with
  | zero => simp [noMeeting, SparseAgreement.survivalProduct]
  | succ m ih =>
    have he : noMeeting B j m \ meeting B j m =
        noMeeting B j m \ (noMeeting B j m ∩ meeting B j m) := by
      ext ω; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
    rw [noMeeting_step, he,
      measureReal_sdiff inter_subset_left
        ((noMeeting_measurable hB j m).inter (meeting_measurable hB j m)),
      meeting_on_history hB j m (noMeeting_known hB j m), ih]
    simp only [SparseAgreement.survivalProduct, Finset.prod_range_succ]
    ring

omit mΩ in
theorem noMeeting_antitone (j : J) : Antitone (noMeeting B j) :=
  fun _ _ hmn _ hω k hk ↦ hω k (hk.trans_le hmn)

theorem rare_survival_limit :
    Tendsto (fun m : ℕ ↦ (m + 2 : ℝ) / (2 * (m + 1))) atTop (𝓝 (1/2 : ℝ)) := by
  have hz : Tendsto (fun m : ℕ ↦ 1 / (m + 1 : ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (tendsto_add_atTop_iff_nat 1).mpr tendsto_one_div_atTop_nhds_zero_nat
  have he (m : ℕ) : (m + 2 : ℝ) / (2 * (m + 1)) = 1/2 + (1/2) * (1/(m + 1)) := by
    have hm : (m + 1 : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  simp_rw [he]
  simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul hz)

theorem neverMeeting_mass (hB : BrownianFiltration μ ℱ B) (j : J) :
    μ.real (⋂ m, noMeeting B j m) = 1/2 := by
  have hc := tendsto_measure_iInter_atTop
    (fun m ↦ (noMeeting_measurable hB j m).nullMeasurableSet)
    (noMeeting_antitone j) ⟨0, measure_ne_top μ _⟩
  have hr := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hc
  change Tendsto (fun m ↦ μ.real (noMeeting B j m)) atTop
    (𝓝 (μ.real (⋂ m, noMeeting B j m))) at hr
  simp only [noMeeting_mass hB j] at hr
  exact tendsto_nhds_unique hr rare_survival_limit

end
end MindFormal.AgreementClosure
