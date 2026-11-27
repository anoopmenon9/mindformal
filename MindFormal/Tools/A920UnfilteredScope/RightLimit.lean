import MindFormal.Tools.A914PrimitiveLaw.Augment
set_option linter.style.header false
set_option linter.style.longLine false

/-! Two independence facts. A σ-field independent of a family together with
part of it splits: the rest of the family is independent of that part joined
with the σ-field. And independence of the future increments of a continuous
process from the information at every later time passes to the information
just after a time, with every null set added. -/

namespace MindFormal.A920UnfilteredScope
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

/-- The σ-field of the increments of a process after `u`. -/
@[reducible] def incrSigma {Ω I : Type*} (X : I → ℝ≥0 → Ω → ℝ) (u : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (p : I × ℝ≥0) ↦ X p.1 (u + p.2) ω - X p.1 u ω) inferInstance

variable {Ω : Type*}

/-- If `m₁` is independent of `m₂` and `m₁ ⊔ m₂` of `m₃`, then `m₁` is independent of
`m₂ ⊔ m₃`. -/
theorem indep_sup_of_indep {m₁ m₂ m₃ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ)
    (h₃ : m₃ ≤ mΩ) (h12 : Indep m₁ m₂ μ) (h123 : Indep (m₁ ⊔ m₂) m₃ μ) :
    Indep m₁ (m₂ ⊔ m₃) μ := by
  let p₂ : Set (Set Ω) := {U | ∃ S T, MeasurableSet[m₂] S ∧ MeasurableSet[m₃] T ∧ U = S ∩ T}
  have hp₂ : IsPiSystem p₂ := by
    rintro _ ⟨S, T, hS, hT, rfl⟩ _ ⟨S', T', hS', hT', rfl⟩ _
    exact ⟨S ∩ S', T ∩ T', hS.inter hS', hT.inter hT', by ext; simp only [mem_inter_iff]; tauto⟩
  have hpm₂ : m₂ ⊔ m₃ = MeasurableSpace.generateFrom p₂ := by
    refine le_antisymm (sup_le (fun S hS ↦ ?_) (fun T hT ↦ ?_))
      (MeasurableSpace.generateFrom_le ?_)
    · exact MeasurableSpace.measurableSet_generateFrom ⟨S, univ, hS, MeasurableSet.univ,
        (inter_univ S).symm⟩
    · exact MeasurableSpace.measurableSet_generateFrom ⟨univ, T, MeasurableSet.univ, hT,
        (univ_inter T).symm⟩
    · rintro _ ⟨S, T, hS, hT, rfl⟩
      exact (le_sup_left (a := m₂) _ hS).inter (le_sup_right (a := m₂) _ hT)
  refine IndepSets.indep h₁ (sup_le h₂ h₃) (@MeasurableSpace.isPiSystem_measurableSet Ω m₁) hp₂
    (@MeasurableSpace.generateFrom_measurableSet Ω m₁).symm hpm₂ ?_
  rw [IndepSets_iff]
  rintro I _ hI ⟨S, T, hS, hT, rfl⟩
  have e1 := (Indep_iff _ _ μ).mp h123 (I ∩ S) T
    ((le_sup_left (a := m₁) _ hI).inter (le_sup_right (a := m₁) _ hS)) hT
  have e2 := (Indep_iff _ _ μ).mp h12 I S hI hS
  have e3 := (Indep_iff _ _ μ).mp h123 S T (le_sup_right (a := m₁) _ hS) hT
  rw [← inter_assoc, e1, e2, e3, mul_assoc]

/-- An event of `m ⊔ null sets` differs from an event of `m` by a null set. -/
theorem exists_ae_eq_of_sup_null' {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {A : Set Ω}
    (hA : MeasurableSet[m ⊔ MeasurableSpace.generateFrom {N | μ N = 0}] A) :
    ∃ A', MeasurableSet[m] A' ∧ A =ᵐ[μ] A' := by
  have hle : m ⊔ MeasurableSpace.generateFrom {N | μ N = 0} ≤ A914PrimitiveLaw.nullMod μ m := by
    refine sup_le (fun A hA ↦ ⟨A, hA, ae_eq_refl _⟩) (MeasurableSpace.generateFrom_le ?_)
    intro N hN
    exact ⟨∅, @MeasurableSet.empty _ m, ae_eq_empty.mpr hN⟩
  exact hle A hA

/-- **Independence just after a time.** The future increments of a continuous process,
independent of `𝒟 u` at every time `u`, are independent of the information just after `s`
with every null set added. -/
theorem indep_rightLimit [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {I : Type*} {X : I → ℝ≥0 → Ω → ℝ} (hX : ∀ i t, Measurable (X i t))
    (hcont : ∀ᵐ ω ∂μ, ∀ i, Continuous fun t ↦ X i t ω)
    (hnull : ∀ N : Set Ω, μ N = 0 → MeasurableSet N)
    (𝒟 : ℝ≥0 → MeasurableSpace Ω) (h𝒟 : ∀ u, 𝒟 u ≤ mΩ)
    (hind : ∀ u, Indep (𝒟 u) (incrSigma X u) μ) (s : ℝ≥0) :
    Indep (⨅ u, ⨅ (_ : u > s), 𝒟 u ⊔ MeasurableSpace.generateFrom {N | μ N = 0})
      (incrSigma X s) μ := by
  have hnl : MeasurableSpace.generateFrom {N : Set Ω | μ N = 0} ≤ mΩ :=
    MeasurableSpace.generateFrom_le fun N hN ↦ hnull N hN
  have hle : (⨅ u, ⨅ (_ : u > s), 𝒟 u ⊔ MeasurableSpace.generateFrom {N | μ N = 0}) ≤ mΩ :=
    (iInf₂_le (s + 1) (lt_add_one s)).trans (sup_le (h𝒟 _) hnl)
  set Y : I × ℝ≥0 → Ω → ℝ := fun p ω ↦ X p.1 (s + p.2) ω - X p.1 s ω
  have hY : ∀ p, AEMeasurable (Y p) μ := fun p ↦ ((hX p.1 _).sub (hX p.1 _)).aemeasurable
  set u : ℕ → ℝ≥0 := fun n ↦ s + ((n : ℝ≥0) + 1)⁻¹
  have hu : Tendsto u atTop (𝓝 s) := by
    have h : Tendsto (fun n : ℕ ↦ ((n : ℝ≥0) + 1)⁻¹) atTop (𝓝 0) := by
      rw [← NNReal.tendsto_coe]
      refine (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n ↦ ?_
      push_cast
      rw [one_div]
    have h2 := (tendsto_const_nhds (x := s)).add h
    rwa [add_zero] at h2
  have hus : ∀ n, u n > s := fun n ↦ lt_add_of_pos_right s (by positivity)
  have key : ∀ A, MeasurableSet[⨅ u, ⨅ (_ : u > s), 𝒟 u ⊔
      MeasurableSpace.generateFrom {N | μ N = 0}] A → ∀ (J : Finset (I × ℝ≥0))
      (f : BoundedContinuousFunction ((p : J) → ℝ) ℝ),
      ∫ ω in A, f (fun p : J ↦ Y p ω) ∂μ = μ.real A * ∫ ω, f (fun p : J ↦ Y p ω) ∂μ := by
    intro A hA J f
    set g : ℕ → Ω → ℝ := fun n ω ↦
      f (fun p : J ↦ X p.1.1 (u n + p.1.2) ω - X p.1.1 (u n) ω) with hg
    have hgm : ∀ n, Measurable (g n) := fun n ↦ f.continuous.measurable.comp
      (Measurable.of_eval fun p ↦ (hX p.1.1 _).sub (hX p.1.1 _))
    have hn : ∀ n, ∫ ω in A, g n ω ∂μ = μ.real A * ∫ ω, g n ω ∂μ := by
      intro n
      have hA' : MeasurableSet[𝒟 (u n) ⊔ MeasurableSpace.generateFrom {N | μ N = 0}] A :=
        (iInf₂_le (u n) (hus n) : _ ≤ 𝒟 (u n) ⊔ _) A hA
      obtain ⟨A', hA'm, hAe⟩ := exists_ae_eq_of_sup_null' hA'
      have hm₂ : incrSigma X (u n) ≤ mΩ := (Measurable.of_eval fun p : I × ℝ≥0 ↦
        (hX p.1 _).sub (hX p.1 _)).comap_le
      have hgm₂ : StronglyMeasurable[incrSigma X (u n)] (g n) := by
        have hc : Measurable[incrSigma X (u n)]
            (fun ω (p : I × ℝ≥0) ↦ X p.1 (u n + p.2) ω - X p.1 (u n) ω) :=
          Measurable.of_comap_le le_rfl
        have hJ : Measurable fun (z : I × ℝ≥0 → ℝ) (p : J) ↦ z p.1 :=
          Measurable.of_eval fun p ↦ measurable_pi_apply _
        have hc' : Measurable[incrSigma X (u n)] (g n) := f.continuous.measurable.comp (hJ.comp hc)
        exact hc'.stronglyMeasurable
      have hce := condExp_indep_eq hm₂ (h𝒟 (u n)) hgm₂ (hind (u n)).symm
      have hint : Integrable (g n) μ := Integrable.of_bound (hgm n).aestronglyMeasurable ‖f‖
        (.of_forall fun ω ↦ f.norm_coe_le_norm _)
      calc ∫ ω in A, g n ω ∂μ = ∫ ω in A', g n ω ∂μ := setIntegral_congr_set hAe
        _ = ∫ ω in A', (μ[g n | 𝒟 (u n)]) ω ∂μ :=
          (setIntegral_condExp (h𝒟 (u n)) hint hA'm).symm
        _ = ∫ ω in A', (∫ x, g n x ∂μ) ∂μ := integral_congr_ae (ae_restrict_of_ae hce)
        _ = μ.real A' * ∫ x, g n x ∂μ := by rw [setIntegral_const, smul_eq_mul]
        _ = μ.real A * ∫ x, g n x ∂μ := by rw [Measure.real, Measure.real, measure_congr hAe]
    have hlim : ∀ ν : Measure Ω, IsFiniteMeasure ν → (∀ᵐ ω ∂ν, ∀ i, Continuous fun t ↦ X i t ω) →
        Tendsto (fun n ↦ ∫ ω, g n ω ∂ν) atTop (𝓝 (∫ ω, f (fun p : J ↦ Y p ω) ∂ν)) := by
      intro ν _ hc
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
        (fun n ↦ (hgm n).aestronglyMeasurable) (integrable_const _)
        (fun n ↦ .of_forall fun ω ↦ f.norm_coe_le_norm _) ?_
      filter_upwards [hc] with ω hc
      apply (f.continuous.tendsto _).comp
      apply tendsto_pi_nhds.mpr
      intro p
      exact ((hc p.1.1).tendsto _ |>.comp (hu.add_const p.1.2)).sub ((hc p.1.1).tendsto _ |>.comp hu)
    have hA1 := hlim (μ.restrict A) inferInstance (ae_restrict_of_ae hcont)
    have hU1 := (hlim μ inferInstance hcont).const_mul (μ.real A)
    simp_rw [hn] at hA1
    exact tendsto_nhds_unique hA1 hU1
  exact indep_comap_process_of_bcf hle hY fun A hA J f ↦ key A hA J f

end
end MindFormal.A920UnfilteredScope
