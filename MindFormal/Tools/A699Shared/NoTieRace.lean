import MindFormal.Tools.A699Shared.SymmetricRace
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [MeasurableSpace Ω] in
theorem strictFirst_relabel {I : Type*} (τ : I → Ω → ℝ≥0∞)
    (p : I ≃ I) (i : I) (H : ℝ≥0∞) :
    strictFirst (fun j ↦ τ (p j)) i H = strictFirst τ (p i) H := by
  ext ω
  constructor
  · rintro ⟨hH,h⟩
    refine ⟨hH,fun j hj ↦ ?_⟩
    have hj' : p.symm j ≠ i := by intro he; apply hj; rw [← he,p.apply_symm_apply]
    simpa only [p.apply_symm_apply] using h (p.symm j) hj'
  · rintro ⟨hH,h⟩
    exact ⟨hH,fun j hj ↦ h (p j) (fun he ↦ hj (p.injective he))⟩

/-- Equal first-label masses and absence of finite ties split the total
arrival mass equally. Coordinates may interact; independence is not
required. Native consumers derive the two hypotheses from permutation
covariance and absolute continuity of their complete dynamics. -/
theorem first_mass_of_symmetry {n : ℕ} (τ : Fin (n + 1) → Ω → ℝ≥0∞)
    (hm : ∀ j, Measurable (τ j)) (H : ℝ≥0∞)
    (hnt : ∀ᵐ ω ∂μ, ∀ j k, τ j ω ≤ H → τ j ω = τ k ω → j = k)
    (hsym : ∀ i j, μ (strictFirst τ i H) = μ (strictFirst τ j H))
    (i : Fin (n + 1)) :
    μ.real (strictFirst τ i H) = μ.real {ω | ∃ j, τ j ω ≤ H}/(n+1) := by
  classical
  have hu : (⋃ j, strictFirst τ j H) =ᵐ[μ] {ω | ∃ j, τ j ω ≤ H} := by
    filter_upwards [hnt] with ω hω
    apply propext
    constructor
    · intro hh
      obtain ⟨j,hj⟩ := mem_iUnion.mp hh
      exact ⟨j,hj.1⟩
    · rintro ⟨j,hj⟩
      obtain ⟨k,_,hk⟩ := Set.exists_min_image (univ : Set (Fin (n+1)))
        (fun k ↦ τ k ω) (Set.toFinite _) ⟨j,mem_univ j⟩
      have hkH : τ k ω ≤ H := (hk j (mem_univ j)).trans hj
      apply mem_iUnion.mpr
      refine ⟨k,hkH,fun l hl ↦ ?_⟩
      exact lt_of_le_of_ne (hk l (mem_univ l)) (fun heq ↦ hl (hω k l hkH heq).symm)
  have hu' : μ.real {ω | ∃ j, τ j ω ≤ H} = ∑ j, μ.real (strictFirst τ j H) :=
    (congrArg ENNReal.toReal (measure_congr hu)).symm.trans
      (measureReal_iUnion_fintype (strictFirst_disjoint τ H)
        (fun j ↦ strictFirst_measurable τ hm j H))
  have hm' j : μ.real (strictFirst τ j H) = μ.real (strictFirst τ i H) :=
    congrArg ENNReal.toReal (hsym j i)
  simp_rw [hm'] at hu'
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one] at hu'
  apply (eq_div_iff (by positivity : (n : ℝ)+1 ≠ 0)).mpr
  linarith

end
end MindFormal.A699Shared
