import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirBaseRisk
import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirGauss
import MindFormal.Run.A641Awareness.ReflectionAllowance

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! 19.29.38: at any noise size a base mind's answer content stays above the zero-target, zero-start
reflected Ornstein–Uhlenbeck path driven by its own original innovation, whose endpoint is
half-normal; so the answer is unaware with probability at most `2α/(χ√(2π))`. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair CountableScopeRepair
  A641Awareness
open scoped NNReal ENNReal

theorem pairLoading_activity_sq (k : Bool) (i : Fin 3) (e : ℝ) :
    loadNormSq (fun j : Fin 36 ↦ e * ((pairLoading k (.inr (.inl i)) j : ℚ) : ℝ)) = e ^ 2 := by
  unfold loadNormSq
  have hs : pairSource (.inr (.inl i) : CoordinateIndex (Fin 3) 2 Unit Unit) = some ⟨9 + i.val, by omega⟩ := rfl
  let j0 : Fin 36 := ⟨9 + i.val + (if k then 18 else 0), by have := i.isLt; split_ifs <;> omega⟩
  rw [Finset.sum_eq_single j0]
  · simp only [pairLoading, hs, j0, ite_true]; push_cast; ring
  · intro j _ hj
    simp only [pairLoading, hs]
    have : ¬ (j.val = 9 + i.val + (if k then 18 else 0)) := fun h ↦ hj (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {B : Fin 36 → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B} {hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s}
  {α : Bool → ℚ} {κ : Bool → Bool} {hα : ∀ a, (baseData (α a) (κ a)).Admissible} {endq : Bool}

/-- A base mind's answer content is below `c` with probability at most `2c/(χ√(2π))`, where
`χ = chi 4 e H` is the scale of the reflected OU endpoint of its own original innovation. -/
theorem base_answer_floor (X : PairSetup ℱ) (a : Bool) {H : ℝ≥0} (hH : 0 < H) {c : ℝ} (hc : 0 < c) :
    μ.real {ω | mindActivity ((famExperiment hB hnull (baseFam α κ hα endq) X).observed.path a H ω) 2 < c} ≤
      2 * c / (ReflectedOU.chi 4 X.e H * √(2 * Real.pi)) := by
  set E := famExperiment hB hnull (baseFam α κ hα endq) X with hEdef
  have he := X.e_pos
  let matrix : Fin 3 → Fin 36 → ℝ := fun i j ↦ X.e * ((pairLoading (κ a) (.inr (.inl i)) j : ℚ) : ℝ)
  have hnorm : loadNormSq (matrix 2) = X.e ^ 2 := pairLoading_activity_sq (κ a) 2 X.e
  have hm : 0 < loadNormSq (matrix 2) := by rw [hnorm]; positivity
  have hsq : Real.sqrt (loadNormSq (matrix 2)) = X.e := by rw [hnorm, Real.sqrt_sq he.le]
  have hloading : ∀ i t ω j, (E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) (.inr (.inl i)) j = matrix i j :=
    fun _ _ _ _ ↦ rfl
  let ν : ℝ≥0 := ⟨4, by norm_num⟩
  have hν : 0 < ν := by change (0 : ℝ) < 4; norm_num
  have hνE : (E.observed.member a).activity.ν = 4 := pair_nu (κ a)
  -- the pathwise comparison
  have hcmp : ∀ᵐ ω ∂μ, ConstantOU.allowance hB (matrix 2) hm ν H ω ≤
      mindActivity (E.observed.path a H ω) 2 := by
    have hn := native_activity E a H 2 ((fam_floor hB hnull _ X a).activity 2) ((fam_floor hB hnull _ X a).upper _)
    have hci := activity_constant_innovation E a H 2 matrix (hloading 2)
    have hdo := ConstantOU.driver_original hB (matrix 2) hm H
    filter_upwards [hn, hci, hdo] with ω hn hci hdo
    obtain ⟨x, w, f, hx, hw, hf, hd, hw0⟩ := hn
    let T : ℝ → ℝ := fun s ↦ GivenCompleteHistory.target E.observed a s.toNNReal ω 2
    have hw' : w = ReflectedOU.loadedPath (Real.sqrt (loadNormSq (matrix 2)))
        (ConstantOU.continuous_version hB (matrix 2) hm) H ω := by
      ext s
      exact (hw s).trans ((hci ⟨s, s.property.1⟩ s.property.2).trans (hdo s).symm)
    have hR := scalarOU_dynamics H.coe_nonneg ν 0 le_rfl w
    have hord := scalar_same_innovation_order H.coe_nonneg (scalarOU H.coe_nonneg ν 0 0 w) x w
      (fun t ↦ (ν : ℝ) * (0 - (scalarOU H.coe_nonneg ν 0 0 w).IccExtend H.coe_nonneg t)) f hR hd
      ⟨H, H.coe_nonneg, le_rfl⟩
      (by rw [scalarOU_initial H.coe_nonneg ν 0 le_rfl w]; exact hd.nonnegative _)
      (fun s _ hs ↦ by
        have hT0 : 0 ≤ T s := le_max_right _ _
        have hfs := hf s
        have hext : (scalarOU H.coe_nonneg ν 0 0 w).IccExtend H.coe_nonneg (s : ℝ) =
            scalarOU H.coe_nonneg ν 0 0 w s := Set.IccExtend_val H.coe_nonneg (scalarOU H.coe_nonneg ν 0 0 w) s
        rw [hext, hfs, hνE]
        have hT0' : 0 ≤ GivenCompleteHistory.target E.observed a ⟨(s : ℝ), s.property.1⟩ ω 2 := le_max_right _ _
        have hν4 : ((ν : ℝ≥0) : ℝ) = 4 := rfl
        rw [hν4]
        change x s ≤ scalarOU H.coe_nonneg ν 0 0 w s at hs
        nlinarith)
    have hxH := hx ⟨H, H.coe_nonneg, le_rfl⟩
    change ReflectedOU.endpoint ν (Real.sqrt (loadNormSq (matrix 2)))
      (ConstantOU.continuous_version hB (matrix 2) hm) H ω ≤ _
    unfold ReflectedOU.endpoint
    rw [← hw']
    rw [hxH] at hord
    exact hord
  -- the law of the endpoint
  have hV : IsBrownianReal (ConstantOU.version hB (matrix 2) hm) μ :=
    (ConstantOU.normalized_brownian hB (matrix 2) hm).toIsPreBrownianReal.isBrownianReal_mk
  have hBn := BrownianFiltration.singleton_natural hV (ConstantOU.measurable_version hB (matrix 2) hm)
  have hG : 0 < Real.sqrt (loadNormSq (matrix 2)) := Real.sqrt_pos.mpr hm
  have hL := ReflectedOU.endpoint_hasLaw hBn hν hG (ConstantOU.continuous_version hB (matrix 2) hm)
    (ConstantOU.measurable_version hB (matrix 2) hm) (ae_of_all _ fun _ _ ↦ rfl) hH
  have hmeas : Measurable (ConstantOU.allowance hB (matrix 2) hm ν H) :=
    ReflectedOU.endpoint_measurable ν _ _ (ConstantOU.measurable_version hB (matrix 2) hm) H
  have hmeas' : Measurable (ReflectedOU.endpoint ν (Real.sqrt (loadNormSq (matrix 2)))
      (ConstantOU.continuous_version hB (matrix 2) hm) H) := hmeas
  have hlaw : μ.real {ω | ConstantOU.allowance hB (matrix 2) hm ν H ω < c} =
      (ReflectedOU.halfNormal (ReflectedOU.chi ν (Real.sqrt (loadNormSq (matrix 2))) H)).real (Iio c) := by
    rw [← hL.map_eq, map_measureReal_apply hmeas' measurableSet_Iio]
    rfl
  have hchi : 0 < ReflectedOU.chi ν (Real.sqrt (loadNormSq (matrix 2))) H :=
    ReflectedOU.chi_pos hν hG hH
  have hbound := halfNormal_Iio_le hchi hc
  rw [← hlaw] at hbound
  have hsub : {ω | mindActivity (E.observed.path a H ω) 2 < c} ≤ᵐ[μ]
      {ω | ConstantOU.allowance hB (matrix 2) hm ν H ω < c} := by
    filter_upwards [hcmp] with ω hω h
    exact lt_of_le_of_lt hω h
  have hmono : μ.real {ω | mindActivity (E.observed.path a H ω) 2 < c} ≤
      μ.real {ω | ConstantOU.allowance hB (matrix 2) hm ν H ω < c} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  rw [hsq] at hbound
  change μ.real {ω | mindActivity (E.observed.path a H ω) 2 < c} ≤ 2 * c / (ReflectedOU.chi (4 : ℝ) X.e H * √(2 * Real.pi))
  have hν4 : ((ν : ℝ≥0) : ℝ) = 4 := rfl
  rw [hν4] at hbound
  linarith

end
end MindFormal.A705SharedDescriptions
