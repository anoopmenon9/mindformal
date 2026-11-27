import MindFormal.Chapters.Ch10.A695LogicPaper.Margins

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open CountableScopeRepair OriginalWindows A630NativeMargins Logic Logic.L82 ReflectedOU
open scoped NNReal ENNReal BigOperators Topology

/-- Deterministic LM1.6 implication for an arbitrary native scalar
activity equation. The entering and complete target errors are the printed
certificate; no activity error or successful read is a supplied premise. -/
theorem scalar_disagreement_excursion {Ω : Type*} {H : ℝ≥0} {ν : ℝ}
    (hν : 0 < ν) (x w : C(HorizonTime H, ℝ))
    (target : ℝ → ℝ) (htarget : IntervalIntegrable target volume 0 H)
    (hx : ScalarDynamics H.coe_nonneg x w
      (fun s ↦ ν * (target s - x.IccExtend H.coe_nonneg s)))
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hw : ∀ t, w t = X ⟨t, t.property.1⟩ ω)
    (hz : w ⟨0, le_rfl, H.coe_nonneg⟩ = 0)
    (referenceTarget : ℝ → ℝ)
    (hreference : IntervalIntegrable referenceTarget volume 0 H)
    {referenceStart d0 bar : ℝ} (hstartRef : 0 ≤ referenceStart) (hd0 : 0 ≤ d0)
    (htargetRef : ∀ s ∈ Icc (0 : ℝ) H, 0 ≤ referenceTarget s)
    (d : ℝ → ℝ) (hd : IntervalIntegrable d volume 0 H)
    (hn : ∀ s ∈ Icc (0 : ℝ) H, 0 ≤ d s)
    (hstart : |x ⟨0, le_rfl, H.coe_nonneg⟩ - referenceStart| ≤ d0)
    (henv : ∀ s ∈ Icc (0 : ℝ) H, |target s - referenceTarget s| ≤ d s)
    (hwrong : ¬ (bar ≤ x ⟨H, H.coe_nonneg, le_rfl⟩ ↔ bar ≤
      Logic.L82.referenceActivity H.coe_nonneg ν referenceStart referenceTarget hreference
        ⟨H, H.coe_nonneg, le_rfl⟩)) :
    let t : HorizonTime H := ⟨H, H.coe_nonneg, le_rfl⟩
    let r := Logic.L82.referenceActivity H.coe_nonneg ν referenceStart referenceTarget hreference t
    let D := historyBudget ν d0 d t
    ∃ s ≤ H, (|r-bar|-D)/2 ≤ |discountedPrimitive ν H X s ω| := by
  dsimp only
  let t : HorizonTime H := ⟨H, H.coe_nonneg, le_rfl⟩
  let r := Logic.L82.referenceActivity H.coe_nonneg ν referenceStart referenceTarget hreference t
  let Z := lift H.coe_nonneg ν (historyDriver H.coe_nonneg ν
    (x ⟨0, le_rfl, H.coe_nonneg⟩) w target htarget)
  let W := lift H.coe_nonneg ν w
  obtain ⟨smax, _, hmax⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (HorizonTime H))).exists_isMaxOn
      ⟨⟨0, le_rfl, H.coe_nonneg⟩, Set.mem_univ _⟩ W.continuous.abs.continuousOn
  let b := |W smax|
  have hb : 0 ≤ b := abs_nonneg _
  have hnoise : ∀ s : HorizonTime H, |W s| ≤ b := fun s ↦
    hmax (Set.mem_univ s)
  have hclose : ∀ s : HorizonTime H, s ≤ t →
      |Z s-Logic.L82.referenceZ H.coe_nonneg ν referenceStart referenceTarget hreference s| ≤
        d0+ν*(∫ z in (0 : ℝ)..H, Real.exp (ν*z)*d z)+b := by
    intro s hst
    have hasub : uIcc (0 : ℝ) (s : ℝ) ⊆ uIcc (0 : ℝ) H := by
      rw [uIcc_of_le s.property.1, uIcc_of_le H.coe_nonneg]
      exact Icc_subset_Icc le_rfl s.property.2
    have hactual := htarget.continuousOn_mul
      (show ContinuousOn (fun z : ℝ ↦ Real.exp (ν*z)) (uIcc 0 H) by fun_prop)
    have href := hreference.continuousOn_mul
      (show ContinuousOn (fun z : ℝ ↦ Real.exp (ν*z)) (uIcc 0 H) by fun_prop)
    have hdiff : (∫ z in (0 : ℝ)..(s : ℝ), Real.exp (ν*z)*target z)-
        (∫ z in (0 : ℝ)..(s : ℝ), Real.exp (ν*z)*referenceTarget z) =
        ∫ z in (0 : ℝ)..(s : ℝ), Real.exp (ν*z)*(target z-referenceTarget z) := by
      rw [← intervalIntegral.integral_sub (hactual.mono_set hasub) (href.mono_set hasub)]
      apply intervalIntegral.integral_congr
      intro z _
      ring
    have hi := prefix_weighted_abs_bound (nu := ν) H.coe_nonneg
      (fun z ↦ target z-referenceTarget z) d hd hn henv t s hst
    have hZ := historyDriver_lift_formula H.coe_nonneg ν
      (x ⟨0, le_rfl, H.coe_nonneg⟩) w target htarget s
    change Z s = _ at hZ
    rw [hZ, hz, sub_zero]
    change |(_+_+_)-(referenceStart+ν*(∫ z in (0 : ℝ)..(s : ℝ),
      Real.exp (ν*z)*referenceTarget z))| ≤ _
    have he : (x ⟨0, le_rfl, H.coe_nonneg⟩+
        ν*(∫ z in (0 : ℝ)..(s : ℝ), Real.exp (ν*z)*target z)+W s)-
        (referenceStart+ν*(∫ z in (0 : ℝ)..(s : ℝ), Real.exp (ν*z)*referenceTarget z)) =
        (x ⟨0, le_rfl, H.coe_nonneg⟩-referenceStart)+
          ν*(∫ z in (0 : ℝ)..(s : ℝ), Real.exp (ν*z)*(target z-referenceTarget z))+W s := by
      rw [← hdiff]
      ring
    rw [he]
    apply (abs_add_le _ _).trans
    apply add_le_add _ (hnoise s)
    apply (abs_add_le _ _).trans
    apply add_le_add hstart
    rw [abs_mul, abs_of_pos hν]
    exact mul_le_mul_of_nonneg_left hi hν.le
  have herr := reflected_reference_error H.coe_nonneg hν.le hstartRef
    referenceTarget hreference htargetRef Z t
    (add_nonneg (add_nonneg hd0 (mul_nonneg hν.le
      (weighted_integral_nonnegative d hn t))) hb) hclose
  have hidentity := scalar_history_identity H.coe_nonneg (⟨ν, hν.le⟩ : ℝ≥0)
    x w target htarget hx
  have hxt : x t = Real.exp (-ν*H)*floorReflection Z t := congrArg (fun p ↦ p t) hidentity
  rw [← hxt] at herr
  have hcost := disagreement_cost hwrong
  have hcancel : Real.exp (-ν*H)*Real.exp (ν*H) = 1 := by
    rw [← Real.exp_add, show -ν*(H : ℝ)+ν*H = 0 by ring, Real.exp_zero]
  refine ⟨⟨smax, smax.property.1⟩, smax.property.2, ?_⟩
  have hb_eq : b = Real.exp (ν*H)*
      |discountedPrimitive ν H X ⟨smax, smax.property.1⟩ ω| := by
    change |lift H.coe_nonneg ν w smax| = _
    rw [weighted_lift ν X ω w hw smax, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [hb_eq] at herr
  have halg : 2*Real.exp (-ν*H)*
      (d0+ν*(∫ z in (0 : ℝ)..H, Real.exp (ν*z)*d z)+
        Real.exp (ν*H)*|discountedPrimitive ν H X ⟨smax, smax.property.1⟩ ω|) =
      historyBudget ν d0 d t+
        2*|discountedPrimitive ν H X ⟨smax, smax.property.1⟩ ω| := by
    unfold historyBudget
    change _ = 2*Real.exp (-ν*H)*(d0+ν*(∫ z in (0 : ℝ)..H,
      Real.exp (ν*z)*d z))+_
    calc
      _ = 2*Real.exp (-ν*H)*(d0+ν*(∫ z in (0 : ℝ)..H,
          Real.exp (ν*z)*d z))+2*(Real.exp (-ν*H)*Real.exp (ν*H))*
          |discountedPrimitive ν H X ⟨smax, smax.property.1⟩ ω| := by ring
      _ = _ := by rw [hcancel, mul_one]
  change |x t-r| ≤ _ at herr
  change |r-bar| ≤ |x t-r| at hcost
  rw [halg] at herr
  change (|r-bar|-historyBudget ν d0 d t)/2 ≤ _
  linarith

end
end MindFormal.A695LogicPaper
