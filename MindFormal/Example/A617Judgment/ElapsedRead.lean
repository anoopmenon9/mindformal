import MindFormal.Example.A617Judgment.ElapsedParameters
import MindFormal.Example.A617Judgment.FiveNumerics
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Judgment.Elapsed
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Noise → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {z late : Bool} {r : Native z late hB} (L : r.Regulator)

theorem target_error (i : Fin 5) :
    comparisonTargetError 1 (load z) (fun _ ↦ 21 / 1000) i ≤ 1 / 100 := by
  cases z <;> fin_cases i <;> norm_num [comparisonTargetError,comparisonPool,pool,
    load,old,fresh,Fin.sum_univ_succ]

theorem reference_eq {t : ℝ} (ht : t ∈ Icc 0 (1 / 2 : ℝ)) (i : Fin 5) :
    (comparison L).reference i t =
      Real.exp (-10 * t) * mindActivity (start z) i+
      (1 - Real.exp (-10 * t)) * normalizedTarget 1 (1 / 100) (load z) i := by
  have hm : min t (2 : ℝ)⁻¹ = t :=
    min_eq_left (by simpa only [one_div] using ht.2)
  norm_num [A595Finite.Read.reference,comparison,piecewiseComparison,comparisonWeight,
    complete,PreparedNative.complete,PrimitiveGroup.NativeContinuation.Regulator.observed,
    primitive,mind,RationalMind.toInstance,data,FiveContent.data,
    min_eq_right ht.1,hm]
  exact Or.inl (sub_eq_zero.mpr (min_eq_left ht.2).symm)

theorem error_le {t : ℝ} (ht : t ∈ Icc 0 (1 / 2 : ℝ)) (i : Fin 5) :
    (comparison L).errorBound i t ≤ 11 / 1000 := by
  have he0 := (Real.exp_pos (-10 * t)).le
  have he1 : Real.exp (-10 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
  have hE := mul_le_mul_of_nonneg_left (target_error (z:=z) i)
    (sub_nonneg.mpr he1)
  have hid : (comparison L).errorBound i t = (1 - Real.exp (-10 * t))*
      comparisonTargetError 1 (load z) (fun _ ↦ 21 / 1000) i + 4 / 100000 := by
    have hm : min t (2 : ℝ)⁻¹ = t :=
      min_eq_left (by simpa only [one_div] using ht.2)
    norm_num [A595Finite.Read.errorBound,comparison,comparisonWeight,parameters,
      complete,PreparedNative.complete,PrimitiveGroup.NativeContinuation.Regulator.observed,
      primitive,mind,RationalMind.toInstance,data,FiveContent.data,
      min_eq_right ht.1,hm]
    exact Or.inl (sub_eq_zero.mpr (min_eq_left ht.2).symm)
  rw [hid]
  nlinarith

theorem reference_contrast {t : ℝ} (ht : t ∈ Icc 0 (1 / 2 : ℝ)) :
    (comparison L).reference (old z) t - (comparison L).reference (fresh z) t =
      Real.exp (-10 * t) / 4 - (1 - Real.exp (-10 * t)) * 5 / 14 := by
  rw [reference_eq L ht,reference_eq L ht]
  cases z <;> norm_num [start,mindActivity,load,old,fresh,normalizedTarget,pool,
    Fin.sum_univ_succ] <;> ring

theorem early_margin : 1 / 10 < (comparison L).reference (old z) (1 / 100)-
    (comparison L).reference (fresh z) (1 / 100) - 2 * (11 / 1000) := by
  rw [reference_contrast L (by constructor <;> norm_num)]
  have he := Real.add_one_le_exp (-(1 / 10 : ℝ))
  norm_num only [neg_mul,one_mul] at *
  have heq : -(10 : ℝ) * (1 / 100) = -(1 / 10 : ℝ) := by norm_num
  nlinarith

theorem late_margin : 1 / 4 < (comparison L).reference (fresh z) (1 / 2)-
    (comparison L).reference (old z) (1 / 2) - 2 * (11 / 1000) := by
  have hc := reference_contrast L (t:=1 / 2) (by constructor <;> norm_num)
  have he : Real.exp (-5 : ℝ) ≤ 1 / 100 := by
    have hx : Real.exp (-5 : ℝ) = Real.exp (-(5 / 2 : ℝ))^2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hx]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le
      FiveContent.exp_five_halves_upper.le 2).trans (by norm_num)
  norm_num at hc
  nlinarith

theorem initial_release (ω : Ω) :
    (actual L).nativeRelease (1 / 2) ω () false 0 = release late := by
  rw [ObservedContinuation.nativeRelease,
    ((actual L).nativeSchedule (1 / 2) ω () false).initial_release]
  cases late <;> norm_num [actual,PrimitiveGroup.NativeContinuation.Regulator.observed,
    primitive,release]

def winner (z late : Bool) : Fin 5 := if late then fresh z else old z

theorem score_eq (ω : Ω) {t : ℝ} (ht : t ∈ Icc 0 (1 / 2 : ℝ)) (i : Fin 5) :
    (actual L).nativeScore (1 / 2) ω () false t i =
      max (mindActivity ((actual L).path () t.toNNReal ω) i) 0 := by
  unfold ObservedContinuation.nativeScore
  rw [ContinuousMap.coe_IccExtend,Set.IccExtend_of_mem _ _ ht]
  norm_num [actual,PrimitiveGroup.NativeContinuation.Regulator.observed,primitive,
    mind,RationalMind.toInstance,data,FiveContent.data,PhysicalNativeReads.scores,
    physicalReadState,linearRead_apply,RationalMind.readMap,mindActivity,
    physicalRetract,retractPath,processPath]

theorem native_answer {ω : Ω} (h : (comparison L).Certified ω) :
    ((actual L).records (1 / 2) ω () false).val.val 0 =
      ((release late : ℝ),Sum.inl (winner z late)) := by
  have ht : (release late : ℝ) ∈ Icc 0 (1 / 2 : ℝ) := by
    cases late <;> norm_num [release]
  have hx (i : Fin 5) :
      |mindActivity ((actual L).path () (release late) ω) i-
        (comparison L).reference i (release late)| ≤ 11 / 1000 := by
    simpa only [complete,PreparedNative.complete,Real.toNNReal_coe] using
      (h.activity (release late) ht i).trans (error_le L ht i)
  have hg : 0 ≤ (actual L).nativeGuard (1 / 2) ω () false
      (release late) (winner z late) := by
    unfold ObservedContinuation.nativeGuard
    rw [ContinuousMap.coe_IccExtend,Set.IccExtend_of_mem _ _ ht]
    cases late <;> cases z <;>
      simp [actual,PrimitiveGroup.NativeContinuation.Regulator.observed,primitive,
        mind,RationalMind.toInstance,data,FiveContent.data,PhysicalNativeReads.guards,
        physicalReadState,linearRead_apply,RationalMind.readMap,winner,old,fresh,
        mindActivity,physicalRetract,retractPath,processPath]
  have hd (j : Fin 5) (hj : 0 ≤ (actual L).nativeGuard (1 / 2) ω () false (release late) j)
      (hne : j ≠ winner z late) :
      (actual L).nativeScore (1 / 2) ω () false (release late) j <
        (actual L).nativeScore (1 / 2) ω () false (release late) (winner z late) := by
    have hj01 : j = 0 ∨ j = 1 := by
      by_contra hn
      have hgneg : (actual L).nativeGuard (1 / 2) ω () false (release late) j = -1 := by
        unfold ObservedContinuation.nativeGuard
        rw [ContinuousMap.coe_IccExtend,Set.IccExtend_of_mem _ _ ht]
        simp [actual,PrimitiveGroup.NativeContinuation.Regulator.observed,primitive,
          mind,RationalMind.toInstance,data,PhysicalNativeReads.guards,hn]
      exact (by linarith : False)
    have hjother : j = if late then old z else fresh z := by
      cases late <;> cases z <;> simp_all [winner,old,fresh]
    rw [score_eq L ω ht,score_eq L ω ht,Real.toNNReal_coe]
    have hn (i : Fin 5) : 0 ≤ mindActivity ((actual L).path () (release late) ω) i :=
      by
        have hb := h.box (release late) (by
          cases late <;> norm_num [release]
          exact_mod_cast (show (1 : ℝ) / 100 ≤ 1 / 2 by norm_num))
        exact (hb.1 i).1
    rw [max_eq_left (hn j),max_eq_left (hn (winner z late))]
    subst j
    cases late
    · have h0 := (abs_le.mp (hx (old z))).1
      have h1 := (abs_le.mp (hx (fresh z))).2
      have hm := early_margin L
      norm_num [release] at h0 h1
      norm_num [winner,release]
      linarith only [h0,h1,hm]
    · have h0 := (abs_le.mp (hx (fresh z))).1
      have h1 := (abs_le.mp (hx (old z))).2
      have hm := late_margin L
      norm_num [release] at h0 h1
      norm_num [winner,release]
      linarith only [h0,h1,hm]
  have he : ((actual L).nativeSearch (1 / 2) ω () false 0).event =
      some ((release late : ℝ),winner z late) := by
    rw [← initial_release L ω]
    apply (native_release_iff _ (by rw [initial_release L ω]; exact ht.2) (winner z late)).mpr
    refine ⟨?_,?_,?_⟩
    · rw [initial_release L ω]; exact hg
    · intro j hj
      rw [initial_release L ω] at hj ⊢
      by_cases heq : j = winner z late
      · rw [heq]
      · exact (hd j hj heq).le
    · intro j hj hs
      rw [initial_release L ω] at hj hs
      by_cases heq : j = winner z late
      · rw [heq]
      · exact False.elim ((ne_of_lt (hd j hj heq)) hs)
  rw [(actual L).native_record_slot,he]

end
end MindFormal.A617Judgment.Elapsed
