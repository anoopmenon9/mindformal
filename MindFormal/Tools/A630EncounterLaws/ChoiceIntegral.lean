import MindFormal.Tools.A630EncounterLaws.BinaryGaussian
import MindFormal.Tools.A617Transaction.Gaussian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set MeasureTheory ProbabilityTheory A617Market
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {C : Type*} [Fintype C]

theorem split_coordinate_law (μ : C → Measure ℝ) [∀ c, IsProbabilityMeasure (μ c)] (a : C) :
    HasLaw (fun e : C → ℝ ↦ (e a,fun b : {b : C // b ≠ a} ↦ e b))
      ((μ a).prod (Measure.pi (fun b : {b : C // b ≠ a} ↦ μ b))) (Measure.pi μ) := by
  let : Unique {b : C // b=a} := ⟨⟨a,rfl⟩,fun b ↦ Subtype.ext b.2⟩
  have hs := measurePreserving_piEquivPiSubtypeProd μ (fun b ↦ b=a)
  have hu := @measurePreserving_piUnique {b : C // b=a} (Subtype.fintype _)
    (fun _ ↦ ℝ) inferInstance (fun _ ↦ inferInstance) (fun b ↦ μ b)
  have hp := (hu.prod (MeasurePreserving.id (Measure.pi
    (fun b : {b : C // b ≠ a} ↦ μ b)))).comp hs
  exact hp.hasLaw

theorem product_sections {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure Y) (ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : Set (Y × Z)) (hs : MeasurableSet S) :
    (μ.prod ν).real S=∫ y, ν.real {z | (y,z) ∈ S} ∂μ := by
  rw [← integral_indicator_one hs]
  change (∫ x, S.indicator (fun _ ↦ (1:ℝ)) x ∂μ.prod ν)=_
  rw [integral_prod _ ((integrable_const (1:ℝ)).indicator hs)]
  apply integral_congr_ae
  filter_upwards [] with y
  have hm : MeasurableSet {z | (y,z) ∈ S} := hs.preimage (measurable_const.prodMk measurable_id)
  rw [← integral_indicator_one hm]
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [indicator_apply,Pi.one_apply]
  rfl

/-- Conditioning on one private error leaves independent rival errors.
This is a computed integral over the original finite product measure. -/
theorem star_probability (μ : C → Measure ℝ) [∀ c, IsProbabilityMeasure (μ c)]
    (a : C) (f : {b : C // b ≠ a} → ℝ → ℝ) (hf : ∀ b, Measurable (f b)) :
    (Measure.pi μ).real {e : C → ℝ | ∀ b : {b : C // b ≠ a}, e b ≤ f b (e a)}=
      ∫ x, ∏ b : {b : C // b ≠ a}, (μ b).real (Iic (f b x)) ∂μ a := by
  let S : Set (ℝ × ({b : C // b ≠ a} → ℝ)) :=
    {p | ∀ b, p.2 b ≤ f b p.1}
  have hs : MeasurableSet S := by
    have he : S=⋂ b, {p : ℝ × ({b : C // b ≠ a} → ℝ) | p.2 b ≤ f b p.1} := by
      ext p
      simp [S]
    rw [he]
    exact MeasurableSet.iInter fun b ↦ measurableSet_le
      ((measurable_pi_apply b).comp measurable_snd) ((hf b).comp measurable_fst)
  rw [(split_coordinate_law μ a).measureReal_eq hs,product_sections _ _ S hs]
  apply integral_congr_ae
  filter_upwards [] with x
  have he : {z : {b : C // b ≠ a} → ℝ | (x,z) ∈ S}=
      Set.pi univ (fun b ↦ Iic (f b x)) := by
    ext z
    simp [S,Pi.le_def]
  rw [he,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  rfl

variable [Nonempty C] [LinearOrder C]

omit [Nonempty C] in
theorem gaussian_no_ties (u : C → ℝ) {σ : ℝ≥0} (hs : 0 < σ) :
    ∀ᵐ e ∂gaussianErrors σ, ∀ a b, a ≠ b → u a+e a ≠ u b+e b := by
  apply ae_all_iff.mpr
  intro a
  apply ae_all_iff.mpr
  intro b
  by_cases hab : a=b
  · exact .of_forall fun _ h ↦ (h hab).elim
  have h := gaussian_difference (σ:=σ) u a b hab
  have hv : (σ^2+σ^2) ≠ 0 := by positivity
  let : NullSingletonClass (gaussianReal (u a-u b) (σ^2+σ^2)) :=
    nullSingletonClass_gaussianReal hv
  have hn : (gaussianErrors σ) {e : C → ℝ | (u a+e a)-(u b+e b)=0}=0 := by
    calc
      _ = (gaussianReal (u a-u b) (σ^2+σ^2)) {x | x=0} :=
        h.measure_eq (measurableSet_eq_fun measurable_id measurable_const)
      _ = 0 := by simp
  have hae : ∀ᵐ e ∂gaussianErrors σ, (u a+e a)-(u b+e b) ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using hn
  filter_upwards [hae] with e he _
  exact sub_ne_zero.mp he

theorem normalCDF_continuous : Continuous normalCDF :=
  continuous_iff_continuousAt.mpr fun x ↦
    (MarketResponseCalculus.standardCDF_derivative x).continuousAt

/-- The full finite-menu scalar Gaussian choice integral, with every
actual rival retained. The density/CDF expression follows by conditioning
on the candidate's standard-normal innovation. -/
theorem gaussian_choice_integral (u : C → ℝ) {σ : ℝ≥0} (hs : 0 < σ) (a : C) :
    Quantal.response (gaussianErrors σ) u a=
      ∫ z : ℝ, gaussianPDFReal 0 1 z*
        ∏ b : {b : C // b ≠ a}, normalCDF (z+(u a-u b)/(σ:ℝ)) := by
  have hσ : (0:ℝ) < σ := hs
  have hp : (σ^2) ≠ 0 := by positivity
  have he : {e : C → ℝ | Quantal.winner (fun c ↦ u c+e c)=a} =ᵐ[gaussianErrors σ]
      {e | ∀ b : {b : C // b ≠ a}, e b ≤ e a+(u a-u b)} := by
    filter_upwards [gaussian_no_ties u hs] with e ht
    apply propext
    constructor
    · intro hw b
      have hm := Quantal.winner_max (fun c ↦ u c+e c) b
      rw [hw] at hm
      linarith
    · intro hm
      apply Quantal.winner_of_strict
      intro b hb
      have hle : u b+e b ≤ u a+e a := by linarith [hm ⟨b,hb⟩]
      exact lt_of_le_of_ne hle (ht b a hb)
  unfold Quantal.response
  rw [measureReal_congr he]
  change (Measure.pi (fun _ : C ↦ gaussianReal 0 (σ^2))).real _=_
  rw [star_probability _ a (fun b x ↦ x+(u a-u b)) (fun _ ↦ measurable_id.add_const _)]
  have hc (x : ℝ) (b : {b : C // b ≠ a}) :
      (gaussianReal 0 (σ^2)).real (Iic (x+(u a-u b)))=
        normalCDF ((x+(u a-u b))/(σ:ℝ)) := by
    have h := A617Transaction.gaussian_atMost
      (HasLaw.id (μ:=gaussianReal 0 (σ^2))) measurable_id hp (x+(u a-u b))
    change (gaussianReal 0 (σ^2)).real {x' : ℝ | x' ≤ x+(u a-u b)}=_
    simpa only [id_eq,sub_zero,NNReal.coe_pow,Real.sqrt_sq σ.coe_nonneg] using h
  simp_rw [hc]
  have hscale := gaussianReal_mul_const (HasLaw.id (μ:=gaussianReal 0 1)) (σ:ℝ)
  have hl : HasLaw (fun z : ℝ ↦ (σ:ℝ)*z) (gaussianReal 0 (σ^2)) (gaussianReal 0 1) := by
    have hv : NNReal.mk ((σ:ℝ)^2) (sq_nonneg _)*(1:ℝ≥0)=σ^2 := by
      apply NNReal.eq
      simp
    rw [hv,mul_zero] at hscale
    simpa only [id_eq,mul_comm] using hscale
  have hm : Measurable (fun x : ℝ ↦
      ∏ b : {b : C // b ≠ a}, normalCDF ((x+(u a-u b))/(σ:ℝ))) := by
    apply Finset.measurable_prod
    intro b _
    exact normalCDF_continuous.measurable.comp
      ((measurable_id.add_const _).div_const _)
  rw [← hl.integral_comp hm.aestronglyMeasurable,integral_gaussianReal_eq_integral_smul
    (by norm_num : (1:ℝ≥0) ≠ 0)]
  apply integral_congr_ae
  filter_upwards [] with z
  congr 1
  apply Finset.prod_congr rfl
  intro b _
  congr 1
  dsimp only [Function.comp_apply]
  field_simp

end
end MindFormal.A630EncounterLaws
