import MindFormal.Tools.GaussianStationarity
import MindFormal.Tools.MarketResponseCalculus.Noise

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

abbrev normalCDF := MarketResponseCalculus.standardCDF

theorem normalCDF_strictMono : StrictMono normalCDF := by
  intro x y hxy
  have hn : gaussianReal 0 1 (Ioc x y) ≠ 0 := by
    intro hz
    have h := gaussianReal_absolutelyContinuous' 0 (by norm_num : (1:ℝ≥0)≠0) hz
    rw [Real.volume_Ioc] at h
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)).ne' h
  have h := (cdf (gaussianReal 0 1)).measure_Ioc x y
  rw [measure_cdf] at h
  exact sub_pos.mp (ENNReal.ofReal_pos.mp (h ▸ pos_iff_ne_zero.mpr hn))

theorem gaussian_positive_chance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal m v) μ)
    (hv : v≠0) : μ.real {ω | 0 < X ω}=normalCDF (m/Real.sqrt v) := by
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  have hsq : NNReal.mk (Real.sqrt v^2) (sq_nonneg _)=v := by
    apply NNReal.eq
    exact Real.sq_sqrt v.coe_nonneg
  have hY := gaussianReal_div_const (gaussianReal_const_sub hX m) (Real.sqrt v)
  simp only [sub_self,zero_div,hsq,div_self hv] at hY
  have he : {ω | 0 < X ω}={ω | (m-X ω)/Real.sqrt v < m/Real.sqrt v} := by
    ext ω
    rw [mem_ofPred_eq,mem_ofPred_eq,div_lt_div_iff_of_pos_right hs]
    constructor <;> intro h <;> linarith
  rw [he,hY.measureReal_eq measurableSet_Iio]
  change (gaussianReal 0 1).real (Iio (m/Real.sqrt v))=_
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  rw [measureReal_def,measure_congr Iio_ae_eq_Iic,← measureReal_def]
  exact (cdf_eq_real (gaussianReal 0 1) _).symm

theorem normalCDF_zero : normalCDF 0=1/2 := by
  have hp := gaussian_positive_chance (HasLaw.id (μ:=gaussianReal 0 1))
    (by norm_num : (1:ℝ≥0)≠0)
  simp only [zero_div] at hp
  have hsum := measureReal_add_measureReal_compl (μ:=gaussianReal 0 1)
    (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))
  rw [compl_Ioi,show (gaussianReal 0 1).real (Iic 0)=normalCDF 0 from
    (cdf_eq_real (gaussianReal 0 1) 0).symm] at hsum
  change (gaussianReal 0 1).real (Ioi 0)=normalCDF 0 at hp
  rw [hp] at hsum
  norm_num [measureReal_def] at hsum
  linarith

theorem normalCDF_pos (x : ℝ) : 0 < normalCDF x := by
  change 0 < cdf (gaussianReal 0 1) x
  rw [cdf_eq_real]
  apply ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  intro h
  have hz := gaussianReal_absolutelyContinuous' 0 (by norm_num : (1:ℝ≥0)≠0) h
  have hi : volume (Ioc (x-1) x)=0 := measure_mono_null (fun _ ht ↦ ht.2) hz
  norm_num at hi

theorem independent_gaussian_positive {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {mx my : ℝ} {vx vy : ℝ≥0}
    (hX : HasLaw X (gaussianReal mx vx) μ) (hY : HasLaw Y (gaussianReal my vy) μ)
    (hi : IndepFun X Y μ) (hvx : vx≠0) (hvy : vy≠0) :
    μ.real {ω | 0 < X ω ∧ 0 < Y ω}=
      normalCDF (mx/Real.sqrt vx)*normalCDF (my/Real.sqrt vy) := by
  have he := hi.measure_inter_preimage_eq_mul (Ioi 0) (Ioi 0)
    measurableSet_Ioi measurableSet_Ioi
  have hh := congrArg ENNReal.toReal he
  simp only [ENNReal.toReal_mul] at hh
  change μ.real {ω | 0 < X ω ∧ 0 < Y ω}=μ.real {ω | 0 < X ω}*μ.real {ω | 0 < Y ω} at hh
  rw [hh,gaussian_positive_chance hX hvx,gaussian_positive_chance hY hvy]

def contrastVariance (e σ : ℝ) : ℝ := 2*σ^2/(1-e^2)

theorem contrast_variance_positive {e σ : ℝ} (he : 0 < e) (he1 : e < 1)
    (hσ : 0 < σ) : 0 < contrastVariance e σ := by
  unfold contrastVariance
  apply div_pos (by positivity)
  nlinarith

theorem contrast_variance_balance {e σ : ℝ} (he : 0 < e) (he1 : e < 1) :
    e^2*contrastVariance e σ+2*σ^2=contrastVariance e σ := by
  have hd : 1-e^2≠0 := ne_of_gt (by nlinarith : 0 < 1-e^2)
  unfold contrastVariance
  field_simp [hd]
  ring

/-- The actual contrast-mode innovation has variance 2 sigma squared.
This derives its invariant Gaussian rather than assuming acceptance masses. -/
theorem gaussian_contrast_invariant {e σ : ℝ} (he : 0 < e) (he1 : e < 1)
    (hσ : 0 < σ) (m : ℝ) :
    (gaussianAffineKernel e m ⟨2*σ^2,by positivity⟩).Invariant
      (gaussianReal m ⟨contrastVariance e σ,(contrast_variance_positive he he1 hσ).le⟩) := by
  apply gaussianAffineKernel_invariant
  apply NNReal.eq
  exact contrast_variance_balance he he1

def moneyScale (e σ c money : ℝ) : ℝ :=
  Real.sqrt 2*σ/(c*money*Real.sqrt (1-e^2))

theorem money_scale_identity {e σ c money : ℝ} (he : 0 < e) (he1 : e < 1)
    (hσ : 0 < σ) (hc : 0 < c) (hm : 0 < money) :
    0 < moneyScale e σ c money ∧
    Real.sqrt (contrastVariance e σ)=c*money*moneyScale e σ c money := by
  have hd : 0 < 1-e^2 := by nlinarith
  have hs : 0 < Real.sqrt (1-e^2) := Real.sqrt_pos.mpr hd
  have h2 : 0 < Real.sqrt (2:ℝ) := by positivity
  have hscale : 0 < moneyScale e σ c money := by
    dsimp only [moneyScale]
    positivity
  refine ⟨hscale,?_⟩
  have hsquare : (c*money*moneyScale e σ c money)^2=contrastVariance e σ := by
    dsimp only [moneyScale,contrastVariance]
    simp only [mul_pow,div_pow]
    rw [Real.sq_sqrt hd.le,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    field_simp
  have hnonneg : 0 ≤ c*money*moneyScale e σ c money := by positivity
  rw [← hsquare,Real.sqrt_sq hnonneg]

end
end MindFormal.A617Market
