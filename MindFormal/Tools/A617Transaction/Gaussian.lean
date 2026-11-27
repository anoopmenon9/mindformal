import MindFormal.Tools.A617Market.Gaussian

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A617Transaction
noncomputable section
open MeasureTheory ProbabilityTheory Set A617Market
open scoped NNReal symmDiff

theorem normalCDF_neg (x : ℝ) : normalCDF (-x)=1-normalCDF x := by
  have hp := gaussian_positive_chance
    (gaussianReal_add_const (HasLaw.id (μ := gaussianReal 0 1)) x)
    (by norm_num : (1 : ℝ≥0)≠0)
  simp only [id_eq] at hp
  have he : {y : ℝ | 0 < y+x}=Ioi (-x) := by
    ext y
    simp only [mem_ofPred_eq,mem_Ioi]
    constructor <;> intro h <;> linarith
  rw [he] at hp
  simp only [zero_add,NNReal.coe_one,Real.sqrt_one,div_one] at hp
  have hs := measureReal_add_measureReal_compl (μ := gaussianReal 0 1)
    (measurableSet_Ioi : MeasurableSet (Ioi (-x)))
  rw [compl_Ioi,show (gaussianReal 0 1).real (Iic (-x))=normalCDF (-x) from
    (cdf_eq_real (gaussianReal 0 1) (-x)).symm] at hs
  rw [hp] at hs
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one] at hs
  linarith

theorem gaussian_above {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal m v) μ)
    (hv : v≠0) (a : ℝ) :
    μ.real {ω | a < X ω}=normalCDF ((m-a)/Real.sqrt v) := by
  have hp := gaussian_positive_chance (gaussianReal_sub_const hX a) hv
  convert hp using 1
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  constructor <;> intro h <;> linarith

theorem gaussian_below {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal m v) μ)
    (hv : v≠0) (a : ℝ) :
    μ.real {ω | X ω < a}=normalCDF ((a-m)/Real.sqrt v) := by
  have hp := gaussian_positive_chance (gaussianReal_const_sub hX a) hv
  convert hp using 1
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  constructor <;> intro h <;> linarith

theorem gaussian_atMost {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal m v) μ) (hXm : Measurable X)
    (hv : v≠0) (a : ℝ) :
    μ.real {ω | X ω ≤ a}=normalCDF ((a-m)/Real.sqrt v) := by
  have hs := measureReal_add_measureReal_compl (μ := μ)
    (measurableSet_lt measurable_const hXm : MeasurableSet {ω | a < X ω})
  rw [gaussian_above hX hv a] at hs
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one] at hs
  have he : {ω | a < X ω}ᶜ={ω | X ω ≤ a} := by ext ω; simp
  rw [he] at hs
  change normalCDF ((m-a)/Real.sqrt v)+μ.real {ω | X ω ≤ a}=1 at hs
  rw [show (a-m)/Real.sqrt v = -((m-a)/Real.sqrt v) by ring,normalCDF_neg]
  linarith

theorem gaussian_atLeast {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal m v) μ) (hXm : Measurable X)
    (hv : v≠0) (a : ℝ) :
    μ.real {ω | a ≤ X ω}=normalCDF ((m-a)/Real.sqrt v) := by
  have hs := measureReal_add_measureReal_compl (μ := μ)
    (measurableSet_lt hXm measurable_const : MeasurableSet {ω | X ω < a})
  rw [gaussian_below hX hv a] at hs
  have he : {ω | X ω < a}ᶜ={ω | a ≤ X ω} := by ext ω; simp
  rw [he] at hs
  change normalCDF ((a-m)/Real.sqrt v)+μ.real {ω | a ≤ X ω}=μ.real univ at hs
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one] at hs
  change normalCDF ((a-m)/Real.sqrt v)+μ.real {ω | a ≤ X ω}=1 at hs
  rw [show (m-a)/Real.sqrt v = -((a-m)/Real.sqrt v) by ring,normalCDF_neg]
  linarith

theorem gaussian_strip {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal m v) μ) (hXm : Measurable X)
    (hv : v≠0) {e : ℝ} (he : 0 ≤ e) :
    μ.real {ω | |X ω| ≤ e}=
      normalCDF ((e-m)/Real.sqrt v)-normalCDF ((-e-m)/Real.sqrt v) := by
  have hsub : {ω | X ω < -e} ⊆ {ω | X ω ≤ e} := by
    intro ω hω
    simp only [mem_ofPred_eq] at *
    linarith
  have hset : {ω | |X ω| ≤ e}={ω | X ω ≤ e} \ {ω | X ω < -e} := by
    ext ω
    simp only [mem_ofPred_eq,abs_le,mem_sdiff,not_lt]
    tauto
  rw [hset,measureReal_sdiff hsub (measurableSet_lt hXm measurable_const),
    gaussian_atMost hX hXm hv e,gaussian_below hX hv (-e)]

def gaussianAcceptance (m s : ℝ) : ℝ := normalCDF (m/s)

theorem gaussian_derivative {m s : ℝ → ℝ} {dm ds x : ℝ}
    (hm : HasDerivAt m dm x) (hs : HasDerivAt s ds x) (hp : 0 < s x) :
    HasDerivAt (fun y ↦ gaussianAcceptance (m y) (s y))
      (gaussianPDFReal 0 1 (m x/s x)*(s x*dm-m x*ds)/(s x)^2) x := by
  unfold gaussianAcceptance
  have hd : HasDerivAt (fun y ↦ normalCDF (m y/s y))
      (gaussianPDFReal 0 1 (m x/s x)*((dm*s x-m x*ds)/(s x)^2)) x := by
    simpa only [Function.comp_def,Pi.div_apply] using
      (MarketResponseCalculus.standardCDF_derivative (m x/s x)).comp x
        (hm.div hs hp.ne')
  convert hd using 1
  ring

theorem gaussian_mean_partial (m : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun y ↦ gaussianAcceptance y s)
      (gaussianPDFReal 0 1 (m/s)/s) m ∧
      0 < gaussianPDFReal 0 1 (m/s)/s := by
  refine ⟨?_,div_pos (gaussianPDFReal_pos 0 1 (m/s) (by norm_num)) hs⟩
  have hd := gaussian_derivative (hasDerivAt_id m) (hasDerivAt_const m s) hs
  simp only [id_eq,mul_one,mul_zero,sub_zero] at hd
  convert hd using 1
  field_simp

theorem gaussian_spread_partial (m : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun y ↦ gaussianAcceptance m y)
      (-m*gaussianPDFReal 0 1 (m/s)/s^2) s ∧
      ((-m*gaussianPDFReal 0 1 (m/s)/s^2 < 0 ↔ 0 < m) ∧
       (-m*gaussianPDFReal 0 1 (m/s)/s^2 = 0 ↔ m=0) ∧
       (0 < -m*gaussianPDFReal 0 1 (m/s)/s^2 ↔ m < 0)) := by
  constructor
  · have hd := gaussian_derivative (hasDerivAt_const s m) (hasDerivAt_id s) hs
    simp only [id_eq,mul_one,mul_zero,zero_sub] at hd
    convert hd using 1
    ring
  · simpa only [sub_zero,eq_comm] using
      MarketResponseCalculus.cutoff_signs m 0 s hs

theorem gaussian_curve_iff {P : Type*} (m s m' s' : P → ℝ) :
    (∀ p, gaussianAcceptance (m p) (s p)=gaussianAcceptance (m' p) (s' p)) ↔
      ∀ p, m p/s p=m' p/s' p := by
  simp only [gaussianAcceptance,normalCDF_strictMono.injective.eq_iff]

theorem normalCDF_quantile_exists {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∃ q, normalCDF q=u := by
  have hlo : ∃ a, normalCDF a < u :=
    ((tendsto_cdf_atBot (gaussianReal 0 1)).eventually (gt_mem_nhds hu.1)).exists
  have hhi : ∃ b, u < normalCDF b :=
    ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually (lt_mem_nhds hu.2)).exists
  obtain ⟨a,ha⟩ := hlo
  obtain ⟨b,hb⟩ := hhi
  have hab : a ≤ b := (normalCDF_strictMono.lt_iff_lt.mp (ha.trans hb)).le
  have hc : Continuous normalCDF :=
    (show Differentiable ℝ normalCDF from
      fun x ↦ (MarketResponseCalculus.standardCDF_derivative x).differentiableAt).continuous
  obtain ⟨q,_,hq⟩ := intermediate_value_Icc hab hc.continuousOn ⟨ha.le,hb.le⟩
  exact ⟨q,hq⟩

def normalQuantile (u : ℝ) : ℝ :=
  if h : u ∈ Ioo (0 : ℝ) 1 then Classical.choose (normalCDF_quantile_exists h) else 0

theorem normalCDF_quantile {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    normalCDF (normalQuantile u)=u := by
  rw [normalQuantile,dite_eq_left hu]
  exact Classical.choose_spec (normalCDF_quantile_exists hu)

theorem quantile_half : normalQuantile (1/2)=0 :=
  normalCDF_strictMono.injective ((normalCDF_quantile (by norm_num)).trans normalCDF_zero.symm)

/-- Only the calibrated comparison is affine. An actual crossing is not
assumed unique or monotone. Each crossing is bounded by the two finite
Gaussian probability bounds and the positive acquired money slope. -/
theorem median_enclosure {cutoff price χ s e ε A : ℝ}
    (hχ : 0 < χ) (hs : 0 < s) (hε : 0 ≤ ε) (hεh : ε < 1/2)
    (hlo : normalCDF ((χ*(cutoff-price)-e)/s)-ε ≤ A)
    (hhi : A ≤ normalCDF ((χ*(cutoff-price)+e)/s)+ε) (hmedian : A=1/2) :
    |price-cutoff| ≤ (e+s*normalQuantile (1/2+ε))/χ := by
  have hu : (1/2+ε) ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith
  have hq := normalCDF_quantile hu
  have hqn : normalCDF (-normalQuantile (1/2+ε))=1/2-ε := by
    rw [normalCDF_neg,hq]
    ring
  have hl : (χ*(cutoff-price)-e)/s ≤ normalQuantile (1/2+ε) :=
    normalCDF_strictMono.le_iff_le.mp (by rw [hq]; linarith)
  have hh : -normalQuantile (1/2+ε) ≤ (χ*(cutoff-price)+e)/s :=
    normalCDF_strictMono.le_iff_le.mp (by rw [hqn]; linarith)
  have hl' := (div_le_iff₀ hs).mp hl
  have hh' := (le_div_iff₀ hs).mp hh
  apply (le_div_iff₀ hχ).mpr
  rw [←abs_of_pos hχ,←abs_mul]
  apply (abs_le.mpr ?_)
  constructor <;> nlinarith

section ProbabilityBounds
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem gaussian_event_bounds {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal m v) μ) (hXm : Measurable X) (hv : v≠0)
    {A bad : Set Ω} {e ε : ℝ} (hbad : μ.real bad ≤ ε)
    (hl : {ω | e < X ω} ⊆ A ∪ bad)
    (hu : A ⊆ {ω | -e ≤ X ω} ∪ bad) :
    normalCDF ((m-e)/Real.sqrt v)-ε ≤ μ.real A ∧
      μ.real A ≤ normalCDF ((m+e)/Real.sqrt v)+ε := by
  have hb := (measureReal_mono (μ := μ) hl).trans (measureReal_union_le A bad)
  have ht := (measureReal_mono (μ := μ) hu).trans
    (measureReal_union_le {ω | -e ≤ X ω} bad)
  rw [gaussian_above hX hv e] at hb
  rw [gaussian_atLeast hX hXm hv (-e)] at ht
  simp only [sub_neg_eq_add] at ht
  constructor <;> linarith

theorem gaussian_event_error {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal m v) μ) (hXm : Measurable X) (hv : v≠0)
    {A bad : Set Ω} {e ε : ℝ} (he : 0 ≤ e) (hbad : μ.real bad ≤ ε)
    (hdisagree : (A ∆ {ω | 0 < X ω}) ⊆ bad ∪ {ω | |X ω| ≤ e}) :
    |μ.real A-normalCDF (m/Real.sqrt v)| ≤
      min 1 (ε+normalCDF ((e-m)/Real.sqrt v)-normalCDF ((-e-m)/Real.sqrt v)) := by
  rw [←gaussian_positive_chance hX hv]
  apply le_min
  · have ha := measureReal_le_one (μ := μ) (s := A)
    have hb := measureReal_le_one (μ := μ) (s := {ω | 0 < X ω})
    exact abs_le.mpr ⟨by linarith [measureReal_nonneg (μ := μ) (s := A)],
      by linarith [measureReal_nonneg (μ := μ) (s := {ω | 0 < X ω})]⟩
  · have hl : A ⊆ {ω | 0 < X ω} ∪ (A ∆ {ω | 0 < X ω}) := by
      intro ω hω
      simp only [mem_union,mem_symmDiff,mem_ofPred] at *
      tauto
    have hu : {ω | 0 < X ω} ⊆ A ∪ (A ∆ {ω | 0 < X ω}) := by
      intro ω hω
      simp only [mem_union,mem_symmDiff,mem_ofPred] at *
      tauto
    have hl' := (measureReal_mono (μ := μ) hl).trans (measureReal_union_le _ _)
    have hu' := (measureReal_mono (μ := μ) hu).trans (measureReal_union_le _ _)
    have hd : |μ.real A-μ.real {ω | 0 < X ω}| ≤ μ.real (A ∆ {ω | 0 < X ω}) :=
      abs_le.mpr ⟨by linarith,by linarith⟩
    have hm := (measureReal_mono (μ := μ) hdisagree).trans
      (measureReal_union_le bad {ω | |X ω| ≤ e})
    rw [gaussian_strip hX hXm hv he] at hm
    linarith
end ProbabilityBounds

theorem stochastic_reservation_iff {H P : Type*} [Preorder P] [Nonempty H]
    (A : H → P → ℝ) :
    (∃ f : P → ℝ, Antitone f ∧ ∀ h, A h=f) ↔
      (∀ h h', A h=A h') ∧ ∀ h, Antitone (A h) := by
  constructor
  · rintro ⟨f,hf,he⟩
    exact ⟨fun h h' ↦ (he h).trans (he h').symm,fun h ↦ he h ▸ hf⟩
  · rintro ⟨he,ha⟩
    let h := Classical.choice (inferInstance : Nonempty H)
    exact ⟨A h,ha h,fun h' ↦ he h' h⟩

end
end MindFormal.A617Transaction
