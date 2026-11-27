import MindFormal.Tools.A641Practice.ProductPosterior
import MindFormal.Tools.A641Practice.RecordRisk

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators
variable {Ω ι : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def clippedPosterior (r : {m : MeasurableSpace Ω // m ≤ m₀}) (X : Ω → ℝ) (ω : Ω) : ℝ :=
  max (-1) (min 1 (μ[X|r.val] ω))

omit [IsProbabilityMeasure μ] in
theorem clippedPosterior_measurable (r : {m : MeasurableSpace Ω // m ≤ m₀}) (X : Ω → ℝ) :
    StronglyMeasurable[r.val] (clippedPosterior (μ:=μ) r X) :=
  (measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)).stronglyMeasurable

omit [IsProbabilityMeasure μ] in
theorem clippedPosterior_bound (r : {m : MeasurableSpace Ω // m ≤ m₀}) (X : Ω → ℝ) (ω : Ω) :
    |clippedPosterior (μ:=μ) r X ω|≤1 := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clippedPosterior_calibrated (r : {m : MeasurableSpace Ω // m ≤ m₀})
    {X : Ω → ℝ} (hX : StronglyMeasurable X) (hb : ∀ ω,|X ω|≤1) :
    clippedPosterior (μ:=μ) r X=ᵐ[μ] μ[X|r.val] := by
  have hi := integrable_bounded_one hX hb (μ:=μ)
  have hlo := condExp_mono (m:=r.val) (integrable_const (-1:ℝ)) hi
    (Filter.Eventually.of_forall (fun ω ↦ (abs_le.mp (hb ω)).1))
  have hhi := condExp_mono (m:=r.val) hi (integrable_const (1:ℝ))
    (Filter.Eventually.of_forall (fun ω ↦ (abs_le.mp (hb ω)).2))
  rw [condExp_const r.property] at hlo hhi
  filter_upwards [hlo,hhi] with ω hω hω'
  dsimp only [clippedPosterior]
  rw [min_eq_right hω',max_eq_right hω]

omit [IsProbabilityMeasure μ] in
theorem lp_norm_square (Y : Ω →₂[μ] ℝ) : ‖Y‖^2=∫ ω,(Y ω)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun _ ↦ by simp [sq])

/-- The local channel variance is the actual mean squared posterior error. -/
def channelVariance (r : {m : MeasurableSpace Ω // m ≤ m₀}) (X : Ω → ℝ) : ℝ :=
  ∫ ω,(X ω-clippedPosterior (μ:=μ) r X ω)^2 ∂μ

theorem calibrated_variance (r : {m : MeasurableSpace Ω // m ≤ m₀})
    (X P : Ω → ℝ) (hX : StronglyMeasurable X) (hXb : ∀ ω,|X ω|≤1)
    (hP : P=ᵐ[μ] μ[X|r.val]) :
    (∫ ω,(X ω-P ω)^2 ∂μ)=(∫ ω,(X ω)^2 ∂μ)-(∫ ω,(P ω)^2 ∂μ) := by
  have hmem : MemLp X 2 μ := MemLp.of_bound hX.aestronglyMeasurable 1
    (Filter.Eventually.of_forall hXb)
  let Y := hmem.toLp X
  have he : recordPosterior r.property Y=ᵐ[μ] P :=
    hmem.condExpL2_ae_eq_condExp r.property |>.trans hP.symm
  have hn := information_risk_identity r.property Y
  dsimp only [informationRisk,recordRisk] at hn
  rw [lp_norm_square,lp_norm_square,lp_norm_square] at hn
  have hleft : (∫ ω,((Y-recordPosterior r.property Y) ω)^2 ∂μ)=∫ ω,(X ω-P ω)^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub Y (recordPosterior r.property Y),hmem.coeFn_toLp,he]
      with ω hsub hx hp
    rw [hsub]
    change ((Y ω)-(recordPosterior r.property Y ω))^2=(X ω-P ω)^2
    change (Y ω)=X ω at hx
    rw [hx,hp]
  have hright : (∫ ω,(Y ω)^2 ∂μ)-(∫ ω,(recordPosterior r.property Y ω)^2 ∂μ)=
      (∫ ω,(X ω)^2 ∂μ)-(∫ ω,(P ω)^2 ∂μ) := by
    congr 1
    · exact integral_congr_ae (hmem.coeFn_toLp.mono (fun _ h ↦ congrArg (fun x : ℝ ↦ x^2) h))
    · exact integral_congr_ae (he.mono (fun _ h ↦ congrArg (fun x : ℝ ↦ x^2) h))
  rwa [hleft,hright] at hn

theorem channel_second_moment (r : {m : MeasurableSpace Ω // m ≤ m₀})
    (X : Ω → ℝ) (hX : StronglyMeasurable X) (hb : ∀ ω,|X ω|≤1) :
    (∫ ω,(clippedPosterior (μ:=μ) r X ω)^2 ∂μ)=
      (∫ ω,(X ω)^2 ∂μ)-channelVariance (μ:=μ) r X := by
  have he := calibrated_variance r X (clippedPosterior (μ:=μ) r X) hX hb
    (clippedPosterior_calibrated r hX hb)
  dsimp only [channelVariance]
  linarith

omit [IsProbabilityMeasure μ] in
theorem independent_second_moment [Fintype ι] {s : ι → MeasurableSpace Ω}
    (hs : ∀ i,s i≤m₀) (hind : iIndep s μ)
    (F : ι → Ω → ℝ) (hF : ∀ i,StronglyMeasurable[s i] (F i))
    (Z : Ω →₂[μ] ℝ) (hZ : Z=ᵐ[μ] fun ω ↦ ∏ i,F i ω) :
    ‖Z‖^2=∏ i,∫ ω,(F i ω)^2 ∂μ := by
  rw [lp_norm_square]
  have he : (fun ω ↦ (Z ω)^2)=ᵐ[μ] fun ω ↦ ∏ i,(F i ω)^2 := by
    filter_upwards [hZ] with ω hω
    rw [hω,Finset.prod_pow]
  rw [integral_congr_ae he]
  have hFI : iIndepFun (fun i ω ↦ (F i ω)^2) μ :=
    (iIndepFun_iff_iIndep _ _ _).mpr
      (iIndep_of_iIndep_of_le hind (fun i ↦ ((hF i).pow 2).measurable.comap_le))
  exact hFI.integral_fun_prod_eq_prod_integral
    (fun i ↦ (((hF i).pow 2).mono (hs i)).aestronglyMeasurable)

/-- Independent per-factor channels, with every repeated observation kept
inside its own factor's record. The full posterior and its exact squared
information risk are derived; no product posterior is assumed. -/
theorem independent_channel_risk [Fintype ι] {s r : ι → MeasurableSpace Ω}
    (hs : ∀ i,s i≤m₀) (hr : ∀ i,r i≤s i) (hind : iIndep s μ)
    (X : ι → Ω → ℝ) (hX : ∀ i,StronglyMeasurable[s i] (X i))
    (hXb : ∀ i ω,|X i ω|≤1) (Y : Ω →₂[μ] ℝ)
    (hY : Y=ᵐ[μ] fun ω ↦ ∏ i,X i ω) :
    informationRisk (m:=⨆ i,r i) (iSup_le (fun i ↦ (hr i).trans (hs i))) Y=
      (∏ i,∫ ω,(X i ω)^2 ∂μ)-
        ∏ i,((∫ ω,(X i ω)^2 ∂μ)-channelVariance (μ:=μ) ⟨r i,(hr i).trans (hs i)⟩ (X i)) := by
  let hm : (⨆ i,r i)≤m₀ := iSup_le (fun i ↦ (hr i).trans (hs i))
  let rr : ι → {m : MeasurableSpace Ω // m≤m₀} := fun i ↦ ⟨r i,(hr i).trans (hs i)⟩
  let P : ι → Ω → ℝ := fun i ↦ clippedPosterior (μ:=μ) (rr i) (X i)
  have hXm (i : ι) : StronglyMeasurable (X i) := (hX i).mono (hs i)
  have hPm (i : ι) : StronglyMeasurable[r i] (P i) :=
    clippedPosterior_measurable (μ:=μ) (rr i) (X i)
  have hPb (i : ι) (ω : Ω) : |P i ω|≤1 :=
    clippedPosterior_bound (μ:=μ) (rr i) (X i) ω
  have hPc (i : ι) : P i=ᵐ[μ] μ[X i|r i] :=
    clippedPosterior_calibrated (rr i) (hXm i) (hXb i)
  have hP : (fun ω ↦ ∏ i,P i ω)=ᵐ[μ] μ[fun ω ↦ ∏ i,X i ω|⨆ i,r i] :=
    product_posterior hs hr hind X P hX hPm hXb hPb hPc
  have hc := (Lp.memLp Y).condExpL2_ae_eq_condExp (𝕜:=ℝ) hm
  rw [Lp.toLp_coeFn] at hc
  have hpost : recordPosterior hm Y=ᵐ[μ] fun ω ↦ ∏ i,P i ω :=
    hc.trans ((condExp_congr_ae hY).trans hP.symm)
  have hx := independent_second_moment hs hind X hX Y hY
  have hp := independent_second_moment hs hind P
    (fun i ↦ (hPm i).mono (hr i)) (recordPosterior hm Y) hpost
  rw [information_risk_identity hm Y,hx,hp]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact channel_second_moment (rr i) (X i) (hXm i) (hXb i)

end
end MindFormal.A641Practice
