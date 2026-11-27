import MindFormal.Chapters.Ch07Concepts.FeaturePull
import MindFormal.Run.OwnRun
import MindFormal.Run.ScoreCorridor
import MindFormal.Tools.AwareSets
set_option linter.style.header false
set_option linter.style.whitespace false

/-! The held feature read and the complete-target reflected continuation. -/
namespace MindFormal.Concepts
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- BF1.4, including arbitrary entering activity. Only this comparison holds
its target, return pattern and feedback fraction; no actual target is held. -/
theorem held_feature_read {ν t : ℝ} (hν : 0<ν) (b p v x0 : ℝ) :
    expConv ν x0 (fun _ ↦ (1-v)*b+v*p) t =
      (1-v*(1-Real.exp (-ν*t)))*b+v*(1-Real.exp (-ν*t))*p+
        Real.exp (-ν*t)*(x0-b) := by
  rw [expConv_eq,intervalIntegral.integral_mul_const]
  have h := expKernel_integral hν t
  calc
    _ = Real.exp (-ν*t)*x0+(ν*∫ w in (0:ℝ)..t,Real.exp (-ν*(t-w)))*((1-v)*b+v*p) := by ring
    _ = _ := by rw [h]; ring

/-- The exact exponentially weighted entrance term, retained in BF1.6. -/
theorem target_convolution_error {ν x0 y0 t δ : ℝ} {T U Δ : ℝ → ℝ}
    (hν : 0<ν) (ht : 0 ≤ t)
    (hT : IntervalIntegrable T volume 0 t) (hU : IntervalIntegrable U volume 0 t)
    (hΔ : IntervalIntegrable Δ volume 0 t)
    (hin : |x0-y0| ≤ δ) (hbound : ∀ s ∈ Icc 0 t,|T s-U s| ≤ Δ s) :
    |expConv ν x0 T t-expConv ν y0 U t|  ≤ 
      Real.exp (-ν*t)*δ+ν*∫ s in (0:ℝ)..t,Real.exp (-ν*(t-s))*Δ s := by
  have hK : Continuous (fun s : ℝ ↦ Real.exp (-ν*(t-s))) := by fun_prop
  have hiT := hT.continuousOn_mul hK.continuousOn
  have hiU := hU.continuousOn_mul hK.continuousOn
  have hiΔ := hΔ.continuousOn_mul hK.continuousOn
  have he : expConv ν x0 T t-expConv ν y0 U t=
      Real.exp (-ν*t)*(x0-y0)+ν*∫ s in (0:ℝ)..t,Real.exp (-ν*(t-s))*(T s-U s) := by
    have hd : (∫ s in (0:ℝ)..t,Real.exp (-ν*(t-s))*(T s-U s))=
        (∫ s in (0:ℝ)..t,Real.exp (-ν*(t-s))*T s)-
          ∫ s in (0:ℝ)..t,Real.exp (-ν*(t-s))*U s := by
      rw [← intervalIntegral.integral_sub hiT hiU]
      apply intervalIntegral.integral_congr
      intro s _
      ring
    rw [expConv_eq,expConv_eq,hd]
    ring
  have hmono : (∫ s in (0:ℝ)..t,Real.exp (-ν*(t-s))*|T s-U s|) ≤ 
      ∫ s in (0:ℝ)..t,Real.exp (-ν*(t-s))*Δ s :=
    intervalIntegral.integral_mono_on ht ((hT.sub hU).abs.continuousOn_mul hK.continuousOn)
      hiΔ (fun s hs ↦ mul_le_mul_of_nonneg_left (hbound s hs) (Real.exp_pos _).le)
  have habs : |∫ s in (0:ℝ)..t,Real.exp (-ν*(t-s))*(T s-U s)| ≤ 
      ∫ s in (0:ℝ)..t,Real.exp (-ν*(t-s))*Δ s := by
    refine (intervalIntegral.abs_integral_le_integral_abs ht).trans ?_
    simpa only [abs_mul,abs_of_pos (Real.exp_pos _)] using hmono
  rw [he]
  calc
    _ ≤ |Real.exp (-ν*t)*(x0-y0)|+
        |ν*(∫ s in (0:ℝ)..t,Real.exp (-ν*(t-s))*(T s-U s))| := abs_add_le _ _
    _  ≤  _ := by
      rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos hν]
      exact add_le_add (mul_le_mul_of_nonneg_left hin (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_left habs hν.le)

/-- BF1.6 coordinate form on the full original reflected mind. Its target
uses every writer, drive, trace and actual native mode. The input, focus,
gain and values may move. The enclosure and noise allowance are E. -/
theorem native_feature_error {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (i : Fin N) {H δ χ : ℝ}
    (barT Δ : ℝ → ℝ) (bar0 : ℝ)
    (hT : IntervalIntegrable barT volume 0 H) (hΔ : IntervalIntegrable Δ volume 0 H)
    (hin : |mindActivity (G.state 0) i-bar0| ≤ δ)
    (hbound : ∀ s ∈ Icc 0 H,|G.target i s-barT s| ≤ Δ s)
    (hnoise : ∀ s ∈ Icc 0 H,|G.driver s.toNNReal (.inr (.inl i))| ≤ χ)
    {t : ℝ} (ht : t ∈ Icc 0 H) :
    |mindActivity (G.state t) i-expConv G.data.activity.ν bar0 barT t| ≤ 
      Real.exp (-G.data.activity.ν*t)*δ+
        G.data.activity.ν*(∫ s in (0:ℝ)..t,Real.exp (-G.data.activity.ν*(t-s))*Δ s)+2*χ := by
  have hsub : uIcc 0 t ⊆ uIcc 0 H := by
    rw [uIcc_of_le ht.1,uIcc_of_le (ht.1.trans ht.2)]
    exact Icc_subset_Icc le_rfl ht.2
  have hr := G.activity_near_targetConv i hnoise t ht
  have hc := target_convolution_error G.data.activity.ν_pos ht.1
    (G.target_integrable i ht.1) (hT.mono_set hsub) (hΔ.mono_set hsub) hin
      (fun s hs ↦ hbound s ⟨hs.1,hs.2.trans ht.2⟩)
  have hh := abs_add_le (mindActivity (G.state t) i-G.targetConv i t)
    (G.targetConv i t-expConv G.data.activity.ν bar0 barT t)
  have he : mindActivity (G.state t) i-G.targetConv i t+
      (G.targetConv i t-expConv G.data.activity.ν bar0 barT t)=
      mindActivity (G.state t) i-expConv G.data.activity.ν bar0 barT t := by ring
  rw [he] at hh
  dsimp [PhysicalGlobalData.targetConv] at hr hh
  exact (hh.trans (add_le_add hr hc)).trans_eq (by ring)

/-- The finite Euclidean conversion in BF1.6 keeps its exact square-root
cardinality, including an empty recorded feature set. -/
theorem feature_euclidean_error {C : Type*} [Fintype C]
    (x y : EuclideanSpace ℝ C) {e : ℝ} (he : 0 ≤ e)
    (hxy : ∀ i,|x i-y i| ≤ e) :
    ‖x-y‖ ≤ Real.sqrt (Fintype.card C)*e := by
  have hs : ‖x-y‖^2 ≤ (Fintype.card C:ℝ)*e^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _  ≤  ∑ _ : C,e^2 := Finset.sum_le_sum fun i _ ↦ by
        have := pow_le_pow_left₀ (abs_nonneg (x i-y i)) (hxy i) 2
        simpa only [PiLp.sub_apply,sq_abs] using this
      _ = _ := by simp
  have hh := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card C))
  have hh0 := Real.sqrt_nonneg (Fintype.card C:ℝ)
  apply (sq_le_sq₀ (norm_nonneg (x-y)) (mul_nonneg hh0 he)).mp
  rw [mul_pow,hh]
  exact hs

/-- BF1.7 is the reverse triangle inequality followed by the four-view
margin test, with no independence premise. -/
theorem paired_distance_transfer {C : Type*} [Fintype C]
    (x y : Fin 4 → EuclideanSpace ℝ C) (e : Fin 4 → ℝ)
    (herr : ∀ i,‖x i-y i‖ ≤ e i) :
    (∀ i j,|‖x i-x j‖-‖y i-y j‖| ≤ e i+e j) ∧
    (‖y 0-y 1‖-‖y 2-y 3‖>∑ i,e i → ‖x 2-x 3‖<‖x 0-x 1‖) := by
  have hp i j : |‖x i-x j‖-‖y i-y j‖| ≤ e i+e j := by
    calc
      _  ≤  ‖(x i-x j)-(y i-y j)‖ := abs_norm_sub_norm_le _ _
      _ = ‖(x i-y i)-(x j-y j)‖ := by congr 1; abel
      _  ≤  ‖x i-y i‖+‖x j-y j‖ := norm_sub_le _ _
      _  ≤  _ := add_le_add (herr i) (herr j)
  refine ⟨hp,fun hm ↦ ?_⟩
  have h1 := (abs_le.mp (hp 0 1)).1
  have h2 := (abs_le.mp (hp 2 3)).2
  norm_num [Fin.sum_univ_succ] at hm
  linarith

/-- BF1.5 applied to the actual held activity read, after deriving its
exponential course from I, rather than treating a target as an activity. -/
theorem held_across_widening {C : Type*} [Fintype C] {ν : ℝ} (hν : 0<ν)
    (b0 b1 p0 p1 : C → ℝ) (v t : ℝ) :
    let w := v*(1-Real.exp (-ν*t))
    let x := fun b p i ↦ expConv ν (b i) (fun _ ↦ (1-v)*b i+v*p i) t
    (∑ i,(x b0 p0 i-x b1 p1 i)^2)-(∑ i,(b0 i-b1 i)^2)=
      2*w*(∑ i,(b0 i-b1 i)*((p0 i-p1 i)-(b0 i-b1 i)))+
        w^2*(∑ i,((p0 i-p1 i)-(b0 i-b1 i))^2) ∧
    ((∑ i,(b0 i-b1 i)^2)<(∑ i,(x b0 p0 i-x b1 p1 i)^2) ↔
      0<2*w*(∑ i,(b0 i-b1 i)*((p0 i-p1 i)-(b0 i-b1 i)))+
        w^2*(∑ i,((p0 i-p1 i)-(b0 i-b1 i))^2)) := by
  intro w x
  have hx i : x b0 p0 i-x b1 p1 i=
      (1-w)*(b0 i-b1 i)+w*(p0 i-p1 i) := by
    dsimp [x,w]
    rw [held_feature_read hν,held_feature_read hν]
    ring
  simp_rw [hx]
  exact across_widening (fun i ↦ b0 i-b1 i) (fun i ↦ p0 i-p1 i) w

/-- BF2.3's matched clipping comparison: at fixed endpoints a larger
feedback fraction cannot move any coordinate less far from its baseline. -/
theorem clipped_pull_monotone (b p g : ℝ) {v w : ℝ}
    (hv : 0 ≤ v) (hw : w ≤ 1) (hvw : v ≤ w) :
    |max ((1-v)*b+v*p-g) 0-max (b-g) 0| ≤
      |max ((1-w)*b+w*p-g) 0-max (b-g) 0| := by
  have hv1 : v ≤ 1 := hvw.trans hw
  have hw0 : 0 ≤ w := hv.trans hvw
  by_cases hbp : b ≤ p
  · have hbase : b-g ≤ (1-v)*b+v*p-g := by nlinarith only [hbp,hv]
    have hmon : (1-v)*b+v*p-g ≤ (1-w)*b+w*p-g := by nlinarith only [hbp,hvw]
    rw [abs_of_nonneg (sub_nonneg.mpr (max_le_max_right 0 hbase)),
      abs_of_nonneg (sub_nonneg.mpr (max_le_max_right 0 (hbase.trans hmon)))]
    exact sub_le_sub_right (max_le_max_right 0 hmon) _
  · have hpb := le_of_not_ge hbp
    have hbase : (1-v)*b+v*p-g ≤ b-g := by nlinarith only [hpb,hv]
    have hmon : (1-w)*b+w*p-g ≤ (1-v)*b+v*p-g := by nlinarith only [hpb,hvw]
    rw [abs_of_nonpos (sub_nonpos.mpr (max_le_max_right 0 hbase)),
      abs_of_nonpos (sub_nonpos.mpr (max_le_max_right 0 (hmon.trans hbase)))]
    exact neg_le_neg (sub_le_sub_right (max_le_max_right 0 hmon) _)

/-- The matched linear read's fraction has positive, diminishing scale
sensitivity; it always remains below one for nonnegative scale. -/
theorem feedback_scale_derivative {P L z : ℝ} (hP : 0<P) (hL : 0<L) (hz : 0 ≤ z) :
    HasDerivAt (fun q : ℝ ↦ q*L/(P+q*L)) (P*L/(P+z*L)^2) z ∧
      0<P*L/(P+z*L)^2 ∧ z*L/(P+z*L)<1 ∧
      (∀ y, z ≤ y → P*L/(P+y*L)^2 ≤ P*L/(P+z*L)^2) := by
  have hden : 0<P+z*L := add_pos_of_pos_of_nonneg hP (mul_nonneg hz hL.le)
  refine ⟨?_,by positivity,(div_lt_one hden).mpr (by linarith),?_⟩
  · have hd := ((hasDerivAt_id z).mul_const L).div
      (((hasDerivAt_id z).mul_const L).const_add P) hden.ne'
    convert hd using 1
    · funext q
      rfl
    · dsimp
      ring
  · intro y hy
    apply div_le_div_of_nonneg_left (mul_nonneg hP.le hL.le) (by positivity)
    have hdenmon : P+z*L ≤ P+y*L := by nlinarith only [hy,hL]
    exact pow_le_pow_left₀ hden.le hdenmon 2


/-- BF1.6--BF1.7 on four arbitrary full native probes. Each uses its own
state-dependent innovations. The complete target enclosures include all
input, focus, value and relation changes; their shared failure bill uses
only a union bound on the declared common probability space. -/
theorem native_feature_family {Ω : Type*} [MeasurableSpace Ω] {N n K : ℕ}
    {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    (A : Fin 4 → StateLearning Ω N n T Λ J) (μ : Measure Ω)
    (sameMeasure : ∀ i,(A i).run.data.μ=μ)
    (contained : ∀ i,(A i).Contained) (input : ∀ i,(A i).control.εu=0)
    (feature : Fin 4 → Fin K → Fin N) {H : ℝ}
    (window : ∀ i,H ≤ ((A i).horizon:ℝ))
    (bar0 : Fin 4 → Fin K → ℝ) (barT : Fin 4 → Fin K → ℝ → ℝ)
    (Δ : Fin 4 → ℝ → ℝ) (δ χ : Fin 4 → ℝ)
    (hδ : ∀ i,0 ≤ δ i) (hχ : ∀ i,0 ≤ χ i)
    (hΔ0 : ∀ i,∀ s ∈ Icc 0 H,0 ≤ Δ i s)
    (hT : ∀ i f,IntervalIntegrable (barT i f) volume 0 H)
    (hΔ : ∀ i,IntervalIntegrable (Δ i) volume 0 H)
    (entrance : ∀ i z,z ∈ (A i).run.good → ∀ f,
      |mindActivity (((A i).run.data.toPhysicalNoiseData.globalData z).state 0)
        (feature i f)-bar0 i f| ≤ δ i)
    (targets : ∀ i z,z ∈ (A i).run.good → ∀ s ∈ Icc 0 H,∀ f,
      |((A i).run.data.toPhysicalNoiseData.globalData z).target (feature i f) s-
        barT i f s| ≤ Δ i s)
    (noise : ∀ i z,z ∈ (A i).run.good → ∀ s ∈ Icc 0 H,∀ f,
      |((A i).run.data.toPhysicalNoiseData.globalData z).driver s.toNNReal
        (.inr (.inl (feature i f)))| ≤ χ i) {t : ℝ} (ht : t ∈ Icc 0 H) :
    let G := fun i z ↦ (A i).run.data.toPhysicalNoiseData.globalData z
    let actual := fun z i ↦ WithLp.toLp 2 (fun f ↦ mindActivity ((G i z).state t) (feature i f))
    let reference := fun z i ↦ WithLp.toLp 2
      (fun f ↦ expConv (G i z).data.activity.ν (bar0 i f) (barT i f) t)
    let error := fun z i ↦ Real.sqrt (K:ℝ)*
      (Real.exp (-(G i z).data.activity.ν*t)*δ i+
        (G i z).data.activity.ν*(∫ s in (0:ℝ)..t,
          Real.exp (-(G i z).data.activity.ν*(t-s))*Δ i s)+2*χ i)
    ∃ good : Set Ω,MeasurableSet good ∧ 1-(∑ i,(A i).run.control.failure) ≤ μ.real good ∧
      (∀ i,∀ᵐ z ∂μ,z ∈ good → (A i).experiment.OnOwnNoise z H.toNNReal) ∧
      ∀ z ∈ good,(∀ i,‖actual z i-reference z i‖ ≤ error z i) ∧
        (∀ i j,|‖actual z i-actual z j‖-‖reference z i-reference z j‖| ≤ error z i+error z j) ∧
        (‖reference z 0-reference z 1‖-‖reference z 2-reference z 3‖>∑ i,error z i →
          ‖actual z 2-actual z 3‖<‖actual z 0-actual z 1‖) := by
  intro G actual reference error
  let good := ⋂ i,(A i).run.good
  have hs i := (A i).own_tube (contained i) (input i)
  let : IsProbabilityMeasure μ := by
    rw [← sameMeasure 0]
    exact (A 0).experiment.ground.probability
  have hm : MeasurableSet good := MeasurableSet.iInter fun i ↦ (hs i).1
  have hb i : 1-(A i).run.control.failure ≤ μ.real ((A i).run.good) := by
    rw [← sameMeasure i]
    exact (hs i).2.1
  have hp := (awareness_frechet μ (fun i ↦ (A i).run.good) (fun i ↦ (hs i).1)).1
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hb i)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    mul_one,Fintype.card_fin] at hsum hp
  refine ⟨good,hm,by dsimp [good]; linarith only [hsum,hp],?_,?_⟩
  · intro i
    have hn := (hs i).2.2.1
    rw [sameMeasure i] at hn
    filter_upwards [hn] with z hz hzg
    have hnz := hz (mem_iInter.mp hzg i)
    have htime : H.toNNReal ≤ (A i).horizon := Real.toNNReal_le_iff_le_coe.mpr (window i)
    refine ⟨fun s hs ↦ hnz.1 s (hs.trans htime),?_⟩
    filter_upwards [hnz.2] with s hs hsm
    exact hs ⟨hsm.1,hsm.2.trans htime⟩
  · intro z hz
    have he i : ‖actual z i-reference z i‖ ≤ error z i := by
      have hzi : z ∈ (A i).run.good := mem_iInter.mp hz i
      have hcoord f := native_feature_error (G i z) (feature i f) (barT i f) (Δ i) (bar0 i f)
        (hT i f) (hΔ i) (entrance i z hzi f) (fun s hs ↦ targets i z hzi s hs f)
        (fun s hs ↦ noise i z hzi s hs f) ht
      have hn : 0 ≤ Real.exp (-(G i z).data.activity.ν*t)*δ i+
          (G i z).data.activity.ν*(∫ s in (0:ℝ)..t,
            Real.exp (-(G i z).data.activity.ν*(t-s))*Δ i s)+2*χ i := by
        apply add_nonneg (add_nonneg (mul_nonneg (Real.exp_pos _).le (hδ i)) _)
          (mul_nonneg (by norm_num) (hχ i))
        apply mul_nonneg (G i z).data.activity.ν_pos.le
        exact intervalIntegral.integral_nonneg ht.1 (fun s hs ↦ mul_nonneg
          (Real.exp_pos _).le (hΔ0 i s ⟨hs.1,hs.2.trans ht.2⟩))
      simpa only [error,Fintype.card_fin] using
        feature_euclidean_error (actual z i) (reference z i) hn hcoord
    exact ⟨he,(paired_distance_transfer (actual z) (reference z) (error z) he)⟩

/-- Equal baseline separation in BF1.4: a common within pattern contracts,
and an aligned across pattern with c>1 widens. These are the explicit held
reference vectors subsequently used in the native comparison and response. -/
theorem aligned_feature_read {F : Type*} [Fintype F]
    (b0 b1 b2 b3 p0 p1 pW : EuclideanSpace ℝ F) {w c : ℝ}
    (hw0 : 0<w) (hw1 : w<1) (hc : 1<c)
    (baseline : ‖b0-b1‖=‖b2-b3‖) (separated : 0<‖b0-b1‖)
    (alignment : p0-p1=c • (b0-b1)) :
    let x0 := (1-w) • b0+w • p0
    let x1 := (1-w) • b1+w • p1
    let x2 := (1-w) • b2+w • pW
    let x3 := (1-w) • b3+w • pW
    ‖x2-x3‖=(1-w)*‖b0-b1‖ ∧
    ‖x0-x1‖=(1+w*(c-1))*‖b0-b1‖ ∧
    ‖x2-x3‖<‖b0-b1‖ ∧ ‖b0-b1‖<‖x0-x1‖ := by
  intro x0 x1 x2 x3
  have hW : x2-x3=(1-w) • (b2-b3) := by dsimp [x2,x3]; module
  have hA : x0-x1=(1+w*(c-1)) • (b0-b1) := by
    calc
      _ = (1-w) • (b0-b1)+w • (p0-p1) := by dsimp [x0,x1]; module
      _ = _ := by rw [alignment]; module
  have hcoef : 0<w*(c-1) := mul_pos hw0 (sub_pos.mpr hc)
  rw [hW,hA,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr hw1),abs_of_pos (by linarith : 0<1+w*(c-1)),← baseline]
  exact ⟨rfl,rfl,by nlinarith only [mul_pos hw0 separated],
    by nlinarith only [mul_pos hcoef separated]⟩


/-- BF2.3 at any two moving states, followed by its matched-pattern clipped
read. The partial scale derivative is included only under its named holds. -/
theorem complete_relative_pull {P0 P1 L0 L1 : ℝ} (hP0 : 0<P0) (hP1 : 0<P1)
    (hL0 : 0 ≤ L0) (hL1 : 0 ≤ L1) (b p g : ℝ) :
    let v0 := L0/(P0+L0)
    let v1 := L1/(P1+L1)
    (v0<v1 ↔ L0/P0<L1/P1) ∧
    (L0/P0 ≤ L1/P1 →
      |max ((1-v0)*b+v0*p-g) 0-max (b-g) 0| ≤
        |max ((1-v1)*b+v1*p-g) 0-max (b-g) 0|) ∧
    (∀ shape z : ℝ,0<shape → 0 ≤ z →
      HasDerivAt (fun q : ℝ ↦ q*shape/(P0+q*shape)) (P0*shape/(P0+z*shape)^2) z ∧
        0<P0*shape/(P0+z*shape)^2 ∧ z*shape/(P0+z*shape)<1 ∧
        (∀ y,z ≤ y → P0*shape/(P0+y*shape)^2 ≤ P0*shape/(P0+z*shape)^2)) := by
  intro v0 v1
  refine ⟨relative_feedback hP0 hP1 hL0 hL1,?_,
    fun shape z hs hz ↦ feedback_scale_derivative hP0 hs hz⟩
  intro hratio
  have hv0 : 0 ≤ v0 := div_nonneg hL0 (add_nonneg hP0.le hL0)
  have hv1 : v1 ≤ 1 := (div_le_one (by linarith : 0<P1+L1)).mpr (by linarith)
  have hvv : v0 ≤ v1 := by
    by_contra hn
    have hh := (relative_feedback hP1 hP0 hL1 hL0).mp (lt_of_not_ge hn)
    exact not_lt_of_ge hratio hh
  exact clipped_pull_monotone b p g hv0 hv1 hvv

/-- BF1.4's held activity solutions yield the aligned geometry, for every
positive feedback fraction however small. The hold concerns these comparison
targets only; the moving native paths use `native_feature_family`. -/
theorem aligned_held_feature_read {F : Type*} [Fintype F]
    (B P : Fin 4 → EuclideanSpace ℝ F) {ν H v c : ℝ}
    (hν : 0<ν) (hH : 0<H) (hv0 : 0<v) (hv1 : v<1) (hc : 1<c)
    (within : P 2=P 3) (baseline : ‖B 0-B 1‖=‖B 2-B 3‖)
    (separated : 0<‖B 0-B 1‖) (alignment : P 0-P 1=c • (B 0-B 1)) :
    let w := v*(1-Real.exp (-ν*H))
    let x := fun i ↦ WithLp.toLp 2 (fun f ↦ expConv ν (B i f)
      (fun _ ↦ (1-v)*B i f+v*P i f) H)
    0<w ∧ w<1 ∧ (∀ i,x i=(1-w) • B i+w • P i) ∧
      ‖x 2-x 3‖=(1-w)*‖B 0-B 1‖ ∧
      ‖x 0-x 1‖=(1+w*(c-1))*‖B 0-B 1‖ ∧
      ‖x 2-x 3‖<‖B 0-B 1‖ ∧ ‖B 0-B 1‖<‖x 0-x 1‖ := by
  intro w x
  have he0 := Real.exp_pos (-ν*H)
  have he1 : Real.exp (-ν*H)<1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hw0 : 0<w := mul_pos hv0 (sub_pos.mpr he1)
  have hw1 : w<1 := by dsimp [w]; nlinarith only [mul_pos hv0 he0,hv1]
  have hx i : x i=(1-w) • B i+w • P i := by
    ext f
    change expConv ν (B i f) (fun _ ↦ (1-v)*B i f+v*P i f) H=
      (1-w)*B i f+w*P i f
    rw [held_feature_read hν]
    simp only [sub_self,mul_zero,add_zero]
    rfl
  have hg := aligned_feature_read (B 0) (B 1) (B 2) (B 3) (P 0) (P 1) (P 2)
    hw0 hw1 hc baseline separated alignment
  refine ⟨hw0,hw1,hx,?_⟩
  simpa only [hx,← within] using hg

/-- The full feature comparison and acquired common response on one joint
native event. All four feature experiments and both sequential responses
use their own loading. Reference geometry, retention and response margins
are separate obligations; their actual reads and common failure bill are
conclusions. No event or successful response is a supplied premise. -/
theorem native_feature_response {Ω : Type*} [MeasurableSpace Ω] {N n K : ℕ}
    {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    (A : Fin 4 → StateLearning Ω N n T Λ J) (μ : Measure Ω)
    (sameMeasure : ∀ i,(A i).run.data.μ=μ)
    (contained : ∀ i,(A i).Contained) (input : ∀ i,(A i).control.εu=0)
    (feature : Fin 4 → Fin K → Fin N) {H : ℝ}
    (window : ∀ i,H ≤ ((A i).horizon:ℝ))
    (bar0 : Fin 4 → Fin K → ℝ) (barT : Fin 4 → Fin K → ℝ → ℝ)
    (Δ : Fin 4 → ℝ → ℝ) (δ χ : Fin 4 → ℝ)
    (hδ : ∀ i,0 ≤ δ i) (hχ : ∀ i,0 ≤ χ i)
    (hΔ0 : ∀ i,∀ s ∈ Icc 0 H,0 ≤ Δ i s)
    (hT : ∀ i f,IntervalIntegrable (barT i f) volume 0 H)
    (hΔ : ∀ i,IntervalIntegrable (Δ i) volume 0 H)
    (entrance : ∀ i z,z ∈ (A i).run.good → ∀ f,
      |mindActivity (((A i).run.data.toPhysicalNoiseData.globalData z).state 0)
        (feature i f)-bar0 i f| ≤ δ i)
    (targets : ∀ i z,z ∈ (A i).run.good → ∀ s ∈ Icc 0 H,∀ f,
      |((A i).run.data.toPhysicalNoiseData.globalData z).target (feature i f) s-
        barT i f s| ≤ Δ i s)
    (noise : ∀ i z,z ∈ (A i).run.good → ∀ s ∈ Icc 0 H,∀ f,
      |((A i).run.data.toPhysicalNoiseData.globalData z).driver s.toNNReal
        (.inr (.inl (feature i f)))| ≤ χ i) {t : ℝ} (ht : t ∈ Icc 0 H)
    {Q : ℕ} (C : Fin 2 → StateLearning Ω N n T Λ J)
    (sameResponse : ∀ k,(C k).run.data.μ=μ)
    (cContained : ∀ k,(C k).Contained) (cInput : ∀ k,(C k).control.εu=0)
    (label : Fin 2 → Ω → Fin Q → Fin N) (lo hi : Fin 2 → Ω → Fin Q → ℝ)
    (w : ∀ i,∀ z∈(C i).run.good,∀ q,
      LearningWindowMargins (C i).run z (label i z q) (lo i z q) (hi i z q))
    (initial : ∀ i z (hz : z∈(C i).run.good) (h : 0<Q),(w i z hz ⟨0,h⟩).phase≤0)
    (next : ∀ i z (hz : z∈(C i).run.good) (q : Fin Q) (h : q.val+1<Q),
      (w i z hz ⟨q.val+1,h⟩).phase≤lo i z q+(C i).run.data.pause false ∧
      hi i z q+(C i).run.data.pause false≤hi i z ⟨q.val+1,h⟩)
    (query : Fin Q) (different same : Fin N) (distinct : different≠same)
    (across : ∀ z,label 0 z query=different) (within : ∀ z,label 1 z query=same) :
let G := fun i z ↦ (A i).run.data.toPhysicalNoiseData.globalData z
let actual := fun z i ↦ WithLp.toLp 2 (fun f ↦ mindActivity ((G i z).state t) (feature i f))
let reference := fun z i ↦ WithLp.toLp 2
  (fun f ↦ expConv (G i z).data.activity.ν (bar0 i f) (barT i f) t)
let error := fun z i ↦ Real.sqrt (K:ℝ)*
  (Real.exp (-(G i z).data.activity.ν*t)*δ i+
    (G i z).data.activity.ν*(∫ s in (0:ℝ)..t,
      Real.exp (-(G i z).data.activity.ν*(t-s))*Δ i s)+2*χ i)
    let observed := fun k z ↦
      (consecutivePlan (C k).run Q (label k) (lo k) (hi k)).observed z query
    let p := fun k ↦ μ.real {z | observed k z=Sum.inl different}
    (∃ good : Set Ω,MeasurableSet good ∧
      1-(∑ i,(A i).run.control.failure)-(∑ k,(C k).run.control.failure) ≤ μ.real good ∧
      (∀ i,∀ᵐ z ∂μ,z ∈ good → (A i).experiment.OnOwnNoise z H.toNNReal) ∧
      (∀ k,∀ᵐ z ∂μ,z ∈ good → (C k).experiment.OnOwnNoise z (C k).horizon) ∧
      ∀ z ∈ good,(∀ i,‖actual z i-reference z i‖ ≤ error z i) ∧
        (∀ i j,|‖actual z i-actual z j‖-‖reference z i-reference z j‖| ≤ error z i+error z j) ∧
        (‖reference z 0-reference z 1‖-‖reference z 2-reference z 3‖>∑ i,error z i →
          ‖actual z 2-actual z 3‖<‖actual z 0-actual z 1‖) ∧
        observed 0 z=Sum.inl different ∧ observed 1 z=Sum.inl same) ∧
      1-(C 0).control.failure ≤ p 0 ∧ p 1 ≤ (C 1).control.failure ∧
      1-(C 0).control.failure-(C 1).control.failure ≤ p 0-p 1 ∧
      ((C 0).control.failure+(C 1).control.failure<1 → p 1<p 0) := by
  intro G actual reference error observed p
  obtain ⟨fgood,hfm,hfp,hfo,hf⟩ := native_feature_family A μ sameMeasure contained input
    feature window bar0 barT Δ δ χ hδ hχ hΔ0 hT hΔ entrance targets noise ht
  have hp := calibrated_native_gap C cContained cInput label lo hi w initial next
    query different same distinct across within
  have cs k := (C k).own_tube (cContained k) (cInput k)
  let : IsProbabilityMeasure μ := by
    rw [← sameMeasure 0]
    exact (A 0).experiment.ground.probability
  let events : Option (Fin 2) → Set Ω := fun k ↦ k.elim fgood (fun k ↦ (C k).run.good)
  let good := ⋂ k,events k
  have hm : ∀ k,MeasurableSet (events k) := by
    intro k; cases k with
    | none => exact hfm
    | some k => exact (cs k).1
  have hc k : 1-(C k).run.control.failure ≤ μ.real ((C k).run.good) := by
    rw [← sameResponse k]
    exact (cs k).2.1
  have hsum := (awareness_frechet μ events hm).1
  simp only [Fintype.sum_option,Fin.sum_univ_two,Fintype.card_option,Fintype.card_fin,
    Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at hsum
  have hgF {z} (hz : z ∈ good) : z ∈ fgood := mem_iInter.mp hz none
  have hgC {z} (hz : z ∈ good) k : z ∈ (C k).run.good := mem_iInter.mp hz (some k)
  refine ⟨⟨good,MeasurableSet.iInter hm,?_,?_,?_,?_⟩,?_⟩
  · change μ.real fgood+(μ.real ((C 0).run.good)+μ.real ((C 1).run.good))-(2+1-1)
      ≤ μ.real good at hsum
    simp only [Fin.sum_univ_two]
    linarith only [hsum,hfp,hc 0,hc 1]
  · intro i
    filter_upwards [hfo i] with z hz hzg
    exact hz (hgF hzg)
  · intro k
    have ho := (cs k).2.2.1
    rw [sameResponse k] at ho
    filter_upwards [ho] with z hz hzg
    exact hz (hgC hzg k)
  · intro z hz
    have ha := hf z (hgF hz)
    have ho k := congrFun (reportPlan_plan_agreement (C k).run
      (consecutivePlan (C k).run Q (label k) (lo k) (hi k))
      (consecutivePlan_margins (C k).run (label k) (lo k) (hi k)
        (w k) (initial k) (next k)) z (hgC hz k)) query
    refine ⟨ha.1,ha.2.1,ha.2.2,?_,?_⟩
    · simpa only [observed,consecutivePlan,across] using ho 0
    · simpa only [observed,consecutivePlan,within] using ho 1
  · simpa only [sameResponse] using hp.2


end
end MindFormal.Concepts
