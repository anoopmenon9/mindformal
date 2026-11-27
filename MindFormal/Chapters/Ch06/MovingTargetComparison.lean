import MindFormal.Chapters.Ch06.ClauseProofs
import MindFormal.Tools.ActivityConvolution
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
11.11 (SE2)-(SE3), 11.14 (SF10)-(SF12), 11.15: the reflected scalar comparison whose target is a
deterministic function of time, driven by the actual activity innovation from the actual start.
The integrated target ν∫c is moved into the driver, so the comparison is the constructed
reflected OU path of target zero with that shifted driver; it solves the scalar reflected
equation with drift ν(c(t)-y) and the original innovation.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- SE4: the integrated target support ν∫₀ᵗc of an interval-integrable target, as a continuous
path on [0,H]. -/
def targetSupport {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) (c : ℝ → ℝ)
    (hc : IntervalIntegrable c volume 0 H) : C(HorizonTime H, ℝ) :=
  ⟨fun t ↦ ν * ∫ s in (0:ℝ)..(t:ℝ), c s, by
    have hcont : ContinuousOn (fun x ↦ ∫ s in (0:ℝ)..x, c s) (uIcc 0 H) :=
      intervalIntegral.continuousOn_primitive_interval (by
        rw [uIcc_of_le hH]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hH).mp hc)
    rw [uIcc_of_le hH] at hcont
    exact continuous_const.mul (hcont.comp_continuous continuous_subtype_val
      (fun t ↦ t.property))⟩

/-- SE2, SE4: the reflected comparison with the time-dependent target c, start `start` and
driver w: the constructed reflected OU path of target zero driven by w plus ν∫c. -/
def scalarOUPath {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) (c : ℝ → ℝ)
    (hc : IntervalIntegrable c volume 0 H) (start : ℝ) (w : C(HorizonTime H, ℝ)) :
    C(HorizonTime H, ℝ) :=
  scalarOU hH ν 0 start (w + targetSupport hH ν c hc)

theorem scalarOUPath_initial {H start : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) (c : ℝ → ℝ)
    (hc : IntervalIntegrable c volume 0 H) (hs : 0 ≤ start) (w : C(HorizonTime H, ℝ)) :
    scalarOUPath hH ν c hc start w ⟨0, le_rfl, hH⟩ = start :=
  scalarOU_initial hH ν 0 hs _

/-- SE1, SE4: the moving-target comparison solves the scalar reflected integral equation with
drift ν(c(t)-y(t)), the ORIGINAL continuous innovation w and a minimal floor regulator. -/
theorem scalarOUPath_dynamics {H start : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) (c : ℝ → ℝ)
    (hc : IntervalIntegrable c volume 0 H) (hs : 0 ≤ start) (w : C(HorizonTime H, ℝ)) :
    ScalarDynamics hH (scalarOUPath hH ν c hc start w) w
      (fun t ↦ ν * (c t - (scalarOUPath hH ν c hc start w).IccExtend hH t)) := by
  set y := scalarOUPath hH ν c hc start w with hy
  have hd := scalarOU_dynamics hH ν 0 hs (w + targetSupport hH ν c hc)
  obtain ⟨hint, ⟨k, hk0, hkm, hkf, heq⟩, hnn⟩ := hd
  change IntervalIntegrable (fun t ↦ (ν : ℝ) * (0 - y.IccExtend hH t)) volume 0 H at hint
  have hcy : IntervalIntegrable (fun t ↦ (ν : ℝ) * (c t - y.IccExtend hH t)) volume 0 H := by
    have := (hc.const_mul (ν : ℝ)).add hint
    refine this.congr ?_
    intro t _
    ring
  refine ⟨hcy, ⟨k, hk0, hkm, hkf, ?_⟩, hnn⟩
  intro t
  have ht := heq t
  change y t = y ⟨0, le_rfl, hH⟩ + (∫ s in (0:ℝ)..(t:ℝ), (ν : ℝ) * (0 - y.IccExtend hH s)) +
    ((w t + targetSupport hH ν c hc t) - (w ⟨0, le_rfl, hH⟩ +
      targetSupport hH ν c hc ⟨0, le_rfl, hH⟩)) + k t at ht
  have hsub : uIcc (0:ℝ) t ⊆ uIcc 0 H := by
    rw [uIcc_of_le t.property.1, uIcc_of_le hH]
    exact Icc_subset_Icc le_rfl t.property.2
  have hct : IntervalIntegrable c volume 0 t := hc.mono_set hsub
  have hyt : IntervalIntegrable (fun s ↦ (ν : ℝ) * (0 - y.IccExtend hH s)) volume 0 t :=
    hint.mono_set hsub
  have hsplit : (∫ s in (0:ℝ)..(t:ℝ), (ν : ℝ) * (c s - y.IccExtend hH s)) =
      (∫ s in (0:ℝ)..(t:ℝ), (ν : ℝ) * (0 - y.IccExtend hH s)) +
        (ν : ℝ) * ∫ s in (0:ℝ)..(t:ℝ), c s := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hyt
      (hct.const_mul _)]
    apply intervalIntegral.integral_congr
    intro s _
    ring
  have h0 : targetSupport hH ν c hc ⟨0, le_rfl, hH⟩ = 0 := by
    simp [targetSupport]
  have htt : targetSupport hH ν c hc t = (ν : ℝ) * ∫ s in (0:ℝ)..(t:ℝ), c s := rfl
  rw [h0, htt] at ht
  rw [hsplit]
  linarith

/-- SE2: two moving-target comparisons driven by the same innovation are ordered when their
targets are ordered on [0,H] and their starts are ordered. -/
theorem scalarOUPath_mono {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) {c c' : ℝ → ℝ}
    (hc : IntervalIntegrable c volume 0 H) (hc' : IntervalIntegrable c' volume 0 H)
    (hcc : ∀ t ∈ Icc 0 H, c t ≤ c' t) {s s' : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ s')
    (w : C(HorizonTime H, ℝ)) (t : HorizonTime H) :
    scalarOUPath hH ν c hc s w t ≤ scalarOUPath hH ν c' hc' s' w t := by
  apply scalar_same_innovation_order hH _ _ w _ _ (scalarOUPath_dynamics hH ν c hc hs0 w)
    (scalarOUPath_dynamics hH ν c' hc' (hs0.trans hs) w) t
  · rw [scalarOUPath_initial hH ν c hc hs0, scalarOUPath_initial hH ν c' hc' (hs0.trans hs)]
    exact hs
  · intro u _ hyx
    simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_val]
    have hν : (0 : ℝ) ≤ ν := ν.coe_nonneg
    have := hcc u u.property
    nlinarith

/-- SE1-SE3: a nonnegative scalar reflected path whose time-dependent target lies between two
interval-integrable target functions through T is enclosed at T by the two moving-target
comparisons with the SAME innovation and its own initial value. -/
theorem scalar_path_enclosure {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (x w : C(HorizonTime H, ℝ)) (target lo hi : ℝ → ℝ)
    (hlo : IntervalIntegrable lo volume 0 H) (hhi : IntervalIntegrable hi volume 0 H)
    (hx : ScalarDynamics hH x w (fun t ↦ ν * (target t - x.IccExtend hH t)))
    (T : HorizonTime H) (hb : ∀ s : HorizonTime H, s ≤ T → lo s ≤ target s ∧ target s ≤ hi s) :
    scalarOUPath hH ν lo hlo (x ⟨0, le_rfl, hH⟩) w T ≤ x T ∧
      x T ≤ scalarOUPath hH ν hi hhi (x ⟨0, le_rfl, hH⟩) w T := by
  have hs := hx.nonnegative ⟨0, le_rfl, hH⟩
  constructor
  · apply scalar_same_innovation_order hH _ x w _ _ (scalarOUPath_dynamics hH ν lo hlo hs w) hx T
      (by rw [scalarOUPath_initial hH ν lo hlo hs w])
    intro s hst hxs
    simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_val]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (hb s hst).1 hxs) ν.coe_nonneg
  · apply scalar_same_innovation_order hH x _ w _ _ hx (scalarOUPath_dynamics hH ν hi hhi hs w) T
      (by rw [scalarOUPath_initial hH ν hi hhi hs w])
    intro s hst hxs
    simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_val]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (hb s hst).2 hxs) ν.coe_nonneg

/-- SE7: two moving-target comparisons with the same target and start, one driven by `w` and one
by the zero path, stay within twice the driver's excursion from its start. -/
theorem scalarOUPath_deviation {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) (c : ℝ → ℝ)
    (hc : IntervalIntegrable c volume 0 H) {start δ : ℝ} (hs : 0 ≤ start) (hδ : 0 ≤ δ)
    (w : C(HorizonTime H, ℝ)) (t : HorizonTime H)
    (hw : ∀ s, s ≤ t → |w s - w ⟨0, le_rfl, hH⟩| ≤ δ) :
    |scalarOUPath hH ν c hc start w t - scalarOUPath hH ν c hc start 0 t| ≤ 2 * δ := by
  set x := scalarOUPath hH ν c hc start w
  set y := scalarOUPath hH ν c hc start 0
  have hx := scalarOUPath_dynamics hH ν c hc hs w
  have hy := scalarOUPath_dynamics hH ν c hc hs 0
  have h0 : x ⟨0, le_rfl, hH⟩ = y ⟨0, le_rfl, hH⟩ := by
    rw [scalarOUPath_initial hH ν c hc hs, scalarOUPath_initial hH ν c hc hs]
  have horder : ∀ (u v : C(HorizonTime H, ℝ)) (s : HorizonTime H), v s ≤ u s →
      (ν : ℝ) * (c s - u.IccExtend hH s) ≤ ν * (c s - v.IccExtend hH s) := by
    intro u v s h
    simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_val]
    exact mul_le_mul_of_nonneg_left (by linarith) ν.coe_nonneg
  have forward := scalar_dissipative_comparison hH x y w 0 _ _ hx hy t hδ
    (by rw [h0, sub_self]; exact hδ) (by simpa using hw) (fun s _ h ↦ horder x y s h)
  have backward := scalar_dissipative_comparison hH y x 0 w _ _ hy hx t hδ
    (by rw [h0, sub_self]; exact hδ) (by simpa [abs_sub_comm] using hw)
    (fun s _ h ↦ horder y x s h)
  exact abs_le.mpr ⟨by linarith, forward⟩

/-- SE7: with a nonnegative target, the comparison driven by the zero innovation is the
deterministic convolution of its target, `x̄(t) = e^{-νt}x⁰ + ν∫₀ᵗe^{-ν(t-w)}c(w)dw`. -/
theorem scalarOUPath_zero {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) (c : ℝ → ℝ)
    (hc : IntervalIntegrable c volume 0 H) (hc0 : ∀ t ∈ Icc 0 H, 0 ≤ c t) {start : ℝ}
    (hs : 0 ≤ start) (t : HorizonTime H) :
    scalarOUPath hH ν c hc start 0 t = expConv ν start c t := by
  obtain ⟨hac, hint⟩ := expConv_integral (ν := ν) (x₀ := start) hH hc
  have hcont : ContinuousOn (expConv ν start c) (Icc 0 H) := by
    have := hac.continuousOn
    rwa [uIcc_of_le hH] at this
  set m : C(HorizonTime H, ℝ) :=
    ⟨fun t ↦ expConv ν start c t, hcont.comp_continuous continuous_subtype_val
      (fun t ↦ t.property)⟩
  have hmE : ∀ u ∈ Icc 0 H, m.IccExtend hH u = expConv ν start c u := by
    intro u hu
    simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem hH m hu]
    rfl
  have hm : ScalarDynamics hH m 0 (fun t ↦ ν * (c t - m.IccExtend hH t)) := by
    refine ⟨?_, ⟨0, rfl, monotone_const, fun _ _ _ _ ↦ rfl, fun t ↦ ?_⟩, fun t ↦ ?_⟩
    · exact (hc.sub ((m.IccExtend hH).continuous.intervalIntegrable 0 H)).const_mul _
    · have hsub : uIcc (0:ℝ) t ⊆ Icc 0 H := by
        rw [uIcc_of_le t.property.1]; exact Icc_subset_Icc le_rfl t.property.2
      have he : (∫ s in (0:ℝ)..(t:ℝ), (ν : ℝ) * (c s - m.IccExtend hH s)) =
          ∫ s in (0:ℝ)..(t:ℝ), (ν : ℝ) * (c s - expConv ν start c s) :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [hmE u (hsub hu)]
      have h := hint 0 t le_rfl t.property.1 t.property.2
      rw [expConv_zero] at h
      change expConv ν start c t = expConv ν start c 0 + _ + ((0 : ℝ) - 0) + 0
      rw [he, expConv_zero]
      linarith
    · change 0 ≤ expConv ν start c t
      unfold expConv
      exact mul_nonneg (Real.exp_pos _).le (add_nonneg hs (mul_nonneg ν.coe_nonneg
        (intervalIntegral.integral_nonneg t.property.1 fun w hw ↦
          mul_nonneg (Real.exp_pos _).le (hc0 w ⟨hw.1, hw.2.trans t.property.2⟩))))
  have hy := scalarOUPath_dynamics hH ν c hc hs 0
  have h0 : scalarOUPath hH ν c hc start 0 ⟨0, le_rfl, hH⟩ = m ⟨0, le_rfl, hH⟩ := by
    rw [scalarOUPath_initial hH ν c hc hs]
    exact (expConv_zero _ _ _).symm
  have horder : ∀ (u v : C(HorizonTime H, ℝ)) (s : HorizonTime H), v s ≤ u s →
      (ν : ℝ) * (c s - u.IccExtend hH s) ≤ ν * (c s - v.IccExtend hH s) := by
    intro u v s h
    simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_val]
    exact mul_le_mul_of_nonneg_left (by linarith) ν.coe_nonneg
  have h1 := scalar_dissipative_comparison hH _ m 0 0 _ _ hy hm t le_rfl
    (by rw [h0, sub_self]) (by simp) (fun s _ h ↦ horder _ m s h)
  have h2 := scalar_dissipative_comparison hH m _ 0 0 _ _ hm hy t le_rfl
    (by rw [h0, sub_self]) (by simp) (fun s _ h ↦ horder m _ s h)
  change _ = m t
  linarith

/-- SE4: the moving-target comparison is measurable in a measurable start and driver. -/
theorem scalarOUPath_measurable {Ω : Type*} [MeasurableSpace Ω] {H : ℝ} (hH : 0 ≤ H)
    (ν : ℝ≥0) (c : ℝ → ℝ) (hc : IntervalIntegrable c volume 0 H) (start : Ω → ℝ)
    (w : Ω → C(HorizonTime H, ℝ)) (hs : Measurable start) (hw : Measurable w) :
    Measurable (fun z ↦ scalarOUPath hH ν c hc (start z) (w z)) := by
  apply scalarOU_measurable hH ν 0 start (fun z ↦ w z + targetSupport hH ν c hc) hs
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun z ↦ w z t + targetSupport hH ν c hc t)
  exact ((ContinuousMap.measurable_eval t).comp hw).add_const _

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 11.11 (SE2): the moving-target comparison for content i on the actual run: target c (a
deterministic interval-integrable function of time), the actual starting activity and exactly
the actual activity innovation. -/
def actualScalarOUPath (S : PhysicalNoiseData Ω N n T Λ J 𝒩) (H : ℝ≥0) (i : Fin N)
    (c : ℝ → ℝ) (hc : IntervalIntegrable c volume 0 H) (z : Ω) : C(HorizonTime (H : ℝ), ℝ) :=
  scalarOUPath H.coe_nonneg (actualScalarRate S) c hc (mindActivity (S.start z).val i)
    (actualScalarDriver S H i z)

theorem actualScalarOUPath_measurable (S : PhysicalNoiseData Ω N n T Λ J 𝒩) (H : ℝ≥0)
    (i : Fin N) (c : ℝ → ℝ) (hc : IntervalIntegrable c volume 0 H) :
    Measurable (actualScalarOUPath S H i c hc) := by
  apply scalarOUPath_measurable H.coe_nonneg _ c hc (fun z ↦ mindActivity (S.start z).val i)
    (actualScalarDriver S H i)
  · exact (measurable_pi_apply (.inr (.inl i))).comp
      (S.start_measurable.mono (S.filtration.le 0) le_rfl)
  · exact actualScalarDriver_measurable S H i

/-- 11.11 (SE3), 11.14 (SF10): on any draw, through any time at which the actual complete
target of i has stayed between two deterministic target functions, the actual activity lies
between the two moving-target comparisons. -/
theorem actualScalar_path_comparison (S : PhysicalNoiseData Ω N n T Λ J 𝒩) (H : ℝ≥0)
    (i : Fin N) (z : Ω) {lo hi : ℝ → ℝ} (hlo : IntervalIntegrable lo volume 0 H)
    (hhi : IntervalIntegrable hi volume 0 H) (t : HorizonTime (H : ℝ))
    (hb : ∀ s : HorizonTime (H : ℝ), s ≤ t →
      lo s ≤ actualTarget S i z s ∧ actualTarget S i z s ≤ hi s) :
    actualScalarOUPath S H i lo hlo z t ≤ actualScalarPath S H i z t ∧
      actualScalarPath S H i z t ≤ actualScalarOUPath S H i hi hhi z t := by
  let D := (S.globalData z).toFinite H
  have hdyn := physical_scalar_dynamics D D.coupledHistory i
  have hx0 : pathCoordinate (D.response D.coupledHistory) (.inr (.inl i))
      ⟨0, le_rfl, H.coe_nonneg⟩ = mindActivity (S.start z).val i := by
    change mindActivity (D.response D.coupledHistory ⟨0, le_rfl, H.coe_nonneg⟩) i = _
    rw [(physical_response_spec D D.coupledHistory).1]
    rfl
  have hh := scalar_path_enclosure H.coe_nonneg ⟨D.data.activity.ν, D.data.activity.ν_pos.le⟩
    (pathCoordinate (D.response D.coupledHistory) (.inr (.inl i)))
    (pathCoordinate D.driver (.inr (.inl i))) (D.scalarTarget D.coupledHistory i) lo hi hlo hhi
    hdyn t (by
      intro s hs
      rw [global_scalarTarget (S.globalData z) H s.property i]
      exact hb s hs)
  rw [hx0] at hh
  rw [actualScalarPath_finite]
  exact hh

/-! ### 11.11 (SE2)-(SE3): the probability envelope with deterministic target functions -/

/-- 11.11 (SE2): on an event E, at every time of [0,H] before the first actual hit of level a,
the actual complete target of i lies between the deterministic target functions lo and hi. -/
def StoppedTargetPathEnclosure (S : PhysicalNoiseData Ω N n T Λ J 𝒩) (H : ℝ≥0) (E : Set Ω)
    (i : Fin N) (a : ℝ) (lo hi : ℝ → ℝ) : Prop :=
  ∀ z ∈ E, ∀ t : HorizonTime (H : ℝ),
    (∀ s : HorizonTime (H : ℝ), s < t → actualScalarPath S H i z s < a) →
    lo t ≤ actualTarget S i z t ∧ actualTarget S i z t ≤ hi t

/-- 11.11 (SE2): the universal enclosure by the constant functions 0 and 1-g, on every path. -/
theorem stopped_universal_path_enclosure (S : PhysicalNoiseData Ω N n T Λ J 𝒩) (H : ℝ≥0)
    (i : Fin N) (a : ℝ) :
    StoppedTargetPathEnclosure S H univ i a (fun _ ↦ 0) (fun _ ↦ 1 - S.data.activity.g) := by
  intro z _ t _
  have hb := assembledTarget_bounds (S.globalData z).data ((S.globalData z).input t)
    ((S.globalData z).pulse t) ((S.globalData z).state t) i
  exact ⟨hb.1, hb.2.le⟩

/-- 11.11 (SE2)-(SE3): the comparison bookkeeping on an event E with failure at most ε, for
deterministic target functions. -/
def eventScalarPathPassage (S : PhysicalNoiseData Ω N n T Λ J 𝒩) [IsProbabilityMeasure S.μ]
    (H : ℝ≥0) (E : Set Ω) (hE : MeasurableSet E) {ε : ℝ} (hfail : S.μ.real Eᶜ ≤ ε)
    (i : Fin N) (a : ℝ) (lo hi : ℝ → ℝ) (hlo : IntervalIntegrable lo volume 0 H)
    (hhi : IntervalIntegrable hi volume 0 H) (he : StoppedTargetPathEnclosure S H E i a lo hi) :
    ScalarPassage S.μ
      (fun z ↦ (actualScalarOUPath S H i lo hlo z).IccExtend H.coe_nonneg)
      (fun z ↦ (actualScalarPath S H i z).IccExtend H.coe_nonneg)
      (fun z ↦ (actualScalarOUPath S H i hi hhi z).IccExtend H.coe_nonneg) H a
      (S.μ.real {z | scalarHit a (actualScalarOUPath S H i lo hlo z)})
      (S.μ.real {z | scalarHit a (actualScalarOUPath S H i hi hhi z)}) ε where
  good := E
  measurable_good := hE
  failure := hfail
  actual_search := fun z _ ↦ scalarNativeSearch H.coe_nonneg a (actualScalarPath S H i z)
  comparison := by
    intro z hz t ht hbefore
    let t' : HorizonTime (H : ℝ) := ⟨t, ht⟩
    have hb := actualScalar_path_comparison S H i z hlo hhi t' (by
      intro s hst
      apply he z hz s
      intro r hrs
      have hr := hbefore r r.property.1 (lt_of_lt_of_le hrs hst)
      change Set.IccExtend H.coe_nonneg (actualScalarPath S H i z) (r : ℝ) < a at hr
      rwa [Set.IccExtend_val] at hr)
    change Set.IccExtend H.coe_nonneg (actualScalarOUPath S H i lo hlo z) (t' : ℝ) ≤
      Set.IccExtend H.coe_nonneg (actualScalarPath S H i z) (t' : ℝ) ∧
      Set.IccExtend H.coe_nonneg (actualScalarPath S H i z) (t' : ℝ) ≤
      Set.IccExtend H.coe_nonneg (actualScalarOUPath S H i hi hhi z) (t' : ℝ)
    simpa only [Set.IccExtend_val] using hb
  measurable_actual := by
    simpa only [← scalarHit_iff_extension H.coe_nonneg] using
      scalarHit_measurable (actualScalarPath_measurable S H i) a
  measurable_comparisons := by
    constructor <;> simpa only [← scalarHit_iff_extension H.coe_nonneg] using
      scalarHit_measurable (actualScalarOUPath_measurable S H i _ _) a
  lower_passage := by simp only [← scalarHit_iff_extension H.coe_nonneg, le_refl]
  upper_passage := by simp only [← scalarHit_iff_extension H.coe_nonneg, le_refl]

/-- For any case of noise. At the constant case this theorem is `result_11_11_clause_1`. -/
theorem result_11_11_clause_1_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (H : ℝ≥0) (i : Fin N) {a ε : ℝ} (lo hi : ℝ → ℝ) (hlo : IntervalIntegrable lo volume 0 H)
    (hhi : IntervalIntegrable hi volume 0 H) (E : Set Ω) (hE : MeasurableSet E)
    (hfail : experiment.data.μ.real Eᶜ ≤ ε)
    (enclosure : StoppedTargetPathEnclosure experiment.data.toPhysicalNoiseData H E i a lo hi) :
    let S := experiment.data.toPhysicalNoiseData
    let F := fun (c : ℝ → ℝ) (hc : IntervalIntegrable c volume 0 H) ↦
      S.μ.real {z | scalarHit a (actualScalarOUPath S H i c hc z)}
    let P := S.μ.real {z | ∃ t ∈ Icc 0 (H : ℝ), a ≤ mindActivity ((S.globalData z).state t) i}
    max (F (fun _ ↦ 0) intervalIntegrable_const) (F lo hlo - ε) ≤ P ∧
      P ≤ min (F (fun _ ↦ 1 - S.data.activity.g) intervalIntegrable_const) (F hi hhi + ε) := by
  intro S F P
  have : IsProbabilityMeasure S.μ := experiment.ground.probability
  have hev : {z | ∃ t ∈ Icc 0 (H : ℝ), a ≤
      (fun z ↦ (actualScalarPath S H i z).IccExtend H.coe_nonneg) z t} =
      {z | ∃ t ∈ Icc 0 (H : ℝ), a ≤ mindActivity ((S.globalData z).state t) i} := by
    ext z
    apply exists_congr
    intro t
    apply and_congr_right
    intro ht
    change a ≤ Set.IccExtend H.coe_nonneg (actualScalarPath S H i z) t ↔ _
    rw [Set.IccExtend_of_mem H.coe_nonneg (actualScalarPath S H i z) ht]
    rfl
  have hu := scalar_passage_sandwich S.μ (eventScalarPathPassage S H univ MeasurableSet.univ
    (ε := 0) (by simp) i a (fun _ ↦ 0) (fun _ ↦ 1 - S.data.activity.g) intervalIntegrable_const
    intervalIntegrable_const (stopped_universal_path_enclosure S H i a))
  have hc := scalar_passage_sandwich S.μ
    (eventScalarPathPassage S H E hE hfail i a lo hi hlo hhi enclosure)
  rw [hev] at hu hc
  exact ⟨max_le (by linarith [hu.1]) hc.1, le_min (by linarith [hu.2]) hc.2⟩

/-! ### 11.14 (SF10), (SF12): the simultaneous quorum with deterministic target functions -/

/-- For any case of noise. At the constant case this theorem is `result_11_14_clause_6`. -/
theorem result_11_14_clause_6_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) (H : ℝ≥0)
    (members : Finset (Fin N)) (m : ℕ) (need : ℝ) (lo hi : Fin N → ℝ → ℝ)
    (hlo : ∀ i, IntervalIntegrable (lo i) volume 0 H)
    (hhi : ∀ i, IntervalIntegrable (hi i) volume 0 H) (E : Set Ω) {ε : ℝ}
    (hfail : experiment.data.μ.real Eᶜ ≤ ε)
    (enclosure : ∀ z ∈ E, ∀ i ∈ members, ∀ t : HorizonTime (H : ℝ),
      lo i t ≤ actualTarget experiment.data.toPhysicalNoiseData i z t ∧
        actualTarget experiment.data.toPhysicalNoiseData i z t ≤ hi i t) :
    let S := experiment.data.toPhysicalNoiseData
    S.μ.real {z | searchQuorum members m need
        (fun i ↦ actualScalarOUPath S H i (lo i) (hlo i) z)} - ε ≤
        S.μ.real {z | searchQuorum members m need (fun i ↦ actualScalarPath S H i z)} ∧
      S.μ.real {z | searchQuorum members m need (fun i ↦ actualScalarPath S H i z)} ≤
        S.μ.real {z | searchQuorum members m need
          (fun i ↦ actualScalarOUPath S H i (hi i) (hhi i) z)} + ε := by
  intro S
  have : IsProbabilityMeasure S.μ := experiment.ground.probability
  have hcomp (z : Ω) (hz : z ∈ E) (i : Fin N) (hi' : i ∈ members) (t : HorizonTime (H : ℝ)) :=
    actualScalar_path_comparison S H i z (hlo i) (hhi i) t (fun s _ ↦ enclosure z hz i hi' s)
  apply criterion_probability_sandwich S.μ E _ _ _ hfail
  · rintro z ⟨hz, t, ht⟩
    refine ⟨t, ht.trans (Finset.card_le_card ?_)⟩
    intro i hi'
    simp only [Finset.mem_filter] at hi' ⊢
    exact ⟨hi'.1, hi'.2.trans (hcomp z hz i hi'.1 t).1⟩
  · rintro z ⟨hz, t, ht⟩
    refine ⟨t, ht.trans (Finset.card_le_card ?_)⟩
    intro i hi'
    simp only [Finset.mem_filter] at hi' ⊢
    exact ⟨hi'.1, hi'.2.trans (hcomp z hz i hi'.1 t).2⟩

/-- For any case of noise. At the constant case this theorem is `result_11_14_clause_13_wait`. -/
theorem result_11_14_clause_13_wait_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (H : ℝ≥0) (members : Finset (Fin N)) (m : ℕ) (need : ℝ) (lo hi : Fin N → ℝ → ℝ)
    (hlo : ∀ i, IntervalIntegrable (lo i) volume 0 H)
    (hhi : ∀ i, IntervalIntegrable (hi i) volume 0 H) (E : Set Ω) {ε εwait : ℝ}
    (hfail : experiment.data.μ.real Eᶜ ≤ ε)
    (enclosure : ∀ z ∈ E, ∀ i ∈ members, ∀ t : HorizonTime (H : ℝ),
      lo i t ≤ actualTarget experiment.data.toPhysicalNoiseData i z t ∧
        actualTarget experiment.data.toPhysicalNoiseData i z t ≤ hi i t)
    (deadline : experiment.data.μ.real {z | searchQuorum members m need
      (fun i ↦ actualScalarOUPath experiment.data.toPhysicalNoiseData H i (hi i) (hhi i) z)} + ε ≤
        εwait) :
    1 - εwait ≤ experiment.data.μ.real {z | ¬ searchQuorum members m need
      (fun i ↦ actualScalarPath experiment.data.toPhysicalNoiseData H i z)} := by
  have : IsProbabilityMeasure experiment.data.μ := experiment.ground.probability
  have hq := (result_11_14_clause_6_general experiment H members m need lo hi hlo hhi E hfail
    enclosure).2
  set A := {z | searchQuorum members m need
    (fun i ↦ actualScalarPath experiment.data.toPhysicalNoiseData H i z)} with hA
  have hcomp : {z | ¬ searchQuorum members m need
      (fun i ↦ actualScalarPath experiment.data.toPhysicalNoiseData H i z)} = Aᶜ := rfl
  rw [hcomp]
  have hu := measureReal_union_le (μ := experiment.data.μ) A Aᶜ
  rw [union_compl_self, probReal_univ] at hu
  change experiment.data.μ.real A ≤ experiment.data.μ.real _ + ε at hq
  linarith

/-- For any case of noise. At the constant case this theorem is `result_11_14_clause_9`. -/
theorem result_11_14_clause_9_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) (H : ℝ≥0)
    (members : Finset (Fin N)) (need : ℝ) :
    let S := experiment.data.toPhysicalNoiseData
    let Q := fun (c : Fin N → ℝ → ℝ) (hc : ∀ i, IntervalIntegrable (c i) volume 0 H)
      (st : Fin N → ℝ) (m : ℕ) ↦ S.μ.real {z | searchQuorum members m need
        (fun i ↦ scalarOUPath H.coe_nonneg (actualScalarRate S) (c i) (hc i) (st i)
          (actualScalarDriver S H i z))}
    (∀ c hc st m m', m ≤ m' → Q c hc st m' ≤ Q c hc st m) ∧
    (∀ c c' hc hc' st st' m, (∀ i, ∀ t ∈ Icc 0 (H : ℝ), c i t ≤ c' i t) → (∀ i, 0 ≤ st i) →
      (∀ i, st i ≤ st' i) → Q c hc st m ≤ Q c' hc' st' m) := by
  intro S Q
  have : IsProbabilityMeasure S.μ := experiment.ground.probability
  refine ⟨fun c hc st m m' hm ↦ measureReal_mono ?_,
    fun c c' hc hc' st st' m hcc hs0 hs ↦ measureReal_mono ?_⟩
  · rintro z ⟨t, ht⟩
    exact ⟨t, hm.trans ht⟩
  · rintro z ⟨t, ht⟩
    refine ⟨t, ht.trans (Finset.card_le_card ?_)⟩
    intro i hi'
    simp only [Finset.mem_filter] at hi' ⊢
    exact ⟨hi'.1, hi'.2.trans (scalarOUPath_mono H.coe_nonneg _ (hc i) (hc' i) (hcc i)
      (hs0 i) (hs i) _ t)⟩

/-! ### 11.15: the finite-trial correct-report contrast with deterministic target functions -/

/-- For any case of noise. At the constant case this theorem is `result_11_15_clause_3`. -/
theorem result_11_15_clause_3_general (control trained : NoiseExperiment Ω N n T Λ J 𝒩)
    (i : Fin N) {Hc Ht : ℝ≥0} {a εc εt εr : ℝ} (loC hiT : ℝ → ℝ)
    (hloC : IntervalIntegrable loC volume 0 Hc) (hhiT : IntervalIntegrable hiT volume 0 Ht)
    (Ec Et : Set Ω) (hEc : MeasurableSet Ec) (hEt : MeasurableSet Et)
    (hfc : control.data.μ.real Ecᶜ ≤ εc) (hft : trained.data.μ.real Etᶜ ≤ εt)
    (enclosureC : StoppedTargetPathEnclosure control.data.toPhysicalNoiseData Hc Ec i a loC
      (fun _ ↦ 1))
    (enclosureT : StoppedTargetPathEnclosure trained.data.toPhysicalNoiseData Ht Et i a
      (fun _ ↦ 0) hiT)
    (reportC reportT : Set Ω)
    (controlReport : control.data.μ.real ({z | ∃ t ∈ Icc 0 (Hc : ℝ), a ≤
        mindActivity ((control.data.toPhysicalNoiseData.globalData z).state t) i} \ reportC) ≤ εr)
    (trainedReport : reportT ⊆ {z | ∃ t ∈ Icc 0 (Ht : ℝ), a ≤
        mindActivity ((trained.data.toPhysicalNoiseData.globalData z).state t) i})
    (separation : trained.data.μ.real {z | scalarHit a
        (actualScalarOUPath trained.data.toPhysicalNoiseData Ht i hiT hhiT z)} + εt <
      control.data.μ.real {z | scalarHit a
        (actualScalarOUPath control.data.toPhysicalNoiseData Hc i loC hloC z)} - εc - εr) :
    trained.data.μ.real reportT < control.data.μ.real reportC := by
  have hPc : IsProbabilityMeasure control.data.μ := control.ground.probability
  have hPt : IsProbabilityMeasure trained.data.μ := trained.ground.probability
  have hc := (result_11_11_clause_1_general control Hc i loC (fun _ ↦ 1) hloC
    intervalIntegrable_const Ec hEc hfc enclosureC).1
  have ht := (result_11_11_clause_1_general trained Ht i (fun _ ↦ 0) hiT
    intervalIntegrable_const hhiT Et hEt hft enclosureT).2
  have hcl : control.data.μ.real {z | scalarHit a
      (actualScalarOUPath control.data.toPhysicalNoiseData Hc i loC hloC z)} - εc ≤
      control.data.μ.real {z | ∃ t ∈ Icc 0 (Hc : ℝ), a ≤
        mindActivity ((control.data.toPhysicalNoiseData.globalData z).state t) i} :=
    le_trans (le_max_right _ _) hc
  have htu : trained.data.μ.real {z | ∃ t ∈ Icc 0 (Ht : ℝ), a ≤
        mindActivity ((trained.data.toPhysicalNoiseData.globalData z).state t) i} ≤
      trained.data.μ.real {z | scalarHit a
        (actualScalarOUPath trained.data.toPhysicalNoiseData Ht i hiT hhiT z)} + εt :=
    le_trans ht (min_le_right _ _)
  have hrt : trained.data.μ.real reportT ≤ trained.data.μ.real {z | ∃ t ∈ Icc 0 (Ht : ℝ), a ≤
      mindActivity ((trained.data.toPhysicalNoiseData.globalData z).state t) i} :=
    measureReal_mono trainedReport
  have hrc : control.data.μ.real {z | ∃ t ∈ Icc 0 (Hc : ℝ), a ≤
      mindActivity ((control.data.toPhysicalNoiseData.globalData z).state t) i} ≤
      control.data.μ.real reportC + εr := by
    have hsub : {z | ∃ t ∈ Icc 0 (Hc : ℝ), a ≤
        mindActivity ((control.data.toPhysicalNoiseData.globalData z).state t) i} ⊆
        reportC ∪ ({z | ∃ t ∈ Icc 0 (Hc : ℝ), a ≤
          mindActivity ((control.data.toPhysicalNoiseData.globalData z).state t) i} \ reportC) := by
      intro z hz
      by_cases h : z ∈ reportC
      · exact Or.inl h
      · exact Or.inr ⟨hz, h⟩
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))
  linarith

end
end MindFormal
