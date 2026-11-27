import MindFormal.Tools.ReflectedPaths
set_option linter.style.header false

/-!
A predictable version of a bounded progressive process, equal to it at almost every time on every
path. The running integral `U(t) = ∫_{(0,t]} u` of a progressive process is continuous and adapted
(the integral of a function measurable in time and the information at `t`), so each difference
quotient `(n + 1) (U(t) - U(t - 1/(n+1)))` is continuous and adapted, hence predictable; their
limit where it exists is predictable, and by Lebesgue's differentiation theorem it is `u(t)` at
almost every time. The version at `t` reads `u` only up to `t`, so two processes that agree up to a
time have versions that agree up to it. An integral over `(0, t]` of nonnegative time is the
interval integral of the function read through `ℝ → ℝ≥0`.
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)

/-- **An integral over `(0, t]` of nonnegative time is an interval integral.** -/
theorem setIntegral_Ioc_timeMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ≥0 → E) (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, g s ∂timeMeasure = ∫ x in (0 : ℝ)..(t : ℝ), g x.toNNReal := by
  have he := MathFin.ItoIntegralL2.measurableEmbedding_nnrealCoe
  have himg : ((↑) : ℝ≥0 → ℝ) '' Set.Ioc 0 t = Set.Ioc (0 : ℝ) t := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioc]
    constructor
    · rintro ⟨y, ⟨hay, hyb⟩, rfl⟩
      exact ⟨by exact_mod_cast hay, by exact_mod_cast hyb⟩
    · rintro ⟨hax, hxb⟩
      exact ⟨⟨x, hax.le⟩, ⟨by exact_mod_cast hax, by exact_mod_cast hxb⟩, rfl⟩
  rw [intervalIntegral.integral_of_le t.coe_nonneg, timeMeasure, he.restrict_comap, himg]
  have h2 : ∫ s : ℝ≥0, g s ∂(Measure.comap NNReal.toReal (volume.restrict (Set.Ioc 0 (t : ℝ))))
      = ∫ x : ℝ, g x.toNNReal ∂(Measure.map NNReal.toReal
        (Measure.comap NNReal.toReal (volume.restrict (Set.Ioc 0 (t : ℝ))))) := by
    rw [he.integral_map]
    simp
  have hs : Set.range NNReal.toReal ∩ Set.Ioc (0 : ℝ) t = Set.Ioc (0 : ℝ) t :=
    Set.inter_eq_right.mpr fun x (hx : x ∈ Set.Ioc (0 : ℝ) t) ↦
      (⟨⟨x, hx.1.le⟩, rfl⟩ : x ∈ Set.range NNReal.toReal)
  rw [h2, he.map_comap, Measure.restrict_restrict he.measurableSet_range, hs]

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

/-- A process is progressive: on each `[0,t] × Ω` it is measurable for the Borel sets of `[0,t]`
and the information at `t`. -/
def Progressive (ℱ : Filtration ℝ≥0 mΩ) (u : ℝ≥0 → Ω → E) : Prop :=
  ∀ t : ℝ≥0, StronglyMeasurable[(inferInstance : MeasurableSpace (Set.Iic t)).prod (ℱ t)]
    fun p : Set.Iic t × Ω ↦ u p.1 p.2

/-- The running integral `∫_{(0,t]} u`. -/
def runInt (u : ℝ≥0 → Ω → E) (t : ℝ≥0) (ω : Ω) : E := ∫ s in Set.Ioc 0 t, u s ω ∂timeMeasure

omit [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
/-- **The running integral of a progressive process is adapted.** -/
theorem stronglyAdapted_runInt {u : ℝ≥0 → Ω → E} (hu : Progressive ℱ u) :
    StronglyAdapted ℱ (runInt u) := by
  intro t
  have he : MeasurableEmbedding (Subtype.val : Set.Iic t → ℝ≥0) :=
    MeasurableEmbedding.subtype_coe measurableSet_Iic
  set ν := (timeMeasure.restrict (Set.Ioc 0 t)).comap (Subtype.val : Set.Iic t → ℝ≥0)
  have hmap : ν.map Subtype.val = timeMeasure.restrict (Set.Ioc 0 t) := by
    rw [he.map_comap, Measure.restrict_restrict he.measurableSet_range]
    congr 1
    rw [Set.inter_eq_right]
    rintro x ⟨-, hx⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hfin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [he.comap_apply, Measure.restrict_apply' measurableSet_Ioc]
    exact (measure_mono Set.inter_subset_right).trans_lt (by
      rw [MathFin.ItoIntegralL2.timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top)
  have heq : runInt u t = fun ω ↦ ∫ p : Set.Iic t, u p ω ∂ν := by
    funext ω
    rw [runInt, ← hmap, he.integral_map]
  rw [heq]
  have h := hu t
  let : MeasurableSpace Ω := ℱ t
  exact h.integral_prod_left' (μ := ν)

omit mΩ [CompleteSpace E] in
/-- The running integral of a process bounded by `C` is `C`-Lipschitz in time. -/
theorem norm_runInt_sub_le {u : ℝ≥0 → Ω → E} {C : ℝ} (hC : ∀ s ω, ‖u s ω‖ ≤ C)
    (hum : ∀ ω, Measurable fun s ↦ u s ω) (ω : Ω) {s t : ℝ≥0} (hst : s ≤ t) :
    ‖runInt u t ω - runInt u s ω‖ ≤ C * ((t : ℝ) - s) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ω)
  have hint : ∀ a b : ℝ≥0, IntegrableOn (fun r ↦ u r ω) (Set.Ioc a b) timeMeasure := fun a b ↦
    Measure.integrableOn_of_bounded (M := C) (by
      rw [MathFin.ItoIntegralL2.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
      (hum ω).aestronglyMeasurable (Eventually.of_forall fun r ↦ hC r ω)
  have hsplit : runInt u t ω = runInt u s ω + ∫ r in Set.Ioc s t, u r ω ∂timeMeasure := by
    rw [runInt, runInt, ← Set.Ioc_union_Ioc_eq_Ioc zero_le hst,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hint 0 s) (hint s t)]
  rw [hsplit, add_sub_cancel_left]
  calc ‖∫ r in Set.Ioc s t, u r ω ∂timeMeasure‖
      ≤ C * timeMeasure.real (Set.Ioc s t) :=
        norm_setIntegral_le_of_norm_le_const (by
          rw [MathFin.ItoIntegralL2.timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top)
          fun r _ ↦ hC r ω
    _ = C * ((t : ℝ) - s) := by
        rw [measureReal_def, MathFin.ItoIntegralL2.timeMeasure_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr (by exact_mod_cast hst))]

omit mΩ [CompleteSpace E] in
theorem continuous_runInt {u : ℝ≥0 → Ω → E} {C : ℝ} (hC : ∀ s ω, ‖u s ω‖ ≤ C)
    (hum : ∀ ω, Measurable fun s ↦ u s ω) (ω : Ω) : Continuous fun t ↦ runInt u t ω := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ω)
  refine LipschitzWith.continuous (K := ⟨C, hC0⟩) (LipschitzWith.of_dist_le_mul fun t s ↦ ?_)
  rcases le_total s t with h | h
  · rw [dist_eq_norm, NNReal.dist_eq]
    refine (norm_runInt_sub_le hC hum ω h).trans (le_of_eq ?_)
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    rfl
  · rw [dist_eq_norm, norm_sub_rev, NNReal.dist_eq, abs_sub_comm]
    refine (norm_runInt_sub_le hC hum ω h).trans (le_of_eq ?_)
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    rfl

/-- The difference quotient `(n + 1) (U(t) - U(t - 1/(n+1)))` of the running integral. -/
def diffQuot (u : ℝ≥0 → Ω → E) (n : ℕ) (z : ℝ≥0 × Ω) : E :=
  ((n : ℝ) + 1) • (runInt u z.1 z.2 - runInt u (z.1 - ((n : ℝ≥0) + 1)⁻¹) z.2)

/-- **The predictable version**: the limit of the difference quotients of the running integral. -/
def predVersion (u : ℝ≥0 → Ω → E) (z : ℝ≥0 × Ω) : E :=
  limUnder atTop fun n ↦ diffQuot u n z

/-- **The version is predictable.** -/
theorem stronglyMeasurable_predVersion {u : ℝ≥0 → Ω → E} (hu : Progressive ℱ u) {C : ℝ}
    (hC : ∀ s ω, ‖u s ω‖ ≤ C) (hum : ∀ ω, Measurable fun s ↦ u s ω) :
    StronglyMeasurable[ℱ.predictable] (predVersion u) := by
  have hU := stronglyAdapted_runInt hu
  have hshift : ∀ h : ℝ≥0, StronglyAdapted ℱ fun t ω ↦ runInt u (t - h) ω := fun h t ↦
    (hU (t - h)).mono (ℱ.mono tsub_le_self)
  have hcs : ∀ h : ℝ≥0, ∀ ω, Continuous fun t ↦ runInt u (t - h) ω := fun h ω ↦
    (continuous_runInt hC hum ω).comp (continuous_id.sub continuous_const)
  have hn : ∀ n : ℕ, StronglyMeasurable[ℱ.predictable] (diffQuot u n) := by
    intro n
    have h1 := hU.isStronglyPredictable_of_leftContinuous
      fun ω _ ↦ (continuous_runInt hC hum ω).continuousWithinAt
    have h2 := (hshift ((n : ℝ≥0) + 1)⁻¹).isStronglyPredictable_of_leftContinuous
      fun ω _ ↦ (hcs _ ω).continuousWithinAt
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (h1.sub h2).const_smul _
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact StronglyMeasurable.limUnder hn

omit mΩ in
/-- **The version is the process at almost every time, on every path.** -/
theorem ae_predVersion_eq {u : ℝ≥0 → Ω → E} {C : ℝ} (hC : ∀ s ω, ‖u s ω‖ ≤ C)
    (hum : ∀ ω, Measurable fun s ↦ u s ω) (ω : Ω) :
    ∀ᵐ s ∂timeMeasure, predVersion u (s, ω) = u s ω := by
  set f : ℝ → E := fun x ↦ u x.toNNReal ω
  have hfm : Measurable f := (hum ω).comp measurable_real_toNNReal
  have hfi : LocallyIntegrable f volume := by
    refine fun x ↦ ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
    exact Measure.integrableOn_of_bounded (M := C) (by simp [Real.volume_ball])
      hfm.aestronglyMeasurable (Eventually.of_forall fun y ↦ hC _ ω)
  have hld := LocallyIntegrable.ae_hasDerivAt_integral hfi
  have hbad : timeMeasure {s : ℝ≥0 | ¬ ∀ c, HasDerivAt (fun x ↦ ∫ t in c..x, f t) (f (s : ℝ))
      (s : ℝ)} = 0 := by
    have he := MathFin.ItoIntegralL2.measurableEmbedding_nnrealCoe
    rw [timeMeasure, he.comap_apply]
    refine measure_mono_null ?_ (ae_iff.mp hld)
    rintro _ ⟨s, hs, rfl⟩
    simpa [f] using hs
  have hzero : ∀ᵐ s : ℝ≥0 ∂timeMeasure, s ≠ 0 := by
    refine ae_iff.mpr ?_
    simpa using MathFin.ItoIntegralL2.timeMeasure_singleton 0
  have hder : ∀ᵐ s : ℝ≥0 ∂timeMeasure,
      ∀ c, HasDerivAt (fun x ↦ ∫ t in c..x, f t) (f (s : ℝ)) (s : ℝ) := ae_iff.mpr hbad
  filter_upwards [hzero, hder] with s hs0 hs
  have hspos : (0 : ℝ) < s := by have := pos_iff_ne_zero.mpr hs0; exact_mod_cast this
  set F : ℝ → E := fun x ↦ ∫ t in (0 : ℝ)..x, f t
  have hF : ∀ r : ℝ≥0, runInt u r ω = F r := fun r ↦ by
    rw [runInt, setIntegral_Ioc_timeMeasure]
  have hderiv := hs 0
  have hslope := hderiv.tendsto_slope_zero
  have hfs : f (s : ℝ) = u s ω := by simp [f]
  rw [hfs] at hslope
  -- the sequence `h_n = -1/(n+1)` tends to `0` through nonzero values
  have h0 : Tendsto (fun n : ℕ ↦ -((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    simp only [one_div, neg_zero] at this
    exact this
  have hh : Tendsto (fun n : ℕ ↦ -((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h0, Eventually.of_forall fun n ↦ ?_⟩
    have hn : ((n : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    simpa using hn
  have hlim := hslope.comp hh
  refine Tendsto.limUnder_eq ((tendsto_congr' ?_).mp hlim)
  have hev : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1)⁻¹ ≤ s := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hspos)
    filter_upwards [this] with n hn
    simpa [one_div] using hn.le
  filter_upwards [hev] with n hn
  have hsub : ((s - ((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ) = (s : ℝ) - ((n : ℝ) + 1)⁻¹ := by
    rw [NNReal.coe_sub (by exact_mod_cast hn)]
    push_cast
    rfl
  simp only [Function.comp_apply, diffQuot]
  rw [hF, hF, hsub, inv_neg, inv_inv, ← sub_eq_add_neg, neg_smul, ← smul_neg, neg_sub]

omit mΩ [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
/-- **The version reads the process only up to its time**: processes that agree at every time up to
`a` have versions that agree at every time up to `a`. -/
theorem predVersion_congr {u u' : ℝ≥0 → Ω → E} {ω : Ω} {a : ℝ≥0}
    (h : ∀ s ≤ a, u s ω = u' s ω) {s : ℝ≥0} (hs : s ≤ a) :
    predVersion u (s, ω) = predVersion u' (s, ω) := by
  have hU : ∀ r ≤ a, runInt u r ω = runInt u' r ω := fun r hr ↦
    setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ h x (hx.2.trans hr)
  have hd : ∀ n, diffQuot u n (s, ω) = diffQuot u' n (s, ω) := fun n ↦ by
    simp only [diffQuot]
    rw [hU s hs, hU _ (tsub_le_self.trans hs)]
  simp only [predVersion, hd]

omit mΩ [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
/-- **The version reads the process only up to its time, at almost every time**: processes that
agree at almost every time of `(0, a]` have versions that agree at every time up to `a`. -/
theorem predVersion_congr_ae {u u' : ℝ≥0 → Ω → E} {ω : Ω} {a : ℝ≥0}
    (h : ∀ᵐ r ∂timeMeasure, r ∈ Set.Ioc 0 a → u r ω = u' r ω) {s : ℝ≥0} (hs : s ≤ a) :
    predVersion u (s, ω) = predVersion u' (s, ω) := by
  have hU : ∀ r ≤ a, runInt u r ω = runInt u' r ω := fun r hr ↦
    setIntegral_congr_ae measurableSet_Ioc (by
      filter_upwards [h] with x hx hxI using hx ⟨hxI.1, hxI.2.trans hr⟩)
  have hd : ∀ n, diffQuot u n (s, ω) = diffQuot u' n (s, ω) := fun n ↦ by
    simp only [diffQuot]
    rw [hU s hs, hU _ (tsub_le_self.trans hs)]
  simp only [predVersion, hd]

end
end MindFormal
