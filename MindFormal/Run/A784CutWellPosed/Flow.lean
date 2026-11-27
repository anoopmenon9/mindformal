import MindFormal.Tools.A775KilledProbe.Products
set_option linter.style.header false

/-! A complete transition family and its strong generator on the physical states.

A `Flow P` is one Markov kernel `K t` for every duration `t`, each keeping the physical set `P`,
the identity at duration zero and with the semigroup law on `P`: the complete transition of a
constant input. On `P`, `g` is the strong generator applied to `f` (`HasGen`) when
`(K h f - f) / h → g` uniformly on `P` as `h ↓ 0`; `f` lies in the generator's domain (`InDom`)
when it and such a `g` are bounded measurable reads, and `gen F f` is then that generator image.
A read in the domain moves continuously under the flow (`InDom.continuity`). For a law carried by
`P`, the read `r ↦ ∫ K r f dν` has right derivative `∫ K r (gen f) dν` everywhere
(`flow_hasDerivWithinAt`), and derivative there at every positive duration once `gen f` lies in
the domain too (`flow_hasDerivAt`): the semigroup derivative. -/

namespace MindFormal.A784CutWellPosed.Spacing
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology A764RetentionMonotone A775KilledProbe
open scoped NNReal

variable {X : Type*} [MeasurableSpace X]

/-- A complete transition family on the physical set `P`. -/
structure Flow (P : Set X) where
  measurableSet : MeasurableSet P
  K : ℝ≥0 → Kernel X X
  markov : ∀ t, IsMarkovKernel (K t)
  stays : ∀ t, ∀ x ∈ P, K t x Pᶜ = 0
  zero : ∀ x ∈ P, K 0 x = Measure.dirac x
  semigroup : ∀ s t, ∀ x ∈ P, K (s + t) x = K t ∘ₘ K s x

variable {P : Set X}

instance Flow.instMarkov (F : Flow P) (t : ℝ≥0) : IsMarkovKernel (F.K t) := F.markov t

/-- A probability law carried by the physical set. -/
def OnP (P : Set X) (ν : Measure X) : Prop := IsProbabilityMeasure ν ∧ ν Pᶜ = 0

theorem OnP.ae {ν : Measure X} (h : OnP P ν) : ∀ᵐ x ∂ν, x ∈ P :=
  measure_eq_zero_iff_ae_notMem.mp h.2 |>.mono fun _ hx ↦ not_not.mp hx

theorem abs_integral_le_of_onP {ν : Measure X} (hν : OnP P ν) {f : X → ℝ} {C : ℝ}
    (hf : ∀ x ∈ P, |f x| ≤ C) : |∫ x, f x ∂ν| ≤ C := by
  have := hν.1
  have h := norm_integral_le_of_norm_le_const (μ := ν) (f := f) (C := C)
    (hν.ae.mono fun x hx ↦ by simpa only [Real.norm_eq_abs] using hf x hx)
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h

theorem Flow.onP (F : Flow P) (t : ℝ≥0) {x : X} (hx : x ∈ P) : OnP P (F.K t x) :=
  ⟨inferInstance, F.stays t x hx⟩

theorem Flow.abs_act_le (F : Flow P) (t : ℝ≥0) {f : X → ℝ} {C : ℝ} (hf : ∀ y ∈ P, |f y| ≤ C)
    {x : X} (hx : x ∈ P) : |act (F.K t) f x| ≤ C :=
  abs_integral_le_of_onP (F.onP t hx) hf

theorem Flow.act_congr (F : Flow P) (t : ℝ≥0) {f g : X → ℝ} (h : ∀ y ∈ P, f y = g y)
    {x : X} (hx : x ∈ P) : act (F.K t) f x = act (F.K t) g x :=
  integral_congr_ae ((F.onP t hx).ae.mono fun y hy ↦ h y hy)

theorem Flow.act_zero (F : Flow P) {f : X → ℝ} (hf : Measurable f) {x : X} (hx : x ∈ P) :
    act (F.K 0) f x = f x := by
  rw [act, F.zero x hx, integral_dirac' _ _ hf.stronglyMeasurable]

theorem Flow.act_add (F : Flow P) (s t : ℝ≥0) {f : X → ℝ} (hf : BoundedRead f) {x : X}
    (hx : x ∈ P) : act (F.K (s + t)) f x = act (F.K s) (act (F.K t) f) x := by
  have := (F.onP s hx).1
  rw [act, F.semigroup s t x hx, integral_comp_eq hf]
  rfl

theorem Flow.comp_onP (F : Flow P) (t : ℝ≥0) {ν : Measure X} (hν : OnP P ν) :
    OnP P (F.K t ∘ₘ ν) := by
  have := hν.1
  refine ⟨inferInstance, ?_⟩
  rw [Measure.bind_apply F.measurableSet.compl (F.K t).aemeasurable]
  rw [lintegral_congr_ae (hν.ae.mono fun x hx ↦ F.stays t x hx)]
  exact lintegral_zero

theorem Flow.integral_act (F : Flow P) (t : ℝ≥0) {ν : Measure X} (hν : OnP P ν) {f : X → ℝ}
    (hf : BoundedRead f) : ∫ x, act (F.K t) f x ∂ν = ∫ x, f x ∂(F.K t ∘ₘ ν) := by
  have := hν.1
  exact (integral_comp_eq hf).symm

/-- `g` is the strong generator applied to `f`, on the physical states. -/
def HasGen (F : Flow P) (f g : X → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ≥0, 0 < h → (h : ℝ) < δ → ∀ x ∈ P,
    |act (F.K h) f x - f x - h * g x| ≤ ε * h

/-- `f` lies in the domain of the flow's strong generator. -/
def InDom (F : Flow P) (f : X → ℝ) : Prop :=
  BoundedRead f ∧ ∃ g, BoundedRead g ∧ HasGen F f g

open Classical in
/-- The strong generator applied to a read of its domain. -/
def gen (F : Flow P) (f : X → ℝ) : X → ℝ :=
  if h : ∃ g, BoundedRead g ∧ HasGen F f g then h.choose else 0

theorem InDom.gen_spec {F : Flow P} {f : X → ℝ} (hf : InDom F f) :
    BoundedRead (gen F f) ∧ HasGen F f (gen F f) := by
  have h := hf.2
  simp only [gen, h, dite_true]
  exact h.choose_spec

/-- A read of the domain moves continuously under the flow, uniformly on the physical states. -/
theorem InDom.continuity {F : Flow P} {f : X → ℝ} (hf : InDom F f) :
    ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ≥0, (h : ℝ) < δ → ∀ x ∈ P, |act (F.K h) f x - f x| ≤ ε := by
  intro ε hε
  obtain ⟨hg, hgen⟩ := hf.gen_spec
  obtain ⟨C, hC⟩ := hg.2
  obtain ⟨δ₁, hδ₁, h₁⟩ := hgen 1 one_pos
  refine ⟨min δ₁ (ε / (|C| + 1)), lt_min hδ₁ (by positivity), fun h hh x hx ↦ ?_⟩
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ h) with h0 | hpos
  · subst h0
    rw [F.act_zero hf.1.1 hx, sub_self, abs_zero]
    exact hε.le
  have hb := h₁ h hpos (hh.trans_le (min_le_left _ _)) x hx
  have hh' : (h : ℝ) * (|C| + 1) ≤ ε := by
    have := hh.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this
    exact this.le
  calc |act (F.K h) f x - f x|
      = |(act (F.K h) f x - f x - h * gen F f x) + h * gen F f x| := by ring_nf
    _ ≤ |act (F.K h) f x - f x - h * gen F f x| + |h * gen F f x| := abs_add_le _ _
    _ ≤ 1 * h + h * |C| := by
        gcongr
        rw [abs_mul, abs_of_nonneg h.coe_nonneg]
        exact mul_le_mul_of_nonneg_left ((hC x).trans (le_abs_self C)) h.coe_nonneg
    _ = h * (|C| + 1) := by ring
    _ ≤ ε := hh'

theorem hasDerivWithinAt_of_bound {φ : ℝ → ℝ} {s D : ℝ}
    (h : ∀ c > 0, ∃ δ > 0, ∀ x, s ≤ x → x - s < δ → |φ x - φ s - (x - s) * D| ≤ c * (x - s)) :
    HasDerivWithinAt φ D (Ici s) s := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hb⟩ := h c hc
  have h1 : ∀ᶠ x in 𝓝[Ici s] s, x ∈ Ici s := self_mem_nhdsWithin
  have h2 : ∀ᶠ x in 𝓝[Ici s] s, x - s < δ := nhdsWithin_le_nhds
    ((continuous_id.sub continuous_const).tendsto' s 0 (sub_self s) |>.eventually
      (gt_mem_nhds hδ))
  have hn := h1.and h2
  filter_upwards [hn] with x ⟨hx, hxδ⟩
  have hx' : 0 ≤ x - s := sub_nonneg.mpr hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_of_nonneg hx']
  exact hb x hx hxδ

theorem hasDerivAt_of_bound {φ : ℝ → ℝ} {s D : ℝ}
    (h : ∀ c > 0, ∃ δ > 0, ∀ x, |x - s| < δ → |φ x - φ s - (x - s) * D| ≤ c * |x - s|) :
    HasDerivAt φ D s := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hb⟩ := h c hc
  have hn : ∀ᶠ x in 𝓝 s, |x - s| < δ := by
    filter_upwards [Metric.ball_mem_nhds s hδ] with x hx
    simpa [Metric.mem_ball, Real.dist_eq] using hx
  filter_upwards [hn] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
  exact hb x hx

/-- An increment of the flow's read, through the semigroup law on the physical states. -/
theorem flow_increment (F : Flow P) {f g : X → ℝ} (hf : BoundedRead f) (hg : BoundedRead g)
    {ν : Measure X} (hν : OnP P ν) {a e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) :
    ∫ y, act (F.K (a + e).toNNReal) f y ∂ν - ∫ y, act (F.K a.toNNReal) f y ∂ν -
      e * ∫ y, act (F.K a.toNNReal) g y ∂ν =
      ∫ y, act (F.K a.toNNReal) (fun z ↦ act (F.K e.toNNReal) f z - f z - e * g z) y ∂ν := by
  have := hν.1
  have hsplit : (a + e).toNNReal = a.toNNReal + e.toNNReal := Real.toNNReal_add ha he
  have h1 : ∀ y ∈ P, act (F.K (a + e).toNNReal) f y =
      act (F.K a.toNNReal) (act (F.K e.toNNReal) f) y :=
    fun y hy ↦ by rw [hsplit]; exact F.act_add _ _ hf hy
  rw [integral_congr_ae (hν.ae.mono fun y hy ↦ h1 y hy), ← integral_const_mul,
    ← integral_sub (hf.act.act.integrable _) (hf.act.integrable _),
    ← integral_sub ((hf.act.act.sub hf.act).integrable _) ((hg.act.const_mul e).integrable _)]
  refine integral_congr_ae (hν.ae.mono fun y _ ↦ ?_)
  have hb : BoundedRead fun z ↦ act (F.K e.toNNReal) f z - f z := hf.act.sub hf
  change ∫ z, act (F.K e.toNNReal) f z ∂(F.K a.toNNReal y) - ∫ z, f z ∂(F.K a.toNNReal y) -
      e * ∫ z, g z ∂(F.K a.toNNReal y) =
    ∫ z, (act (F.K e.toNNReal) f z - f z - e * g z) ∂(F.K a.toNNReal y)
  rw [integral_sub (hb.integrable _) ((hg.const_mul e).integrable _),
    integral_sub (hf.act.integrable _) (hf.integrable _), integral_const_mul]

/-- **The semigroup derivative, from the right.** For a law carried by the physical states and a
read of the generator's domain, `r ↦ ∫ K r f dν` has right derivative `∫ K r (gen f) dν`. -/
theorem flow_hasDerivWithinAt (F : Flow P) {f : X → ℝ} (hf : InDom F f) {ν : Measure X}
    (hν : OnP P ν) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun r : ℝ ↦ ∫ x, act (F.K r.toNNReal) f x ∂ν)
      (∫ x, act (F.K s.toNNReal) (gen F f) x ∂ν) (Ici s) s := by
  obtain ⟨hg, hgen⟩ := hf.gen_spec
  refine hasDerivWithinAt_of_bound fun c hc ↦ ?_
  obtain ⟨δ, hδ, h⟩ := hgen c hc
  refine ⟨δ, hδ, fun x hx hxδ ↦ ?_⟩
  have he0 : 0 ≤ x - s := sub_nonneg.mpr hx
  rcases eq_or_lt_of_le he0 with h0 | hpos
  · rw [← h0, mul_zero, zero_mul, sub_zero, show x = s by linarith, sub_self, abs_zero]
  have hid := flow_increment F hf.1 hg hν hs he0
  rw [add_sub_cancel] at hid
  rw [hid]
  have he' : (((x - s).toNNReal : ℝ≥0) : ℝ) = x - s := Real.coe_toNNReal _ he0
  refine abs_integral_le_of_onP hν fun y hy ↦ F.abs_act_le _ (fun z hz ↦ ?_) hy
  have := h (x - s).toNNReal (Real.toNNReal_pos.mpr hpos) (by rw [he']; exact hxδ) z hz
  rwa [he'] at this

/-- **The semigroup derivative.** At a positive duration, when the generator image lies in the
domain too, `r ↦ ∫ K r f dν` has derivative `∫ K r (gen f) dν`. -/
theorem flow_hasDerivAt (F : Flow P) {f : X → ℝ} (hf : InDom F f) (hgf : InDom F (gen F f))
    {ν : Measure X} (hν : OnP P ν) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r : ℝ ↦ ∫ x, act (F.K r.toNNReal) f x ∂ν)
      (∫ x, act (F.K s.toNNReal) (gen F f) x ∂ν) s := by
  obtain ⟨hg, hgen⟩ := hf.gen_spec
  have := hν.1
  refine hasDerivAt_of_bound fun c hc ↦ ?_
  obtain ⟨δ₁, hδ₁, h₁⟩ := hgen (c / 2) (half_pos hc)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hgf.continuity (c / 2) (half_pos hc)
  refine ⟨min δ₁ (min δ₂ s), lt_min hδ₁ (lt_min hδ₂ hs), fun x hx ↦ ?_⟩
  have hx1 : |x - s| < δ₁ := hx.trans_le (min_le_left _ _)
  have hx2 : |x - s| < δ₂ := hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hx3 : |x - s| < s := hx.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  rcases le_or_gt s x with hsx | hxs
  · have he0 : 0 ≤ x - s := sub_nonneg.mpr hsx
    rw [abs_of_nonneg he0] at hx1 ⊢
    rcases eq_or_lt_of_le he0 with h0 | hpos
    · rw [← h0, mul_zero, zero_mul, sub_zero, show x = s by linarith, sub_self, abs_zero]
    have hid := flow_increment F hf.1 hg hν hs.le he0
    rw [add_sub_cancel] at hid
    rw [hid]
    have he' : (((x - s).toNNReal : ℝ≥0) : ℝ) = x - s := Real.coe_toNNReal _ he0
    have hb : |∫ y, act (F.K s.toNNReal)
        (fun z ↦ act (F.K (x - s).toNNReal) f z - f z - (x - s) * gen F f z) y ∂ν| ≤
        c / 2 * (x - s) := by
      refine abs_integral_le_of_onP hν fun y hy ↦ F.abs_act_le _ (fun z hz ↦ ?_) hy
      have := h₁ (x - s).toNNReal (Real.toNNReal_pos.mpr hpos) (by rw [he']; exact hx1) z hz
      rwa [he'] at this
    linarith [mul_pos hc hpos]
  · set e := s - x with hedef
    have he : 0 < e := sub_pos.mpr hxs
    have habs : |x - s| = e := by rw [abs_of_neg (by linarith), hedef]; ring
    rw [habs] at hx1 hx2 hx3 ⊢
    have hx0 : 0 ≤ x := by linarith
    have hid := flow_increment F hf.1 hg hν hx0 he.le
    rw [show x + e = s by rw [hedef]; ring] at hid
    have he' : ((e.toNNReal : ℝ≥0) : ℝ) = e := Real.coe_toNNReal _ he.le
    have hA : |∫ y, act (F.K x.toNNReal)
        (fun z ↦ act (F.K e.toNNReal) f z - f z - e * gen F f z) y ∂ν| ≤ c / 2 * e := by
      refine abs_integral_le_of_onP hν fun y hy ↦ F.abs_act_le _ (fun z hz ↦ ?_) hy
      have := h₁ e.toNNReal (Real.toNNReal_pos.mpr he) (by rw [he']; exact hx1) z hz
      rwa [he'] at this
    have hB : |∫ y, act (F.K s.toNNReal) (gen F f) y ∂ν -
        ∫ y, act (F.K x.toNNReal) (gen F f) y ∂ν| ≤ c / 2 := by
      have hsplit : s.toNNReal = x.toNNReal + e.toNNReal := by
        rw [← Real.toNNReal_add hx0 he.le, show x + e = s by rw [hedef]; ring]
      have h1 : ∀ y ∈ P, act (F.K s.toNNReal) (gen F f) y =
          act (F.K x.toNNReal) (act (F.K e.toNNReal) (gen F f)) y :=
        fun y hy ↦ by rw [hsplit]; exact F.act_add _ _ hg hy
      rw [integral_congr_ae (hν.ae.mono fun y hy ↦ h1 y hy),
        ← integral_sub (hg.act.act.integrable _) (hg.act.integrable _)]
      refine abs_integral_le_of_onP hν fun y hy ↦ ?_
      have hsub : act (F.K x.toNNReal) (act (F.K e.toNNReal) (gen F f)) y -
          act (F.K x.toNNReal) (gen F f) y =
          act (F.K x.toNNReal) (fun z ↦ act (F.K e.toNNReal) (gen F f) z - gen F f z) y := by
        change ∫ z, act (F.K e.toNNReal) (gen F f) z ∂(F.K x.toNNReal y) -
            ∫ z, gen F f z ∂(F.K x.toNNReal y) =
          ∫ z, (act (F.K e.toNNReal) (gen F f) z - gen F f z) ∂(F.K x.toNNReal y)
        rw [integral_sub (hg.act.integrable _) (hg.integrable _)]
      rw [hsub]
      exact F.abs_act_le _ (fun z hz ↦ h₂ e.toNNReal (by rw [he']; exact hx2) z hz) hy
    have hkey : ∫ y, act (F.K x.toNNReal) f y ∂ν - ∫ y, act (F.K s.toNNReal) f y ∂ν -
        (x - s) * ∫ y, act (F.K s.toNNReal) (gen F f) y ∂ν =
        -(∫ y, act (F.K s.toNNReal) f y ∂ν - ∫ y, act (F.K x.toNNReal) f y ∂ν -
          e * ∫ y, act (F.K x.toNNReal) (gen F f) y ∂ν) +
          e * (∫ y, act (F.K s.toNNReal) (gen F f) y ∂ν -
            ∫ y, act (F.K x.toNNReal) (gen F f) y ∂ν) := by
      rw [hedef]; ring
    rw [hkey, hid]
    calc _ ≤ |-(∫ y, act (F.K x.toNNReal)
          (fun z ↦ act (F.K e.toNNReal) f z - f z - e * gen F f z) y ∂ν)| +
          |e * (∫ y, act (F.K s.toNNReal) (gen F f) y ∂ν -
            ∫ y, act (F.K x.toNNReal) (gen F f) y ∂ν)| := abs_add_le _ _
      _ ≤ c / 2 * e + e * (c / 2) := by
          rw [abs_neg, abs_mul, abs_of_pos he]
          gcongr
      _ = c * e := by ring

/-- The two-sided semigroup derivative, with its error bound uniform over laws carried by the
physical states. -/
theorem flow_bound (F : Flow P) {f : X → ℝ} (hf : InDom F f) (hgf : InDom F (gen F f))
    {s : ℝ} (hs : 0 < s) : ∀ c > 0, ∃ δ > 0, ∀ ν : Measure X, OnP P ν → ∀ x, |x - s| < δ →
      |∫ y, act (F.K x.toNNReal) f y ∂ν - ∫ y, act (F.K s.toNNReal) f y ∂ν -
        (x - s) * ∫ y, act (F.K s.toNNReal) (gen F f) y ∂ν| ≤ c * |x - s| := by
  obtain ⟨hg, hgen⟩ := hf.gen_spec
  intro c hc
  obtain ⟨δ₁, hδ₁, h₁⟩ := hgen (c / 2) (half_pos hc)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hgf.continuity (c / 2) (half_pos hc)
  refine ⟨min δ₁ (min δ₂ s), lt_min hδ₁ (lt_min hδ₂ hs), fun ν hν x hx ↦ ?_⟩
  have := hν.1
  have hx1 : |x - s| < δ₁ := hx.trans_le (min_le_left _ _)
  have hx2 : |x - s| < δ₂ := hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hx3 : |x - s| < s := hx.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  rcases le_or_gt s x with hsx | hxs
  · have he0 : 0 ≤ x - s := sub_nonneg.mpr hsx
    rw [abs_of_nonneg he0] at hx1 ⊢
    rcases eq_or_lt_of_le he0 with h0 | hpos
    · rw [← h0, mul_zero, zero_mul, sub_zero, show x = s by linarith, sub_self, abs_zero]
    have hid := flow_increment F hf.1 hg hν hs.le he0
    rw [add_sub_cancel] at hid
    rw [hid]
    have he' : (((x - s).toNNReal : ℝ≥0) : ℝ) = x - s := Real.coe_toNNReal _ he0
    have hb : |∫ y, act (F.K s.toNNReal)
        (fun z ↦ act (F.K (x - s).toNNReal) f z - f z - (x - s) * gen F f z) y ∂ν| ≤
        c / 2 * (x - s) := by
      refine abs_integral_le_of_onP hν fun y hy ↦ F.abs_act_le _ (fun z hz ↦ ?_) hy
      have := h₁ (x - s).toNNReal (Real.toNNReal_pos.mpr hpos) (by rw [he']; exact hx1) z hz
      rwa [he'] at this
    linarith [mul_pos hc hpos]
  · set e := s - x with hedef
    have he : 0 < e := sub_pos.mpr hxs
    have habs : |x - s| = e := by rw [abs_of_neg (by linarith), hedef]; ring
    rw [habs] at hx1 hx2 hx3 ⊢
    have hx0 : 0 ≤ x := by linarith
    have hid := flow_increment F hf.1 hg hν hx0 he.le
    rw [show x + e = s by rw [hedef]; ring] at hid
    have he' : ((e.toNNReal : ℝ≥0) : ℝ) = e := Real.coe_toNNReal _ he.le
    have hA : |∫ y, act (F.K x.toNNReal)
        (fun z ↦ act (F.K e.toNNReal) f z - f z - e * gen F f z) y ∂ν| ≤ c / 2 * e := by
      refine abs_integral_le_of_onP hν fun y hy ↦ F.abs_act_le _ (fun z hz ↦ ?_) hy
      have := h₁ e.toNNReal (Real.toNNReal_pos.mpr he) (by rw [he']; exact hx1) z hz
      rwa [he'] at this
    have hB : |∫ y, act (F.K s.toNNReal) (gen F f) y ∂ν -
        ∫ y, act (F.K x.toNNReal) (gen F f) y ∂ν| ≤ c / 2 := by
      have hsplit : s.toNNReal = x.toNNReal + e.toNNReal := by
        rw [← Real.toNNReal_add hx0 he.le, show x + e = s by rw [hedef]; ring]
      have h1 : ∀ y ∈ P, act (F.K s.toNNReal) (gen F f) y =
          act (F.K x.toNNReal) (act (F.K e.toNNReal) (gen F f)) y :=
        fun y hy ↦ by rw [hsplit]; exact F.act_add _ _ hg hy
      rw [integral_congr_ae (hν.ae.mono fun y hy ↦ h1 y hy),
        ← integral_sub (hg.act.act.integrable _) (hg.act.integrable _)]
      refine abs_integral_le_of_onP hν fun y hy ↦ ?_
      have hsub : act (F.K x.toNNReal) (act (F.K e.toNNReal) (gen F f)) y -
          act (F.K x.toNNReal) (gen F f) y =
          act (F.K x.toNNReal) (fun z ↦ act (F.K e.toNNReal) (gen F f) z - gen F f z) y := by
        change ∫ z, act (F.K e.toNNReal) (gen F f) z ∂(F.K x.toNNReal y) -
            ∫ z, gen F f z ∂(F.K x.toNNReal y) =
          ∫ z, (act (F.K e.toNNReal) (gen F f) z - gen F f z) ∂(F.K x.toNNReal y)
        rw [integral_sub (hg.act.integrable _) (hg.integrable _)]
      rw [hsub]
      exact F.abs_act_le _ (fun z hz ↦ h₂ e.toNNReal (by rw [he']; exact hx2) z hz) hy
    have hkey : ∫ y, act (F.K x.toNNReal) f y ∂ν - ∫ y, act (F.K s.toNNReal) f y ∂ν -
        (x - s) * ∫ y, act (F.K s.toNNReal) (gen F f) y ∂ν =
        -(∫ y, act (F.K s.toNNReal) f y ∂ν - ∫ y, act (F.K x.toNNReal) f y ∂ν -
          e * ∫ y, act (F.K x.toNNReal) (gen F f) y ∂ν) +
          e * (∫ y, act (F.K s.toNNReal) (gen F f) y ∂ν -
            ∫ y, act (F.K x.toNNReal) (gen F f) y ∂ν) := by
      rw [hedef]; ring
    rw [hkey, hid]
    calc _ ≤ |-(∫ y, act (F.K x.toNNReal)
          (fun z ↦ act (F.K e.toNNReal) f z - f z - e * gen F f z) y ∂ν)| +
          |e * (∫ y, act (F.K s.toNNReal) (gen F f) y ∂ν -
            ∫ y, act (F.K x.toNNReal) (gen F f) y ∂ν)| := abs_add_le _ _
      _ ≤ c / 2 * e + e * (c / 2) := by
          rw [abs_neg, abs_mul, abs_of_pos he]
          gcongr
      _ = c * e := by ring

/-- A read of the domain moves continuously under the flow, uniformly over laws carried by the
physical states. -/
theorem flow_shift (F : Flow P) {f : X → ℝ} (hf : InDom F f) :
    ∀ ε > 0, ∃ δ > 0, ∀ ν : Measure X, OnP P ν → ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |x - y| < δ →
      |∫ z, act (F.K x.toNNReal) f z ∂ν - ∫ z, act (F.K y.toNNReal) f z ∂ν| ≤ ε := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hf.continuity ε hε
  refine ⟨δ, hδ, fun ν hν x y hx hy hxy ↦ ?_⟩
  have := hν.1
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b - a < δ →
      |∫ z, act (F.K b.toNNReal) f z ∂ν - ∫ z, act (F.K a.toNNReal) f z ∂ν| ≤ ε := by
    intro a b ha hab hba
    have he : 0 ≤ b - a := sub_nonneg.mpr hab
    have hsplit : b.toNNReal = a.toNNReal + (b - a).toNNReal := by
      rw [← Real.toNNReal_add ha he]; ring_nf
    have he' : (((b - a).toNNReal : ℝ≥0) : ℝ) = b - a := Real.coe_toNNReal _ he
    have h1 : ∀ z ∈ P, act (F.K b.toNNReal) f z =
        act (F.K a.toNNReal) (act (F.K (b - a).toNNReal) f) z :=
      fun z hz ↦ by rw [hsplit]; exact F.act_add _ _ hf.1 hz
    rw [integral_congr_ae (hν.ae.mono fun z hz ↦ h1 z hz),
      ← integral_sub (hf.1.act.act.integrable _) (hf.1.act.integrable _)]
    refine abs_integral_le_of_onP hν fun z hz ↦ ?_
    have hsub : act (F.K a.toNNReal) (act (F.K (b - a).toNNReal) f) z -
        act (F.K a.toNNReal) f z =
        act (F.K a.toNNReal) (fun w ↦ act (F.K (b - a).toNNReal) f w - f w) z := by
      change ∫ w, act (F.K (b - a).toNNReal) f w ∂(F.K a.toNNReal z) -
          ∫ w, f w ∂(F.K a.toNNReal z) =
        ∫ w, (act (F.K (b - a).toNNReal) f w - f w) ∂(F.K a.toNNReal z)
      rw [integral_sub (hf.1.act.integrable _) (hf.1.integrable _)]
    rw [hsub]
    exact F.abs_act_le _ (fun w hw ↦ h (b - a).toNNReal (by rw [he']; exact hba) w hw) hz
  rcases le_total y x with hyx | hxy'
  · exact key y x hy hyx (by rw [abs_of_nonneg (sub_nonneg.mpr hyx)] at hxy; exact hxy)
  · rw [abs_sub_comm]
    exact key x y hx hxy' (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy')] at hxy
                              exact hxy)

end
end MindFormal.A784CutWellPosed.Spacing
