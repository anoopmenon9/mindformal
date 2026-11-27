import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
import TauCeti.Analysis.CompletelyMonotone.FiniteDifference.Laplace
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
set_option linter.style.header false

/-! The delayed observable of a delay semigroup, and its complete-monotonicity tests.

A delay semigroup acts on the laws of complete information: one Markov delay
continuation `K e` for every delay `e` carries the law after delay `d` to the law
after `d + e`. A bounded measurable probe read `H` of complete information then has
the delayed observable `F(d) = ∫ H d(law d)`.

* Finite differences: every mixed forward difference of `F` is the same law
  integrated against `(K_{e₁} - 1) ⋯ (K_{eₙ} - 1) H` (`fwdDiffList_read`).
* Generator powers: if `H₀ = H, H₁, H₂, …` are bounded reads with `Hⱼ₊₁` the
  strong (supremum-norm) delay generator applied to `Hⱼ`, then `F` is smooth on
  positive delays with `F⁽ʲ⁾(d) = ∫ Hⱼ d(law d)` and continuous on `[0, ∞)`
  (`chain_iteratedDeriv`, `chain_contDiffOn`, `chain_continuousOn`).
* Hence `F` is a positive exponential mixture, with a unique finite representing
  measure, exactly when `(-1)ʲ ∫ Hⱼ d(law d) ≥ 0` for every `j` and positive delay
  (`chain_mixture_iff`), and, without any generator, exactly when every mixed
  difference of the continuation alternates and `F` is continuous at zero
  (`orbit_mixture_iff_differences`).

No monotonicity, spectral weight or mixture is assumed: the conditions are the
semigroup's own. -/

namespace MindFormal.A764RetentionMonotone
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ContDiff

variable {X : Type*} [MeasurableSpace X]

/-- A delay continuation `κ` applied to a read `f` of complete information. -/
def act (κ : Kernel X X) (f : X → ℝ) (x : X) : ℝ := ∫ y, f y ∂(κ x)

/-- A bounded measurable read of complete information. -/
def BoundedRead (f : X → ℝ) : Prop := Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C

theorem BoundedRead.integrable {f : X → ℝ} (hf : BoundedRead f) (μ : Measure X)
    [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨C, hC⟩ := hf.2
  exact Integrable.of_bound hf.1.aestronglyMeasurable C (.of_forall fun x ↦ by
    simpa only [Real.norm_eq_abs] using hC x)

theorem abs_integral_le {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ} {C : ℝ}
    (h : ∀ x, |f x| ≤ C) : |∫ x, f x ∂μ| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C)
    (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using h x)
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using this

theorem BoundedRead.act {κ : Kernel X X} [IsMarkovKernel κ] {f : X → ℝ} (hf : BoundedRead f) :
    BoundedRead (act κ f) := by
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨(hf.1.stronglyMeasurable.integral_kernel (κ := κ)).measurable, C,
    fun x ↦ abs_integral_le hC⟩

theorem BoundedRead.sub {f g : X → ℝ} (hf : BoundedRead f) (hg : BoundedRead g) :
    BoundedRead (fun x ↦ f x - g x) := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  exact ⟨hf.1.sub hg.1, C + D, fun x ↦ (abs_sub _ _).trans (add_le_add (hC x) (hD x))⟩

theorem BoundedRead.const_mul {f : X → ℝ} (hf : BoundedRead f) (c : ℝ) :
    BoundedRead (fun x ↦ c * f x) := by
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨hf.1.const_mul c, |c| * C, fun x ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)⟩

theorem integral_comp_eq {κ : Kernel X X} [IsMarkovKernel κ] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : BoundedRead f) :
    ∫ x, f x ∂(κ ∘ₘ μ) = ∫ x, act κ f x ∂μ := by
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp]
  · rfl
  · rw [← Measure.comp_eq_comp_const_apply]
    exact hf.integrable _

/-- An actual delay semigroup acting on the actual laws of complete information:
one Markov delay continuation `K e` for every delay `e`, carrying the law after
delay `d` to the law after delay `d + e`. This is implied by the operator
semigroup `μ₀ K_ℋ K_delay(d + e) = μ₀ K_ℋ K_delay(d) K_delay(e)` and is the only
part of it the delayed observable uses. -/
structure DelayOrbit (X : Type*) [MeasurableSpace X] where
  K : ℝ≥0 → Kernel X X
  markov : ∀ e, IsMarkovKernel (K e)
  law : ℝ≥0 → Measure X
  probability : ∀ d, IsProbabilityMeasure (law d)
  orbit : ∀ d e, law (d + e) = K e ∘ₘ law d

namespace DelayOrbit
variable (O : DelayOrbit X)

instance (e : ℝ≥0) : IsMarkovKernel (O.K e) := O.markov e
instance (d : ℝ≥0) : IsProbabilityMeasure (O.law d) := O.probability d

/-- The delayed observable `d ↦ ∫ f d(law d)` (delays below zero read the entering law). -/
def read (f : X → ℝ) (d : ℝ) : ℝ := ∫ x, f x ∂(O.law d.toNNReal)

theorem read_add {f : X → ℝ} (hf : BoundedRead f) {s e : ℝ} (hs : 0 ≤ s) (he : 0 ≤ e) :
    O.read f (s + e) = O.read (act (O.K e.toNNReal) f) s := by
  simp only [read]
  rw [Real.toNNReal_add hs he, O.orbit, integral_comp_eq hf]

theorem read_sub {f g : X → ℝ} (hf : BoundedRead f) (hg : BoundedRead g) (d : ℝ) :
    O.read (fun x ↦ f x - g x) d = O.read f d - O.read g d :=
  integral_sub (hf.integrable _) (hg.integrable _)

/-! ## Finite differences -/

/-- The mixed finite difference of the delay continuation:
`diffRead K [e₁, …, eₙ] f = (K_{e₁} - 1) ⋯ (K_{eₙ} - 1) f`. -/
def diffRead (K : ℝ≥0 → Kernel X X) (l : List ℝ) (f : X → ℝ) : X → ℝ :=
  l.foldr (fun e g x ↦ act (K e.toNNReal) g x - g x) f

@[simp] theorem diffRead_nil (K : ℝ≥0 → Kernel X X) (f : X → ℝ) : diffRead K [] f = f := rfl

@[simp] theorem diffRead_cons (K : ℝ≥0 → Kernel X X) (e : ℝ) (l : List ℝ) (f : X → ℝ) :
    diffRead K (e :: l) f = fun x ↦ act (K e.toNNReal) (diffRead K l f) x - diffRead K l f x :=
  rfl

theorem diffRead_bounded {f : X → ℝ} (hf : BoundedRead f) (l : List ℝ) :
    BoundedRead (diffRead O.K l f) := by
  induction l with
  | nil => exact hf
  | cons e l ih => exact ih.act.sub ih

/-- Every mixed forward difference of the delayed observable, with nonnegative
steps from a nonnegative delay, is the law at that delay integrated against the
mixed difference of the continuation. -/
theorem fwdDiffList_read {f : X → ℝ} (hf : BoundedRead f) (l : List ℝ)
    (hl : ∀ h ∈ l, 0 ≤ h) {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.fwdDiffList l (O.read f) t = O.read (diffRead O.K l f) t := by
  induction l generalizing t with
  | nil => rfl
  | cons e l ih =>
    have he : 0 ≤ e := hl e (List.mem_cons_self ..)
    have hl' : ∀ h ∈ l, 0 ≤ h := fun h hh ↦ hl h (List.mem_cons_of_mem _ hh)
    have hb := O.diffRead_bounded hf l
    rw [TauCeti.fwdDiffList_cons, fwdDiff, ih hl' (add_nonneg ht he), ih hl' ht,
      O.read_add hb ht he, diffRead_cons, O.read_sub hb.act hb]

/-- **Without differentiability.** The delayed observable is a positive
exponential mixture, with a unique finite representing measure, exactly when
every mixed difference of the delay continuation alternates in sign on the actual
laws and the observable is continuous at zero (12.4's finite-difference test, read
through the semigroup). -/
theorem orbit_mixture_iff_differences {f : X → ℝ} (hf : BoundedRead f) :
    (∃! ρ : Measure ℝ≥0, IsFiniteMeasure ρ ∧
        ∀ d : ℝ, 0 ≤ d → O.read f d = ∫ z, Real.exp (-(d * (z : ℝ))) ∂ρ) ↔
      (∀ l : List ℝ, (∀ h ∈ l, 0 ≤ h) → ∀ t : ℝ, 0 ≤ t →
        0 ≤ (-1) ^ l.length * O.read (diffRead O.K l f) t) ∧
      ContinuousWithinAt (O.read f) (Ici 0) 0 := by
  have h := TauCeti.hausdorff_bernstein_widder_difference_existsUnique (O.read f)
  simp only [TauCeti.RepresentsLaplace, TauCeti.laplaceTransform] at h
  rw [← h, TauCeti.isDifferenceCompletelyMonotone_iff]
  refine and_congr_left' (forall_congr' fun l ↦ forall_congr' fun hl ↦ forall_congr' fun t ↦
    forall_congr' fun ht ↦ ?_)
  rw [O.fwdDiffList_read hf l hl ht]

/-! ## The strong delay generator -/

/-- `g` is the strong delay generator applied to `f`: `(K_e f - f)/e → g`
uniformly in the complete information as `e ↓ 0`. -/
def HasGenerator (K : ℝ≥0 → Kernel X X) (f g : X → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ e : ℝ≥0, 0 < e → (e : ℝ) < δ → ∀ x,
    |act (K e) f x - f x - e * g x| ≤ ε * e

/-- The generator domains of every order: `H 0` is the probe read, every `H j` a
bounded measurable read, and `H (j + 1)` the strong generator applied to `H j`. -/
structure GeneratorChain (H : ℕ → X → ℝ) : Prop where
  bounded : ∀ j, BoundedRead (H j)
  generator : ∀ j, HasGenerator O.K (H j) (H (j + 1))

variable {O}

theorem read_const_mul {f : X → ℝ} (c : ℝ) (d : ℝ) :
    O.read (fun x ↦ c * f x) d = c * O.read f d :=
  integral_const_mul c _

theorem abs_read_le {f : X → ℝ} {C : ℝ} (h : ∀ x, |f x| ≤ C) (d : ℝ) : |O.read f d| ≤ C :=
  abs_integral_le h

/-- One generator step on the delayed observable: the increment after a small
positive delay `e` is `e` times the next read, up to `ε e`. -/
theorem generator_step {f g : X → ℝ} (hf : BoundedRead f) (hfg : HasGenerator O.K f g)
    (hg : BoundedRead g) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s e : ℝ, 0 ≤ s → 0 < e → e < δ →
      |O.read f (s + e) - O.read f s - e * O.read g s| ≤ ε * e := by
  obtain ⟨δ, hδ, h⟩ := hfg ε hε
  refine ⟨δ, hδ, fun s e hs he heδ ↦ ?_⟩
  have he' : ((e.toNNReal : ℝ≥0) : ℝ) = e := Real.coe_toNNReal e he.le
  have hpos : 0 < e.toNNReal := Real.toNNReal_pos.mpr he
  have h1 := hf.act (κ := O.K e.toNNReal)
  have hid : O.read f (s + e) - O.read f s - e * O.read g s =
      O.read (fun x ↦ (act (O.K e.toNNReal) f x - f x) - e * g x) s := by
    rw [O.read_sub (h1.sub hf) (hg.const_mul e), O.read_sub h1 hf, read_const_mul,
      O.read_add hf hs he.le]
  rw [hid]
  refine abs_read_le (fun x ↦ ?_) s
  have := h e.toNNReal hpos (by rw [he']; exact heδ) x
  rwa [he'] at this

/-- A read with a bounded generator moves by at most a constant times a small delay. -/
theorem generator_lipschitz {f g : X → ℝ} (hf : BoundedRead f) (hfg : HasGenerator O.K f g)
    (hg : BoundedRead g) : ∃ δ > 0, ∃ L, 0 ≤ L ∧ ∀ s e : ℝ, 0 ≤ s → 0 ≤ e → e < δ →
      |O.read f (s + e) - O.read f s| ≤ L * e := by
  obtain ⟨δ, hδ, h⟩ := generator_step hf hfg hg one_pos
  obtain ⟨C, hC⟩ := hg.2
  refine ⟨δ, hδ, |C| + 1, by positivity, fun s e hs he heδ ↦ ?_⟩
  rcases he.eq_or_lt with rfl | hpos
  · simp
  have h1 := h s e hs hpos heδ
  have h2 : |O.read g s| ≤ |C| := (abs_read_le hC s).trans (le_abs_self C)
  calc |O.read f (s + e) - O.read f s|
      = |(O.read f (s + e) - O.read f s - e * O.read g s) + e * O.read g s| := by ring_nf
    _ ≤ |O.read f (s + e) - O.read f s - e * O.read g s| + |e * O.read g s| := abs_add_le _ _
    _ ≤ 1 * e + e * |C| := by
        rw [abs_mul, abs_of_pos hpos]; gcongr
    _ = (|C| + 1) * e := by ring

variable {H : ℕ → X → ℝ}

/-- **Generator powers.** At every positive delay the `j`-th read of the chain has
derivative the `(j + 1)`-th read. -/
theorem chain_hasDerivAt (hH : O.GeneratorChain H) (j : ℕ) {d : ℝ} (hd : 0 < d) :
    HasDerivAt (O.read (H j)) (O.read (H (j + 1)) d) d := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ₁, hδ₁, h₁⟩ := generator_step (hH.bounded j) (hH.generator j) (hH.bounded (j + 1))
    (half_pos hc)
  obtain ⟨δ₂, hδ₂, L, hL, h₂⟩ := generator_lipschitz (hH.bounded (j + 1))
    (hH.generator (j + 1)) (hH.bounded (j + 2))
  set δ := min δ₁ (min δ₂ (min d (c / 2 / (L + 1)))) with hδdef
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ (lt_min hd (by positivity)))
  have hball : ∀ᶠ h in 𝓝 (0 : ℝ), |h| < δ := by
    have := Metric.ball_mem_nhds (0 : ℝ) hδ
    filter_upwards [this] with h hh
    simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hh
  filter_upwards [hball] with h hh
  have hδ₁' : δ ≤ δ₁ := min_le_left _ _
  have hδ₂' : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hδd : δ ≤ d := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδc : δ ≤ c / 2 / (L + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
  rcases lt_trichotomy h 0 with hneg | rfl | hpos
  · -- a negative step: `d = s + e` with `s = d + h ≥ 0`, `e = -h`
    set e := -h with he
    have hepos : 0 < e := neg_pos.mpr hneg
    have habs : |h| = e := by rw [abs_of_neg hneg]
    rw [habs] at hh ⊢
    have hs : 0 ≤ d + h := by linarith
    have hsd : d + h + e = d := by rw [he]; ring
    have hA := h₁ (d + h) e hs hepos (hh.trans_le hδ₁')
    have hB := h₂ (d + h) e hs hepos.le (hh.trans_le hδ₂')
    rw [hsd] at hA hB
    have hLe : L * e ≤ c / 2 := by
      have h3 : e ≤ c / 2 / (L + 1) := hh.le.trans hδc
      have h4 : L * e ≤ (L + 1) * (c / 2 / (L + 1)) :=
        mul_le_mul (by linarith) h3 hepos.le (by linarith)
      rwa [mul_div_cancel₀ _ (by linarith : L + 1 ≠ 0)] at h4
    calc |O.read (H j) (d + h) - O.read (H j) d - h * O.read (H (j + 1)) d|
        = |-(O.read (H j) d - O.read (H j) (d + h) - e * O.read (H (j + 1)) (d + h)) +
            e * (O.read (H (j + 1)) d - O.read (H (j + 1)) (d + h))| := by
          rw [he]; ring_nf
      _ ≤ |O.read (H j) d - O.read (H j) (d + h) - e * O.read (H (j + 1)) (d + h)| +
            e * |O.read (H (j + 1)) d - O.read (H (j + 1)) (d + h)| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_neg, abs_mul, abs_of_pos hepos]
      _ ≤ c / 2 * e + e * (L * e) := by gcongr
      _ ≤ c / 2 * e + e * (c / 2) := by gcongr
      _ = c * e := by ring
  · simp
  · have habs : |h| = h := abs_of_pos hpos
    rw [habs] at hh ⊢
    have := h₁ d h hd.le hpos (hh.trans_le hδ₁')
    linarith [this, half_le_self (mul_nonneg hc.le hpos.le), show c / 2 * h = c * h / 2 by ring]

/-- The `j`-th derivative of the delayed observable at a positive delay is the
`j`-th read of the chain: `F⁽ʲ⁾(d) = ∫ Hⱼ d(law d)`. -/
theorem chain_iteratedDeriv (hH : O.GeneratorChain H) (j : ℕ) {d : ℝ} (hd : 0 < d) :
    iteratedDeriv j (O.read (H 0)) d = O.read (H j) d := by
  induction j generalizing d with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv j (O.read (H 0)) =ᶠ[𝓝 d] O.read (H j) := by
      filter_upwards [Ioi_mem_nhds hd] with y hy using ih hy
    rw [hev.deriv_eq, (chain_hasDerivAt hH j hd).deriv]

theorem chain_differentiableOn (hH : O.GeneratorChain H) (j : ℕ) :
    DifferentiableOn ℝ (O.read (H j)) (Ioi 0) := fun _ hd ↦
  (chain_hasDerivAt hH j hd).differentiableAt.differentiableWithinAt

/-- The delayed observable of a generator chain is smooth on positive delays. -/
theorem chain_contDiffOn (hH : O.GeneratorChain H) (j : ℕ) :
    ContDiffOn ℝ ∞ (O.read (H j)) (Ioi 0) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing j with
  | zero => exact contDiffOn_zero.mpr (chain_differentiableOn hH j).continuousOn
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨chain_differentiableOn hH j, fun h ↦ by simp at h, ?_⟩
    exact (ih (j + 1)).congr fun y hy ↦ (chain_hasDerivAt hH j hy).deriv

/-- The delayed observable of a generator chain is continuous on `[0, ∞)`, so the
finite read is continuous at zero. -/
theorem chain_continuousOn (hH : O.GeneratorChain H) :
    ContinuousOn (O.read (H 0)) (Ici 0) := by
  obtain ⟨δ, hδ, L, hL, h⟩ := generator_lipschitz (hH.bounded 0) (hH.generator 0)
    (hH.bounded 1)
  intro s hs
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨min δ (ε / (L + 1)), lt_min hδ (by positivity), fun t ht hts ↦ ?_⟩
  rw [Real.dist_eq] at hts ⊢
  have hts1 : |t - s| < δ := hts.trans_le (min_le_left _ _)
  have hts2 : |t - s| < ε / (L + 1) := hts.trans_le (min_le_right _ _)
  have hb : L * |t - s| < ε := by
    calc L * |t - s| ≤ (L + 1) * |t - s| := by nlinarith [abs_nonneg (t - s)]
      _ < (L + 1) * (ε / (L + 1)) := by gcongr
      _ = ε := mul_div_cancel₀ _ (by linarith)
  rcases le_total s t with hst | hst
  · have := h s (t - s) hs (sub_nonneg.mpr hst) (lt_of_abs_lt hts1)
    rw [add_sub_cancel] at this
    rw [abs_of_nonneg (sub_nonneg.mpr hst)] at hb
    linarith [abs_lt.mp (lt_of_le_of_lt this hb)]
  · have := h t (s - t) ht (sub_nonneg.mpr hst)
      (by rw [abs_sub_comm] at hts1; exact lt_of_abs_lt hts1)
    rw [add_sub_cancel] at this
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)] at hb
    rw [abs_sub_comm]
    linarith [abs_lt.mp (lt_of_le_of_lt this hb)]

/-- **Complete monotonicity through the generator.** On a generator chain the
delayed observable is completely monotone (continuous on `[0, ∞)`, alternating
derivatives on positive delays) exactly when `(-1)ʲ ∫ Hⱼ d(law d) ≥ 0` for every
order `j` and positive delay `d`: the test reads the full delay generator, its
writers, noise and probe, not a bank of fixed rates. -/
theorem chain_completelyMonotone_iff (hH : O.GeneratorChain H) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (O.read (H 0)) ↔
      ∀ j : ℕ, ∀ d : ℝ, 0 < d → 0 ≤ (-1) ^ j * O.read (H j) d := by
  refine ⟨fun h j d hd ↦ ?_, fun h ↦ ⟨chain_continuousOn hH, chain_contDiffOn hH 0,
    fun j d hd ↦ ?_⟩⟩
  · rw [← chain_iteratedDeriv hH j hd]
    exact h.2.2 j d hd
  · rw [chain_iteratedDeriv hH j hd]
    exact h j d hd

/-- **The positive-mixture test through the generator.** On a generator chain the
delayed observable is a positive exponential mixture over delay, with a unique
finite representing measure, exactly when `(-1)ʲ ∫ Hⱼ d(law d) ≥ 0` for every
order `j` and positive delay `d`. -/
theorem chain_mixture_iff (hH : O.GeneratorChain H) :
    (∃! ρ : Measure ℝ≥0, IsFiniteMeasure ρ ∧
        ∀ d : ℝ, 0 ≤ d → O.read (H 0) d = ∫ z, Real.exp (-(d * (z : ℝ))) ∂ρ) ↔
      ∀ j : ℕ, ∀ d : ℝ, 0 < d → 0 ≤ (-1) ^ j * O.read (H j) d := by
  rw [← chain_completelyMonotone_iff hH, TauCeti.hausdorff_bernstein_widder_existsUnique]
  simp only [TauCeti.RepresentsLaplace, TauCeti.laplaceTransform]

end DelayOrbit
end
end MindFormal.A764RetentionMonotone
