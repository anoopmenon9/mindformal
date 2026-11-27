import MindFormal.Tools.ReflectedSDE
set_option linter.style.header false

/-!
The exponential bound for the integral on one filtration carrying several Brownian sources.

The step: what is known at `s` is independent of the vector of the sources' increments over
`(s,t]`, whose law is the product of centered normal laws of variance `t - s`; so for a vector `ζ`
known at `s`, `exp(Σⱼ ζⱼ ΔBʲ - (t - s) Σⱼ ζⱼ² / 2)` has mean one against anything known at `s`
(Tonelli on the product of the two laws, then the normal law's moment generating function).
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace BrownianFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- The vector of the sources' increments over `(s, t]`. -/
def incr (B : J → ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) : J → ℝ := fun j ↦ B j t ω - B j s ω

theorem measurable_incr (hB : BrownianFiltration μ ℱ B) (s t : ℝ≥0) :
    Measurable (incr B s t) :=
  measurable_pi_iff.mpr fun j ↦ (hB.measurable j t).sub (hB.measurable j s)

/-- What is known at `s` is independent of the increments over `(s, t]`. -/
theorem indepFun_incr {β : Type*} [MeasurableSpace β] (hB : BrownianFiltration μ ℱ B)
    {s t : ℝ≥0} (hst : s ≤ t) {W : Ω → β} (hW : Measurable[ℱ s] W) :
    IndepFun W (incr B s t) μ := by
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right (hB.future_independent s) ?_)
    hW.comap_le
  have h : incr B s t = (fun x : J × ℝ≥0 → ℝ ↦ fun j ↦ x (j, t - s)) ∘
      (fun z ↦ fun p : J × ℝ≥0 ↦ B p.1 (s + p.2) z - B p.1 s z) := by
    funext z j
    simp [incr, add_tsub_cancel_of_le hst]
  rw [h, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j, t - s)).comap_le

/-- **The law of the increments**: the product of centered normal laws of variance `t - s`. -/
theorem map_incr [Fintype J] (hB : BrownianFiltration μ ℱ B) (s t : ℝ≥0) :
    μ.map (incr B s t) = Measure.pi fun _ : J ↦ gaussianReal 0 (nndist (t : ℝ) s) := by
  have hi : iIndepFun (fun j ω ↦ incr B s t ω j) μ :=
    hB.joint_independent.comp (fun _ x ↦ x t - x s) fun _ ↦ by fun_prop
  have h := hi.map_fun_eq_pi_map fun j ↦ ((hB.measurable j t).sub (hB.measurable j s)).aemeasurable
  refine (Eq.trans ?_ h).trans ?_
  · rfl
  · congr 1
    funext j
    exact ((hB.brownian j).toIsPreBrownianReal.hasLaw_sub t s).map_eq

end BrownianFiltration

/-- The normal law's exponential identity in each coordinate: under the product of centered normal
laws of variance `v`, `exp(Σⱼ aⱼ yⱼ - v Σⱼ aⱼ² / 2)` has mean one. -/
theorem lintegral_exp_pi_gaussian {J : Type*} [Fintype J] (v : ℝ≥0) (a : J → ℝ) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (∑ j, a j * y j - v * ∑ j, a j ^ 2 / 2))
      ∂(Measure.pi fun _ : J ↦ gaussianReal 0 v) = 1 := by
  have hf : ∀ j, Integrable (fun x : ℝ ↦ Real.exp (a j * x - v * a j ^ 2 / 2))
      (gaussianReal 0 v) := fun j ↦ by
    simpa using gaussian_exponential_integrable (X := id) HasLaw.id (a j) (v * a j ^ 2 / 2)
  have hprod : ∀ y : J → ℝ, Real.exp (∑ j, a j * y j - v * ∑ j, a j ^ 2 / 2)
      = ∏ j, Real.exp (a j * y j - v * a j ^ 2 / 2) := by
    intro y
    rw [← Real.exp_sum, Finset.sum_sub_distrib, Finset.mul_sum]
    simp only [mul_div_assoc]
  simp_rw [hprod]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hf)
    (Eventually.of_forall fun y ↦ Finset.prod_nonneg fun j _ ↦ (Real.exp_pos _).le),
    integral_fintype_prod_eq_prod (fun _ x ↦ Real.exp (a _ * x - v * a _ ^ 2 / 2))]
  have h1 : ∀ j, ∫ x, Real.exp (a j * x - v * a j ^ 2 / 2) ∂(gaussianReal 0 v) = 1 := fun j ↦ by
    have := gaussian_exponential_mean (X := id) (HasLaw.id (μ := gaussianReal 0 v)) (a j)
      (v * a j ^ 2 / 2)
    simp only [id_eq] at this
    rw [this]
    ring_nf
    exact Real.exp_zero
  simp [h1]

/-! ### Sorted grids of finite sets of times -/

/-- The `i`-th element of a nonempty finite set of times in increasing order, the last one for
every `i` past the end. -/
def gridOf (G : Finset ℝ≥0) (hG : G.Nonempty) (i : ℕ) : ℝ≥0 :=
  G.orderEmbOfFin rfl ⟨min i (G.card - 1), lt_of_le_of_lt (min_le_right _ _)
    (Nat.sub_lt (Finset.card_pos.mpr hG) one_pos)⟩

namespace gridOf

variable {G : Finset ℝ≥0} (hG : G.Nonempty)

theorem mono : Monotone (gridOf G hG) := fun _ _ h ↦
  (G.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr (min_le_min_right _ h))

theorem mem (i : ℕ) : gridOf G hG i ∈ G := G.orderEmbOfFin_mem rfl _

theorem exists_eq {x : ℝ≥0} (hx : x ∈ G) : ∃ α ≤ G.card - 1, gridOf G hG α = x := by
  set e := (G.orderIsoOfFin rfl).symm ⟨x, hx⟩
  have he : e.val ≤ G.card - 1 := by have := e.isLt; omega
  refine ⟨e.val, he, ?_⟩
  have h1 : (⟨min e.val (G.card - 1), lt_of_le_of_lt (min_le_right _ _)
      (Nat.sub_lt (Finset.card_pos.mpr hG) one_pos)⟩ : Fin G.card) = e :=
    Fin.ext (min_eq_left he)
  change G.orderEmbOfFin rfl _ = x
  rw [h1]
  exact congrArg Subtype.val ((G.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)

theorem le_iff {α β : ℕ} (hα : α ≤ G.card - 1) (hβ : β ≤ G.card - 1) :
    gridOf G hG α ≤ gridOf G hG β ↔ α ≤ β := by
  unfold gridOf
  rw [(G.orderEmbOfFin rfl).le_iff_le, Fin.mk_le_mk, min_eq_left hα, min_eq_left hβ]

theorem lt_iff {α β : ℕ} (hα : α ≤ G.card - 1) (hβ : β ≤ G.card - 1) :
    gridOf G hG α < gridOf G hG β ↔ α < β := by
  rw [lt_iff_not_ge, lt_iff_not_ge, le_iff hG hβ hα]

theorem of_le_last {i : ℕ} (hi : G.card - 1 ≤ i) :
    gridOf G hG i = gridOf G hG (G.card - 1) := by
  unfold gridOf
  congr 2
  rw [min_eq_right hi, min_self]

theorem le_last {x : ℝ≥0} (hx : x ∈ G) : x ≤ gridOf G hG (G.card - 1) := by
  obtain ⟨α, hα, rfl⟩ := exists_eq hG hx
  exact mono hG hα

theorem zero_of_mem (h0 : (0 : ℝ≥0) ∈ G) : gridOf G hG 0 = 0 := by
  obtain ⟨α, -, hα⟩ := exists_eq hG h0
  exact le_antisymm (hα ▸ mono hG (Nat.zero_le α)) zero_le

theorem last_of_mem {H : ℝ≥0} (hH : H ∈ G) (hle : ∀ x ∈ G, x ≤ H) :
    gridOf G hG (G.card - 1) = H :=
  le_antisymm (hle _ (mem hG _)) (le_last hG hH)

theorem lt_succ {i : ℕ} (hi : i < G.card - 1) : gridOf G hG i < gridOf G hG (i + 1) :=
  (lt_iff hG hi.le (by omega)).mpr (Nat.lt_succ_self i)

end gridOf

/-- **Telescoping along a stretch of a grid.** -/
theorem sum_range_ite_sub (X : ℕ → ℝ) {α β : ℕ} (hαβ : α ≤ β) (k : ℕ) :
    ∑ i ∈ Finset.range k, (if α ≤ i ∧ i < β then X (i + 1) - X i else 0)
      = X (min β k) - X (min α k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h1 : α ≤ k <;> by_cases h2 : k < β
    · rw [ite_eq_left ⟨h1, h2⟩, min_eq_right (by omega : k + 1 ≤ β),
        min_eq_right (by omega : k ≤ β),
        min_eq_left h1, min_eq_left (by omega : α ≤ k + 1)]
      ring
    · rw [ite_eq_right (by omega), min_eq_left (by omega : β ≤ k + 1),
        min_eq_left (by omega : β ≤ k),
        min_eq_left h1, min_eq_left (by omega : α ≤ k + 1)]
      ring
    · rw [ite_eq_right (by omega), min_eq_right (by omega : k + 1 ≤ β),
        min_eq_right (by omega : k ≤ β),
        min_eq_right (by omega : k ≤ α), min_eq_right (by omega : k + 1 ≤ α)]
      ring
    · omega

namespace BrownianFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- **The exponential step.** For a vector `ζ` and a weight `g ≥ 0`, both known at `s ≤ t`,
`exp(Σⱼ ζⱼ (Bʲₜ - Bʲₛ) - (t - s) Σⱼ ζⱼ² / 2)` integrates against `g` to the integral of `g`. -/
theorem lintegral_mul_exp_incr [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) {s t : ℝ≥0} (hst : s ≤ t) {g : Ω → ℝ≥0∞}
    (hg : Measurable[ℱ s] g) {ζ : Ω → J → ℝ} (hζ : Measurable[ℱ s] ζ) :
    ∫⁻ ω, g ω * ENNReal.ofReal (Real.exp (∑ j, ζ ω j * incr B s t ω j
      - ((t : ℝ) - s) * ∑ j, ζ ω j ^ 2 / 2)) ∂μ = ∫⁻ ω, g ω ∂μ := by
  set v : ℝ≥0 := nndist (t : ℝ) s
  have hv : (v : ℝ) = (t : ℝ) - s := by
    rw [coe_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hst))]
  set W : Ω → ℝ≥0∞ × (J → ℝ) := fun ω ↦ (g ω, ζ ω)
  have hWs : Measurable[ℱ s] W := hg.prodMk hζ
  have hW : Measurable W := hWs.mono (ℱ.le s) le_rfl
  have hD := hB.measurable_incr s t
  set F : (ℝ≥0∞ × (J → ℝ)) × (J → ℝ) → ℝ≥0∞ := fun p ↦ p.1.1 * ENNReal.ofReal
    (Real.exp (∑ j, p.1.2 j * p.2 j - v * ∑ j, p.1.2 j ^ 2 / 2))
  have hF : Measurable F := by
    refine (measurable_fst.comp measurable_fst).mul (ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp ?_))
    refine (Finset.measurable_sum _ fun j _ ↦ ?_).sub ?_
    · exact ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)).mul
        ((measurable_pi_apply j).comp measurable_snd)
    · exact measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
        (((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)).pow_const 2).div_const
          2)
  have hind := (hB.indepFun_incr hst hWs).map_prod_eq_prod_map_map hW.aemeasurable
    hD.aemeasurable
  calc ∫⁻ ω, g ω * ENNReal.ofReal (Real.exp (∑ j, ζ ω j * incr B s t ω j
        - ((t : ℝ) - s) * ∑ j, ζ ω j ^ 2 / 2)) ∂μ
      = ∫⁻ ω, F (W ω, incr B s t ω) ∂μ := by
        simp only [F, W, hv]
    _ = ∫⁻ p, F p ∂(μ.map fun ω ↦ (W ω, incr B s t ω)) :=
        (lintegral_map hF (hW.prodMk hD)).symm
    _ = ∫⁻ w, ∫⁻ y, F (w, y) ∂(μ.map (incr B s t)) ∂(μ.map W) := by
        rw [hind, lintegral_prod F hF.aemeasurable]
    _ = ∫⁻ w, w.1 ∂(μ.map W) := by
        refine lintegral_congr fun w ↦ ?_
        simp only [F]
        rw [lintegral_const_mul _ (by fun_prop), hB.map_incr s t, lintegral_exp_pi_gaussian,
          mul_one]
    _ = ∫⁻ ω, g ω ∂μ := lintegral_map measurable_fst hW

/-! ### The exponential martingale on a grid -/

variable [Fintype J]

/-- The information at the times of a nondecreasing grid. -/
def gridFiltration (ℱ : Filtration ℝ≥0 mΩ) {g : ℕ → ℝ≥0} (hg : Monotone g) : Filtration ℕ mΩ :=
  ⟨fun n ↦ ℱ (g n), fun _ _ h ↦ ℱ.mono (hg h), fun n ↦ ℱ.le (g n)⟩

/-- The grid sum `Σ_{i<n} Σⱼ ζᵢⱼ (Bʲ(gᵢ₊₁) - Bʲ(gᵢ))`. -/
def gridSum (B : J → ℝ≥0 → Ω → ℝ) (g : ℕ → ℝ≥0) (ζ : ℕ → Ω → J → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ j, ζ i ω j * incr B (g i) (g (i + 1)) ω j

/-- The grid bracket `Σ_{i<n} (gᵢ₊₁ - gᵢ) Σⱼ ζᵢⱼ²`. -/
def gridBracket (g : ℕ → ℝ≥0) (ζ : ℕ → Ω → J → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, ((g (i + 1) : ℝ) - g i) * ∑ j, ζ i ω j ^ 2

/-- The grid exponential `exp(λ S - λ² Q / 2)`. -/
def gridExp (B : J → ℝ≥0 → Ω → ℝ) (g : ℕ → ℝ≥0) (ζ : ℕ → Ω → J → ℝ) (l : ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  Real.exp (l * gridSum B g ζ n ω - l ^ 2 * gridBracket g ζ n ω / 2)

omit mΩ in
theorem gridBracket_mono {g : ℕ → ℝ≥0} (hg : Monotone g) (ζ : ℕ → Ω → J → ℝ) (ω : Ω)
    {k n : ℕ} (hkn : k ≤ n) : gridBracket g ζ k ω ≤ gridBracket g ζ n ω := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkn) fun i _ _ ↦ ?_
  exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hg (Nat.le_succ i)))
    (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)

omit mΩ in
theorem gridExp_succ (B : J → ℝ≥0 → Ω → ℝ) (g : ℕ → ℝ≥0) (ζ : ℕ → Ω → J → ℝ) (l : ℝ) (n : ℕ)
    (ω : Ω) : gridExp B g ζ l (n + 1) ω = gridExp B g ζ l n ω * Real.exp
      (∑ j, l * ζ n ω j * incr B (g n) (g (n + 1)) ω j
        - ((g (n + 1) : ℝ) - g n) * ∑ j, (l * ζ n ω j) ^ 2 / 2) := by
  rw [gridExp, gridExp, ← Real.exp_add]
  congr 1
  simp only [gridSum, gridBracket, Finset.sum_range_succ]
  have h1 : ∑ j, l * ζ n ω j * incr B (g n) (g (n + 1)) ω j
      = l * ∑ j, ζ n ω j * incr B (g n) (g (n + 1)) ω j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ j, (l * ζ n ω j) ^ 2 / 2 = l ^ 2 * (∑ j, ζ n ω j ^ 2) / 2 := by
    rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2]
  ring

omit mΩ in
theorem gridExp_pos (B : J → ℝ≥0 → Ω → ℝ) (g : ℕ → ℝ≥0) (ζ : ℕ → Ω → J → ℝ) (l : ℝ) (n : ℕ)
    (ω : Ω) : 0 < gridExp B g ζ l n ω := Real.exp_pos _

theorem measurable_gridSum (hB : BrownianFiltration μ ℱ B) {g : ℕ → ℝ≥0} (hg : Monotone g)
    {ζ : ℕ → Ω → J → ℝ} (hζ : ∀ i, Measurable[ℱ (g i)] (ζ i)) (n : ℕ) :
    Measurable[ℱ (g n)] (gridSum B g ζ n) := by
  refine Finset.measurable_sum _ fun i hi ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  have hin : i + 1 ≤ n := Finset.mem_range.mp hi
  exact (((measurable_pi_apply j).comp (hζ i)).mono (ℱ.mono (hg (by omega))) le_rfl).mul
    ((hB.measurable_le j (hg hin)).sub (hB.measurable_le j (hg (by omega))))

theorem measurable_gridBracket {g : ℕ → ℝ≥0} (hg : Monotone g) {ζ : ℕ → Ω → J → ℝ}
    (hζ : ∀ i, Measurable[ℱ (g i)] (ζ i)) (n : ℕ) :
    Measurable[ℱ (g n)] (gridBracket g ζ n) := by
  refine Finset.measurable_sum _ fun i hi ↦ measurable_const.mul
    (Finset.measurable_sum _ fun j _ ↦ ?_)
  have hin : i < n := Finset.mem_range.mp hi
  exact (((measurable_pi_apply j).comp (hζ i)).mono (ℱ.mono (hg hin.le)) le_rfl).pow_const 2

theorem measurable_gridExp (hB : BrownianFiltration μ ℱ B) {g : ℕ → ℝ≥0} (hg : Monotone g)
    {ζ : ℕ → Ω → J → ℝ} (hζ : ∀ i, Measurable[ℱ (g i)] (ζ i)) (l : ℝ) (n : ℕ) :
    Measurable[ℱ (g n)] (gridExp B g ζ l n) :=
  Real.measurable_exp.comp ((measurable_const.mul (measurable_gridSum hB hg hζ n)).sub
    ((measurable_const.mul (measurable_gridBracket hg hζ n)).div_const 2))

/-- Against anything known at the grid time `gₙ`, the next grid exponential integrates as this
one. -/
theorem lintegral_gridExp_succ [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    {g : ℕ → ℝ≥0} (hg : Monotone g) {ζ : ℕ → Ω → J → ℝ} (hζ : ∀ i, Measurable[ℱ (g i)] (ζ i))
    (l : ℝ) (n : ℕ) {w : Ω → ℝ≥0∞} (hw : Measurable[ℱ (g n)] w) :
    ∫⁻ ω, w ω * ENNReal.ofReal (gridExp B g ζ l (n + 1) ω) ∂μ
      = ∫⁻ ω, w ω * ENNReal.ofReal (gridExp B g ζ l n ω) ∂μ := by
  have hE := measurable_gridExp hB hg hζ l n
  have hζn := hζ n
  have hw' : Measurable[ℱ (g n)] fun ω ↦ w ω * ENNReal.ofReal (gridExp B g ζ l n ω) := by
    let : MeasurableSpace Ω := ℱ (g n)
    exact hw.mul (ENNReal.measurable_ofReal.comp hE)
  have hl : Measurable[ℱ (g n)] fun ω j ↦ l * ζ n ω j := by
    let : MeasurableSpace Ω := ℱ (g n)
    exact measurable_pi_iff.mpr fun j ↦ measurable_const.mul ((measurable_pi_apply j).comp hζn)
  have h := hB.lintegral_mul_exp_incr (hg (Nat.le_add_right n 1)) hw' hl
  rw [← h]
  refine lintegral_congr fun ω ↦ ?_
  rw [gridExp_succ, ENNReal.ofReal_mul (gridExp_pos B g ζ l n ω).le, mul_assoc]

/-- Every grid exponential has mean one. -/
theorem lintegral_gridExp [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    {g : ℕ → ℝ≥0} (hg : Monotone g) {ζ : ℕ → Ω → J → ℝ} (hζ : ∀ i, Measurable[ℱ (g i)] (ζ i))
    (l : ℝ) (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (gridExp B g ζ l n ω) ∂μ = 1 := by
  induction n with
  | zero => simp [gridExp, gridSum, gridBracket]
  | succ n ih =>
    have h := lintegral_gridExp_succ hB hg hζ l n (w := fun _ ↦ 1) measurable_const
    simp only [one_mul] at h
    rw [h, ih]

theorem integrable_gridExp [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    {g : ℕ → ℝ≥0} (hg : Monotone g) {ζ : ℕ → Ω → J → ℝ} (hζ : ∀ i, Measurable[ℱ (g i)] (ζ i))
    (l : ℝ) (n : ℕ) : Integrable (gridExp B g ζ l n) μ := by
  refine ⟨((measurable_gridExp hB hg hζ l n).mono (ℱ.le _) le_rfl).aestronglyMeasurable, ?_⟩
  have h : ∀ ω, ‖gridExp B g ζ l n ω‖ₑ = ENNReal.ofReal (gridExp B g ζ l n ω) := fun ω ↦ by
    rw [Real.enorm_eq_ofReal_abs, abs_of_pos (gridExp_pos B g ζ l n ω)]
  rw [HasFiniteIntegral]
  simp_rw [h]
  rw [lintegral_gridExp hB hg hζ l n]
  exact ENNReal.one_lt_top

/-- **The grid exponential is a martingale** for the information at the grid times. -/
theorem gridExp_martingale [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    {g : ℕ → ℝ≥0} (hg : Monotone g) {ζ : ℕ → Ω → J → ℝ} (hζ : ∀ i, Measurable[ℱ (g i)] (ζ i))
    (l : ℝ) : Martingale (gridExp B g ζ l) (gridFiltration ℱ hg) μ := by
  refine martingale_of_setIntegral_eq_succ
    (fun n ↦ (measurable_gridExp hB hg hζ l n).stronglyMeasurable)
    (integrable_gridExp hB hg hζ l) fun n s hs ↦ ?_
  have hs' : MeasurableSet s := ℱ.le (g n) s hs
  rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ (gridExp_pos B g ζ l n ω).le)
      ((integrable_gridExp hB hg hζ l n).integrableOn.aestronglyMeasurable),
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ (gridExp_pos B g ζ l (n + 1) ω).le)
      ((integrable_gridExp hB hg hζ l (n + 1)).integrableOn.aestronglyMeasurable)]
  congr 1
  rw [← lintegral_indicator hs', ← lintegral_indicator hs']
  have hw : Measurable[ℱ (g n)] (s.indicator (1 : Ω → ℝ≥0∞)) := by
    let : MeasurableSpace Ω := ℱ (g n)
    exact measurable_one.indicator hs
  have h := lintegral_gridExp_succ hB hg hζ l n hw
  have hind : ∀ k, (fun ω ↦ s.indicator (1 : Ω → ℝ≥0∞) ω * ENNReal.ofReal (gridExp B g ζ l k ω))
      = s.indicator fun ω ↦ ENNReal.ofReal (gridExp B g ζ l k ω) := fun k ↦ by
    funext ω
    by_cases hω : ω ∈ s <;> simp [hω]
  rw [hind, hind] at h
  exact h.symm

/-- **The grid exponential bound.** For `λ > 0`, the chance that the grid sum reaches `a` at some
grid time up to `gₙ` while the grid bracket at `gₙ` is at most `V` is at most
`exp(-λa + λ²V/2)`. -/
theorem gridSum_exp_bound [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    {g : ℕ → ℝ≥0} (hg : Monotone g) {ζ : ℕ → Ω → J → ℝ} (hζ : ∀ i, Measurable[ℱ (g i)] (ζ i))
    {l : ℝ} (hl : 0 < l) (a V : ℝ) (n : ℕ) :
    μ.real {ω | (∃ k ≤ n, a ≤ gridSum B g ζ k ω) ∧ gridBracket g ζ n ω ≤ V}
      ≤ Real.exp (-l * a + l ^ 2 * V / 2) := by
  set e := Real.exp (l * a - l ^ 2 * V / 2)
  have he : 0 < e := Real.exp_pos _
  have hb := discrete_maximal_mul_measure (gridExp_martingale hB hg hζ l).submartingale
    (fun k ω ↦ (Real.exp_pos _).le) he n
  have hE : ∫ ω, gridExp B g ζ l n ω ∂μ = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ (gridExp_pos B g ζ l n ω).le)
      (integrable_gridExp hB hg hζ l n).aestronglyMeasurable, lintegral_gridExp hB hg hζ l n]
    rfl
  rw [hE] at hb
  have hsub : {ω | (∃ k ≤ n, a ≤ gridSum B g ζ k ω) ∧ gridBracket g ζ n ω ≤ V}
      ⊆ {ω | ∃ k ≤ n, e ≤ gridExp B g ζ l k ω} := by
    rintro ω ⟨⟨k, hk, ha⟩, hV⟩
    refine ⟨k, hk, Real.exp_le_exp.mpr ?_⟩
    have hQ := (gridBracket_mono hg ζ ω hk).trans hV
    nlinarith [mul_le_mul_of_nonneg_left ha hl.le, mul_le_mul_of_nonneg_left hQ (sq_nonneg l)]
  have hdiv : μ.real {ω | ∃ k ≤ n, e ≤ gridExp B g ζ l k ω} ≤ 1 / e :=
    (le_div_iff₀ he).mpr (by linarith)
  refine (measureReal_mono hsub).trans (hdiv.trans_eq ?_)
  rw [one_div, ← Real.exp_neg]
  congr 1
  ring

end BrownianFiltration

/-! ### Simple integrands on the grid of their bands -/

namespace ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} [Fintype J]

open BrownianFiltration

/-- The grid of a vector of simple processes up to `H`, with extra times `D`: zero, `H`, the times
of `D` and every band end, all clipped at `H`. -/
def bandGrid (V : J → SimpleProcess ℝ ℱ) (H : ℝ≥0) (D : Finset ℝ≥0) : Finset ℝ≥0 :=
  insert 0 (insert H (D.image (fun t ↦ min t H) ∪ Finset.univ.biUnion fun j ↦
    (V j).value.support.biUnion fun p ↦ {min p.1 H, min p.2 H}))

theorem bandGrid_nonempty (V : J → SimpleProcess ℝ ℱ) (H : ℝ≥0) (D : Finset ℝ≥0) :
    (bandGrid V H D).Nonempty := ⟨0, Finset.mem_insert_self _ _⟩

theorem zero_mem_bandGrid (V : J → SimpleProcess ℝ ℱ) (H : ℝ≥0) (D : Finset ℝ≥0) :
    (0 : ℝ≥0) ∈ bandGrid V H D := Finset.mem_insert_self _ _

theorem mem_bandGrid_self (V : J → SimpleProcess ℝ ℱ) (H : ℝ≥0) (D : Finset ℝ≥0) :
    H ∈ bandGrid V H D := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

theorem mem_bandGrid_of_mem (V : J → SimpleProcess ℝ ℱ) (H : ℝ≥0) {D : Finset ℝ≥0} {t : ℝ≥0}
    (ht : t ∈ D) : min t H ∈ bandGrid V H D :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ ht)))

theorem mem_bandGrid_band (V : J → SimpleProcess ℝ ℱ) (H : ℝ≥0) (D : Finset ℝ≥0) {j : J}
    {p : ℝ≥0 × ℝ≥0} (hp : p ∈ (V j).value.support) :
    min p.1 H ∈ bandGrid V H D ∧ min p.2 H ∈ bandGrid V H D := by
  have h : ∀ x ∈ ({min p.1 H, min p.2 H} : Finset ℝ≥0), x ∈ bandGrid V H D := fun x hx ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_biUnion.mpr ⟨p, hp, hx⟩⟩)))
  exact ⟨h _ (by simp), h _ (by simp)⟩

theorem le_of_mem_bandGrid (V : J → SimpleProcess ℝ ℱ) (H : ℝ≥0) (D : Finset ℝ≥0) {x : ℝ≥0}
    (hx : x ∈ bandGrid V H D) : x ≤ H := by
  simp only [bandGrid, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
  rcases hx with rfl | rfl | ⟨t, -, rfl⟩ | ⟨j, p, -, hx⟩
  · exact zero_le
  · exact le_rfl
  · exact min_le_right _ _
  · simp only [Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact min_le_right _ _

/-- The grid times of the bands. -/
def bandTime (V : J → SimpleProcess ℝ ℱ) (H : ℝ≥0) (D : Finset ℝ≥0) : ℕ → ℝ≥0 :=
  gridOf (bandGrid V H D) (bandGrid_nonempty V H D)

/-- The value of the simple processes on the grid cell `(gᵢ, gᵢ₊₁]`. -/
def bandValue (V : J → SimpleProcess ℝ ℱ) (H : ℝ≥0) (D : Finset ℝ≥0) (i : ℕ) (ω : Ω) (j : J) :
    ℝ :=
  ∑ p ∈ (V j).value.support,
    if p.1 ≤ bandTime V H D i ∧ bandTime V H D (i + 1) ≤ p.2 then (V j).value p ω else 0

theorem measurable_bandValue (V : J → SimpleProcess ℝ ℱ) (H : ℝ≥0) (D : Finset ℝ≥0) (i : ℕ) :
    Measurable[ℱ (bandTime V H D i)] (bandValue V H D i) := by
  have hm : ∀ j p, Measurable[ℱ (bandTime V H D i)] fun ω ↦
      if p.1 ≤ bandTime V H D i ∧ bandTime V H D (i + 1) ≤ p.2 then (V j).value p ω else 0 := by
    intro j p
    split_ifs with h
    · exact ((V j).measurable_value p).mono (ℱ.mono h.1) le_rfl
    · exact measurable_const
  let : MeasurableSpace Ω := ℱ (bandTime V H D i)
  exact measurable_pi_iff.mpr fun j ↦ Finset.measurable_sum _ fun p _ ↦ hm j p

section Cells

variable (V : J → SimpleProcess ℝ ℱ) (H : ℝ≥0) (D : Finset ℝ≥0)

theorem bandTime_last :
    bandTime V H D ((bandGrid V H D).card - 1) = H :=
  gridOf.last_of_mem _ (mem_bandGrid_self V H D) fun _ hx ↦ le_of_mem_bandGrid V H D hx

theorem bandTime_le (i : ℕ) : bandTime V H D i ≤ H :=
  le_of_mem_bandGrid V H D (gridOf.mem _ i)

theorem bandTime_zero : bandTime V H D 0 = 0 :=
  gridOf.zero_of_mem _ (zero_mem_bandGrid V H D)

/-- On a cell before the last grid time, a band covers the cell exactly when its index range
does. -/
theorem band_cond_iff {i : ℕ} (hi : i < (bandGrid V H D).card - 1) {p : ℝ≥0 × ℝ≥0} {α β : ℕ}
    (hα : α ≤ (bandGrid V H D).card - 1) (hβ : β ≤ (bandGrid V H D).card - 1)
    (hgα : bandTime V H D α = min p.1 H) (hgβ : bandTime V H D β = min p.2 H) :
    (p.1 ≤ bandTime V H D i ∧ bandTime V H D (i + 1) ≤ p.2) ↔ (α ≤ i ∧ i < β) := by
  have hlt := gridOf.lt_succ (bandGrid_nonempty V H D) hi
  have hiH : bandTime V H D (i + 1) ≤ H := bandTime_le V H D _
  have hgi : bandTime V H D i < H := hlt.trans_le hiH
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have : bandTime V H D α ≤ bandTime V H D i := hgα ▸ (min_le_left _ _).trans h1
      exact (gridOf.le_iff _ hα hi.le).mp this
    · have : bandTime V H D (i + 1) ≤ bandTime V H D β := hgβ ▸ le_min h2 hiH
      exact (gridOf.le_iff _ (by omega) hβ).mp this
  · rintro ⟨h1, h2⟩
    have e1 := (gridOf.le_iff (bandGrid_nonempty V H D) hα hi.le).mpr h1
    have e2 := (gridOf.le_iff (bandGrid_nonempty V H D) (by omega : i + 1 ≤ _) hβ).mpr h2
    change bandTime V H D α ≤ bandTime V H D i at e1
    change bandTime V H D (i + 1) ≤ bandTime V H D β at e2
    rw [hgα] at e1
    rw [hgβ] at e2
    refine ⟨?_, e2.trans (min_le_left _ _)⟩
    rcases min_cases p.1 H with ⟨h, -⟩ | ⟨h, -⟩
    · rwa [h] at e1
    · rw [h] at e1
      exact absurd e1 (not_le.mpr hgi)

theorem exists_band_index {j : J} {p : ℝ≥0 × ℝ≥0} (hp : p ∈ (V j).value.support) :
    ∃ α ≤ (bandGrid V H D).card - 1, ∃ β ≤ (bandGrid V H D).card - 1,
      bandTime V H D α = min p.1 H ∧ bandTime V H D β = min p.2 H ∧ α ≤ β := by
  obtain ⟨h1, h2⟩ := mem_bandGrid_band V H D hp
  obtain ⟨α, hα, hgα⟩ := gridOf.exists_eq (bandGrid_nonempty V H D) h1
  obtain ⟨β, hβ, hgβ⟩ := gridOf.exists_eq (bandGrid_nonempty V H D) h2
  refine ⟨α, hα, β, hβ, hgα, hgβ, (gridOf.le_iff (bandGrid_nonempty V H D) hα hβ).mp ?_⟩
  rw [hgα, hgβ]
  exact min_le_min_right _ ((V j).le_of_mem_support_value p hp)

/-- **The elementary integrals at a grid time are the grid sum.** -/
theorem simpleIto_eq_gridSum {k : ℕ} (hk : k ≤ (bandGrid V H D).card - 1) (ω : Ω) :
    ∑ j, simpleIto B j (V j) (bandTime V H D k) ω
      = gridSum B (bandTime V H D) (bandValue V H D) k ω := by
  set g := bandTime V H D
  have hband : ∀ j, ∀ p ∈ (V j).value.support,
      ∑ i ∈ Finset.range k, (if p.1 ≤ g i ∧ g (i + 1) ≤ p.2 then (V j).value p ω else 0)
        * (B j (g (i + 1)) ω - B j (g i) ω)
      = (V j).value p ω * (B j (min p.2 (g k)) ω - B j (min p.1 (g k)) ω) := by
    intro j p hp
    obtain ⟨α, hα, β, hβ, hgα, hgβ, hαβ⟩ := exists_band_index V H D hp
    have hsum : ∑ i ∈ Finset.range k, (if p.1 ≤ g i ∧ g (i + 1) ≤ p.2 then (V j).value p ω
        else 0) * (B j (g (i + 1)) ω - B j (g i) ω)
        = (V j).value p ω * ∑ i ∈ Finset.range k, (if α ≤ i ∧ i < β then
          B j (g (i + 1)) ω - B j (g i) ω else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i < (bandGrid V H D).card - 1 := lt_of_lt_of_le (Finset.mem_range.mp hi) hk
      have hc := band_cond_iff V H D hik hα hβ hgα hgβ
      by_cases h : p.1 ≤ g i ∧ g (i + 1) ≤ p.2
      · rw [ite_eq_left h, ite_eq_left (hc.mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (hc.mpr h')), zero_mul, mul_zero]
    rw [hsum, sum_range_ite_sub (fun i ↦ B j (g i) ω) hαβ k]
    have hm : Monotone g := gridOf.mono (bandGrid_nonempty V H D)
    have hgk : g k ≤ H := bandTime_le V H D k
    have e1 : g (min β k) = min p.2 (g k) := by
      rw [hm.map_min, show g β = min p.2 H from hgβ, min_assoc, min_eq_right hgk]
    have e2 : g (min α k) = min p.1 (g k) := by
      rw [hm.map_min, show g α = min p.1 H from hgα, min_assoc, min_eq_right hgk]
    simp only [e1, e2]
  simp only [simpleIto_apply, Finsupp.sum, gridSum, bandValue, incr, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  exact (Finset.sum_congr rfl fun p hp ↦ hband j p hp).symm

/-- **On a grid cell before the last grid time each simple process is its cell value.** -/
theorem simple_eq_bandValue {i : ℕ} (hi : i < (bandGrid V H D).card - 1) {s : ℝ≥0}
    (hs : s ∈ Set.Ioc (bandTime V H D i) (bandTime V H D (i + 1))) (ω : Ω) (j : J) :
    (V j) s ω = bandValue V H D i ω j := by
  set g := bandTime V H D
  have hs0 : s ≠ 0 := (lt_of_le_of_lt zero_le hs.1).ne'
  have hg1 : g (i + 1) ≤ H := bandTime_le V H D _
  have h := uncurry_eq_sum_bands (V j) (z := (s, ω)) hs0
  change (V j) s ω = _ at h
  rw [h, bandValue]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  obtain ⟨α, hα, β, hβ, hgα, hgβ, -⟩ := exists_band_index V H D hp
  change (Set.Ioc p.1 p.2).indicator (fun _ ↦ (1 : ℝ)) s * (V j).value p ω = _
  have hiff : s ∈ Set.Ioc p.1 p.2 ↔ (p.1 ≤ g i ∧ g (i + 1) ≤ p.2) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · by_contra hc
        push Not at hc
        have hp1 : min p.1 H = p.1 := min_eq_left (h1.le.trans (hs.2.trans hg1))
        have hlt : g i < g α := by change g i < bandTime V H D α; rw [hgα, hp1]; exact hc
        have hαi : i < α := (gridOf.lt_iff (bandGrid_nonempty V H D) hi.le hα).mp hlt
        have hle : g (i + 1) ≤ g α :=
          (gridOf.le_iff (bandGrid_nonempty V H D) (by omega) hα).mpr hαi
        have : g α = p.1 := by change bandTime V H D α = _; rw [hgα, hp1]
        exact absurd (h1.trans_le (hs.2.trans (hle.trans this.le))) (lt_irrefl _)
      · by_contra hc
        push Not at hc
        have hp2 : min p.2 H = p.2 := min_eq_left (hc.le.trans hg1)
        have hlt : g β < g (i + 1) := by
          change bandTime V H D β < g (i + 1); rw [hgβ, hp2]; exact hc
        have hβi : β < i + 1 := (gridOf.lt_iff (bandGrid_nonempty V H D) hβ (by omega)).mp hlt
        have hle : g β ≤ g i :=
          (gridOf.le_iff (bandGrid_nonempty V H D) hβ hi.le).mpr (by omega)
        have : g β = p.2 := by change bandTime V H D β = _; rw [hgβ, hp2]
        exact absurd (hs.1.trans_le h2) (not_lt.mpr (this ▸ hle))
    · rintro ⟨h1, h2⟩
      exact ⟨h1.trans_lt hs.1, hs.2.trans h2⟩
  by_cases hc : p.1 ≤ g i ∧ g (i + 1) ≤ p.2
  · rw [Set.indicator_of_mem (hiff.mpr hc), one_mul, ite_eq_left hc]
  · rw [Set.indicator_of_notMem (fun h ↦ hc (hiff.mp h)), zero_mul, ite_eq_right hc]

/-- **The bracket of the simple processes up to a grid time is the grid bracket.** -/
theorem lintegral_simple_sq {k : ℕ} (hk : k ≤ (bandGrid V H D).card - 1) (ω : Ω) :
    ∫⁻ s in Set.Ioc 0 (bandTime V H D k), ∑ j, ‖(V j) s ω‖ₑ ^ 2
      ∂MathFin.ItoIntegralL2.timeMeasure
      = ENNReal.ofReal (gridBracket (bandTime V H D) (bandValue V H D) k ω) := by
  induction k with
  | zero =>
    simp [bandTime_zero, gridBracket]
  | succ k ih =>
    set g := bandTime V H D
    have hk' : k < (bandGrid V H D).card - 1 := by omega
    have hm : Monotone g := gridOf.mono (bandGrid_nonempty V H D)
    rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ g k) (hm (Nat.le_add_right k 1)),
      lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl), ih hk'.le,
      setLIntegral_congr_fun (g := fun _ ↦ ∑ j, ‖bandValue V H D k ω j‖ₑ ^ 2) measurableSet_Ioc
        (fun s hs ↦ by simp only [simple_eq_bandValue V H D hk' hs ω]), setLIntegral_const,
      MathFin.ItoIntegralL2.timeMeasure_Ioc]
    have hgk : (g k : ℝ) ≤ g (k + 1) := by exact_mod_cast hm (Nat.le_add_right k 1)
    have hb : 0 ≤ gridBracket g (bandValue V H D) k ω :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hm (Nat.le_succ i)))
        (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
    have hsq : ∑ j, ‖bandValue V H D k ω j‖ₑ ^ 2
        = ENNReal.ofReal (∑ j, bandValue V H D k ω j ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ sq_nonneg _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have hsucc : gridBracket g (bandValue V H D) (k + 1) ω = gridBracket g (bandValue V H D) k ω
        + ((g (k + 1) : ℝ) - g k) * ∑ j, bandValue V H D k ω j ^ 2 := Finset.sum_range_succ _ _
    rw [hsq, hsucc, ENNReal.ofReal_add hb
      (mul_nonneg (sub_nonneg.mpr hgk) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)),
      ENNReal.ofReal_mul (sub_nonneg.mpr hgk), mul_comm (ENNReal.ofReal (∑ j, _))]

end Cells

/-- **The exponential bound for simple integrands at finitely many times**: for `λ > 0`, the
chance that `Σⱼ ∫ Vⱼ dBʲ` reaches `a` at some time of `D ⊆ [0,H]` while `∫₀ᴴ Σⱼ Vⱼ² ≤ V'` is at
most `exp(-λa + λ²V'/2)`. -/
theorem simple_exp_bound_finset [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    (V : J → SimpleProcess ℝ ℱ) (H : ℝ≥0) (D : Finset ℝ≥0) (hD : ∀ t ∈ D, t ≤ H) {l : ℝ}
    (hl : 0 < l) (a : ℝ) {V' : ℝ} (hV' : 0 ≤ V') :
    μ.real {ω | (∃ t ∈ D, a ≤ ∑ j, simpleIto B j (V j) t ω) ∧
      ∫⁻ s in Set.Ioc 0 H, ∑ j, ‖(V j) s ω‖ₑ ^ 2 ∂MathFin.ItoIntegralL2.timeMeasure
        ≤ ENNReal.ofReal V'} ≤ Real.exp (-l * a + l ^ 2 * V' / 2) := by
  set n := (bandGrid V H D).card - 1
  refine (measureReal_mono ?_).trans (gridSum_exp_bound hB
    (gridOf.mono (bandGrid_nonempty V H D)) (measurable_bandValue V H D) hl a V' n)
  rintro ω ⟨⟨t, ht, hat⟩, hQ⟩
  refine ⟨?_, ?_⟩
  · have htG : t ∈ bandGrid V H D := by
      simpa [min_eq_left (hD t ht)] using mem_bandGrid_of_mem V H ht
    obtain ⟨k, hk, rfl⟩ := gridOf.exists_eq (bandGrid_nonempty V H D) htG
    exact ⟨k, hk, (simpleIto_eq_gridSum V H D hk ω) ▸ hat⟩
  · rw [← bandTime_last V H D, lintegral_simple_sq V H D le_rfl ω] at hQ
    exact (ENNReal.ofReal_le_ofReal_iff hV').mp hQ

/-- **The exponential bound for simple integrands on the rational grid of `[0,H]`.** -/
theorem simple_exp_bound [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    (V : J → SimpleProcess ℝ ℱ) (H : ℝ≥0) {l : ℝ} (hl : 0 < l) (a : ℝ) {V' : ℝ}
    (hV' : 0 ≤ V') :
    μ {ω | (∃ q : ℚ, a ≤ ∑ j, simpleIto B j (V j) (rationalGridTime H q) ω) ∧
      ∫⁻ s in Set.Ioc 0 H, ∑ j, ‖(V j) s ω‖ₑ ^ 2 ∂MathFin.ItoIntegralL2.timeMeasure
        ≤ ENNReal.ofReal V'} ≤ ENNReal.ofReal (Real.exp (-l * a + l ^ 2 * V' / 2)) := by
  classical
  set Q : Ω → ℝ≥0∞ := fun ω ↦
    ∫⁻ s in Set.Ioc 0 H, ∑ j, ‖(V j) s ω‖ₑ ^ 2 ∂MathFin.ItoIntegralL2.timeMeasure
  let E := fun s : Finset ℚ ↦ {ω | (∃ q ∈ s, a ≤ ∑ j, simpleIto B j (V j) (rationalGridTime H q) ω)
    ∧ Q ω ≤ ENNReal.ofReal V'}
  have hd : Directed (· ⊆ ·) E := by
    intro s t
    refine ⟨s ∪ t, ?_, ?_⟩
    · rintro ω ⟨⟨q, hq, h⟩, hQ⟩
      exact ⟨⟨q, Finset.mem_union_left t hq, h⟩, hQ⟩
    · rintro ω ⟨⟨q, hq, h⟩, hQ⟩
      exact ⟨⟨q, Finset.mem_union_right s hq, h⟩, hQ⟩
  have hu : {ω | (∃ q : ℚ, a ≤ ∑ j, simpleIto B j (V j) (rationalGridTime H q) ω)
      ∧ Q ω ≤ ENNReal.ofReal V'} = ⋃ s, E s := by
    ext ω
    simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨q, hq⟩, hQ⟩
      exact ⟨{q}, ⟨q, Finset.mem_singleton_self q, hq⟩, hQ⟩
    · rintro ⟨s, ⟨q, _, hq⟩, hQ⟩
      exact ⟨⟨q, hq⟩, hQ⟩
  rw [hu, hd.measure_iUnion]
  refine iSup_le fun s ↦ ?_
  have hr := simple_exp_bound_finset hB V H (s.image (rationalGridTime H))
    (fun t ht ↦ by obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp ht; exact min_le_right _ _) hl a hV'
  have hset : {ω | (∃ t ∈ s.image (rationalGridTime H), a ≤ ∑ j, simpleIto B j (V j) t ω) ∧
      Q ω ≤ ENNReal.ofReal V'} = E s := by
    ext ω
    simp [E]
  rw [hset] at hr
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E s))]
  exact ENNReal.ofReal_le_ofReal hr

omit [Fintype J] in
/-- `(a + b)² ≤ (1 + η) a² + (1 + η⁻¹) b²` in `ℝ≥0∞`, for `η > 0`. -/
theorem add_sq_le_eta {η : ℝ≥0} (hη : 0 < η) (a b : ℝ≥0∞) :
    (a + b) ^ 2 ≤ ((1 + η : ℝ≥0) : ℝ≥0∞) * a ^ 2 + ((1 + η⁻¹ : ℝ≥0) : ℝ≥0∞) * b ^ 2 := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp [ENNReal.top_pow]
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp [ENNReal.top_pow]
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  norm_cast
  rw [← NNReal.coe_le_coe]
  push_cast
  have hη' : (0 : ℝ) < η := hη
  have key : 2 * (a : ℝ) * b ≤ η * a ^ 2 + (η : ℝ)⁻¹ * b ^ 2 := by
    have h := sq_nonneg ((η : ℝ) * a - b)
    have h2 : (η : ℝ)⁻¹ * ((η : ℝ) * a - b) ^ 2 = η * a ^ 2 - 2 * a * b + (η : ℝ)⁻¹ * b ^ 2 := by
      field_simp
      ring
    nlinarith [mul_nonneg (inv_nonneg.mpr hη'.le) h]
  nlinarith

/-- The squared size of a vector integrand over `(0, H]` on one path. -/
def sqIntegral (H : ℝ≥0) (F : ℝ≥0 × Ω → J → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ s in Set.Ioc 0 H, ∑ j, ‖F (s, ω) j‖ₑ ^ 2 ∂MathFin.ItoIntegralL2.timeMeasure

theorem sqIntegral_add_le {H : ℝ≥0} {F G : ℝ≥0 × Ω → J → ℝ} (hF : Measurable F)
    (hG : Measurable G) {η : ℝ≥0} (hη : 0 < η) (ω : Ω) :
    sqIntegral H (F + G) ω ≤ ((1 + η : ℝ≥0) : ℝ≥0∞) * sqIntegral H F ω
      + ((1 + η⁻¹ : ℝ≥0) : ℝ≥0∞) * sqIntegral H G ω := by
  have hm : ∀ K : ℝ≥0 × Ω → J → ℝ, Measurable K →
      Measurable fun s : ℝ≥0 ↦ ∑ j, ‖K (s, ω) j‖ₑ ^ 2 := fun K hK ↦
    Finset.measurable_sum _ fun j _ ↦ (((measurable_pi_apply j).comp
      (hK.comp measurable_prodMk_right)).enorm).pow_const 2
  unfold sqIntegral
  rw [← lintegral_const_mul _ (hm F hF), ← lintegral_const_mul _ (hm G hG),
    ← lintegral_add_left ((hm F hF).const_mul _)]
  refine lintegral_mono fun s ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact (pow_le_pow_left₀ zero_le (enorm_add_le _ _) 2).trans (add_sq_le_eta hη _ _)

/-- The mean squared size over `(0, H]` is the cut integral over the integrand space. -/
theorem lintegral_sqIntegral [IsProbabilityMeasure μ] {T H : ℝ≥0} (hH : H ≤ T)
    {F : ℝ≥0 × Ω → J → ℝ} (hF : Measurable[ℱ.predictable] F) :
    ∫⁻ ω, sqIntegral H F ω ∂μ
      = ∫⁻ z in cutSet H, ∑ j, ‖F z j‖ₑ ^ 2 ∂(predMeasure ℱ μ T) := by
  have hg : Measurable[ℱ.predictable] fun z ↦ ∑ j, ‖F z j‖ₑ ^ 2 := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact Finset.measurable_sum _ fun j _ ↦ ((measurable_pi_apply j).comp hF).enorm.pow_const 2
  rw [lintegral_cutSet hg, min_eq_left hH]
  rfl

theorem measurable_sqIntegral {H : ℝ≥0} {F : ℝ≥0 × Ω → J → ℝ} (hF : Measurable F) :
    Measurable (sqIntegral (J := J) H F) := by
  have hg : Measurable fun z : ℝ≥0 × Ω ↦ ∑ j, ‖F z j‖ₑ ^ 2 :=
    Finset.measurable_sum _ fun j _ ↦ ((measurable_pi_apply j).comp hF).enorm.pow_const 2
  exact Measurable.lintegral_prod_left' (μ := MathFin.ItoIntegralL2.timeMeasure.restrict
    (Set.Ioc 0 H)) hg

/-- The squared distance over `(0,H]` of the approximating simple integrands to the integrand has
mean at most `|J| 4⁻ⁿ`. -/
theorem lintegral_sqIntegral_approx_sub [IsProbabilityMeasure μ] {T H : ℝ≥0} (hH : H ≤ T)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (n : ℕ) :
    ∫⁻ ω, sqIntegral H (fun z j ↦ (approx T (f j) n).val z.1 z.2 - f j z) ω ∂μ
      ≤ ENNReal.ofReal (Fintype.card J * (4⁻¹ : ℝ) ^ n) := by
  have hF : Measurable[ℱ.predictable] fun z : ℝ≥0 × Ω ↦ fun j ↦
      (approx T (f j) n).val z.1 z.2 - f j z := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact measurable_pi_iff.mpr fun j ↦
      (approx T (f j) n).val.isStronglyPredictable.measurable.sub
        (Lp.stronglyMeasurable (f j)).measurable
  rw [lintegral_sqIntegral hH hF]
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [lintegral_finsetSum _ fun j _ ↦ by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact ((approx T (f j) n).val.isStronglyPredictable.measurable.sub
      (Lp.stronglyMeasurable (f j)).measurable).enorm.pow_const 2]
  · have hj : ∀ j, ∫⁻ z, ‖(approx T (f j) n).val z.1 z.2 - f j z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)
        ≤ ENNReal.ofReal ((4⁻¹ : ℝ) ^ n) := by
      intro j
      set g := emb μ T (approx T (f j) n) - f j
      have hae : ∀ᵐ z ∂(predMeasure ℱ μ T),
          ‖(approx T (f j) n).val z.1 z.2 - f j z‖ₑ ^ 2 = ‖g z‖ₑ ^ 2 := by
        filter_upwards [Lp.coeFn_sub (emb μ T (approx T (f j) n)) (f j),
          coeFn_emb T (approx T (f j) n)] with z h1 h2
        rw [h1, Pi.sub_apply, h2]
        rfl
      rw [lintegral_congr_ae hae, ← eLpNorm_two_sq (Lp.aestronglyMeasurable g)]
      have hn : ‖g‖ ≤ (2⁻¹ : ℝ) ^ n := approx_spec T (f j) n
      have h1 : eLpNorm g 2 (predMeasure ℱ μ T) = ENNReal.ofReal ‖g‖ := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g)]
      rw [h1, ← ENNReal.ofReal_pow (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖g‖ ^ 2 ≤ ((2⁻¹ : ℝ) ^ n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
        _ = (4⁻¹ : ℝ) ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    calc ∑ j, ∫⁻ z, ‖(approx T (f j) n).val z.1 z.2 - f j z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)
        ≤ ∑ _j : J, ENNReal.ofReal ((4⁻¹ : ℝ) ^ n) := Finset.sum_le_sum fun j _ ↦ hj j
      _ = ENNReal.ofReal (Fintype.card J * (4⁻¹ : ℝ) ^ n) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- **The exponential bound for the multi-source integral, on the event of a bounded bracket.**
On one filtration carrying several Brownian sources, for a predictable integrand `f` in `L²` on
`[0,T]`, a horizon `H ≤ T`, `λ > 0`, a level `a` and `V ≥ 0`: the chance that `Σⱼ ∫₀ᵗ fⱼ dBʲ`
reaches `a` by `H` while `∫₀ᴴ Σⱼ fⱼ² ds ≤ V` is at most `exp(-λa + λ²V/2)`. -/
theorem itoVecCont_exp_bound [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) {T : ℝ≥0}
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) {H : ℝ≥0} (hH : H ≤ T) {σ : ℝ} (hσ : |σ| = 1) {l : ℝ}
    (hl : 0 < l) (a : ℝ) {V : ℝ} (hV : 0 ≤ V) :
    μ {ω | (∃ t ≤ H, a ≤ σ * itoVecCont B T f t ω) ∧
      sqIntegral H (fun z j ↦ f j z) ω ≤ ENNReal.ofReal V}
      ≤ ENNReal.ofReal (Real.exp (-l * a + l ^ 2 * V / 2)) := by
  classical
  set E := {ω | (∃ t ≤ H, a ≤ σ * itoVecCont B T f t ω) ∧
    sqIntegral H (fun z j ↦ f j z) ω ≤ ENNReal.ofReal V}
  set Vn : ℕ → J → SimpleProcess ℝ ℱ := fun n j ↦ (approx T (f j) n).val
  set Qf : Ω → ℝ≥0∞ := sqIntegral H (fun z j ↦ f j z)
  have hfm : Measurable fun z : ℝ≥0 × Ω ↦ fun j ↦ f j z := measurable_pi_iff.mpr fun j ↦
    ((Lp.stronglyMeasurable (f j)).measurable).mono ℱ.predictable_le_prod le_rfl
  have hVm : ∀ n, Measurable fun z : ℝ≥0 × Ω ↦ fun j ↦ Vn n j z.1 z.2 := fun n ↦
    measurable_pi_iff.mpr fun j ↦ ((Vn n j).isStronglyPredictable.measurable).mono
      ℱ.predictable_le_prod le_rfl
  -- the bound for given `ε, η > 0`
  have key : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0, 0 < η →
      μ E ≤ ENNReal.ofReal (Real.exp (-l * (a - ε) + l ^ 2 * ((1 + η) * V + η + η ^ 2) / 2)) := by
    intro ε hε η hη
    set δ : ℝ := (η : ℝ) ^ 2
    have hδ : 0 < δ := by positivity
    set V'' : ℝ := (1 + η) * V + η + η ^ 2
    have hV'' : 0 ≤ V'' := by positivity
    set c := Real.exp (-l * (a - ε) + l ^ 2 * V'' / 2)
    set A : ℕ → Set Ω := fun n ↦ {ω | (∃ q : ℚ, a - ε ≤ ∑ j, simpleIto B j (σ • Vn n j)
      (rationalGridTime H q) ω) ∧ Qf ω ≤ ENNReal.ofReal V}
    set Dn : ℕ → Ω → ℝ≥0∞ := fun n ↦ sqIntegral H (fun z j ↦ Vn n j z.1 z.2 - f j z)
    -- (a) each `A n` is within the simple bound and a small set
    have hA : ∀ n, μ (A n) ≤ ENNReal.ofReal c
        + ENNReal.ofReal (Fintype.card J * (4⁻¹ : ℝ) ^ n / δ) := by
      intro n
      have hsub : A n ⊆ {ω | (∃ q : ℚ, a - ε ≤ ∑ j, simpleIto B j (σ • Vn n j)
          (rationalGridTime H q) ω) ∧ sqIntegral H (fun z j ↦ (σ • Vn n j) z.1 z.2) ω
            ≤ ENNReal.ofReal V''} ∪ {ω | ENNReal.ofReal δ ≤ Dn n ω} := by
        rintro ω ⟨hq, hQ⟩
        by_cases hD : ENNReal.ofReal δ ≤ Dn n ω
        · exact Or.inr hD
        refine Or.inl ⟨hq, ?_⟩
        push Not at hD
        have hsplit : ((fun z j ↦ f j z) + ((fun z : ℝ≥0 × Ω ↦ fun j ↦ Vn n j z.1 z.2)
            - fun z j ↦ f j z)) = fun z : ℝ≥0 × Ω ↦ fun j ↦ Vn n j z.1 z.2 := by
          funext z j; simp
        have hle0 := sqIntegral_add_le (H := H) hfm ((hVm n).sub hfm) hη ω
        rw [hsplit] at hle0
        have hle : sqIntegral H (fun z j ↦ Vn n j z.1 z.2) ω
            ≤ ((1 + η : ℝ≥0) : ℝ≥0∞) * Qf ω + ((1 + η⁻¹ : ℝ≥0) : ℝ≥0∞) * Dn n ω := hle0
        have hsm : sqIntegral H (fun z j ↦ (σ • Vn n j) z.1 z.2) ω
            = sqIntegral H (fun z j ↦ Vn n j z.1 z.2) ω := by
          unfold sqIntegral
          refine lintegral_congr fun r ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [SimpleProcess.coe_smul, Pi.smul_apply, smul_eq_mul]
          rw [enorm_mul, Real.enorm_eq_ofReal_abs σ, hσ, ENNReal.ofReal_one, one_mul]
        rw [hsm]
        refine hle.trans ?_
        have h1 : ((1 + η⁻¹ : ℝ≥0) : ℝ≥0∞) * Dn n ω ≤ ENNReal.ofReal ((1 + η⁻¹ : ℝ≥0) * δ) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
          exact mul_le_mul_right hD.le _
        have h2 : ((1 + η : ℝ≥0) : ℝ≥0∞) * Qf ω ≤ ENNReal.ofReal ((1 + η : ℝ≥0) * V) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
          exact mul_le_mul_right hQ _
        refine (add_le_add h2 h1).trans ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        have hη' : (η : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hη).ne'
        simp only [V'', δ, NNReal.coe_add, NNReal.coe_one, NNReal.coe_inv]
        field_simp
        ring
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
      · exact simple_exp_bound hB (fun j ↦ σ • Vn n j) H hl (a - ε) hV''
      · have hDm : AEMeasurable (Dn n) μ := (measurable_sqIntegral ((hVm n).sub hfm)).aemeasurable
        have hM := mul_meas_ge_le_lintegral₀ hDm (ENNReal.ofReal δ)
        have hI := lintegral_sqIntegral_approx_sub (μ := μ) hH f n
        have hδ' : ENNReal.ofReal δ ≠ 0 := by simpa using hδ
        rw [ENNReal.ofReal_div_of_pos hδ]
        rw [ENNReal.le_div_iff_mul_le (Or.inl hδ') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
        exact hM.trans hI
    -- (b) the event lies, almost surely, eventually in every `A n`
    have hev : E ≤ᵐ[μ] ⋃ N : ℕ, ⋂ n ≥ N, A n := by
      filter_upwards [ae_all_iff.mpr fun j ↦ ae_tendstoUniformlyOn hB j T (f j)] with ω hω hE
      obtain ⟨⟨t₀, ht₀, hat₀⟩, hQ⟩ := hE
      have hcont : Continuous fun t ↦ σ * itoVecCont B T f t ω := by
        refine continuous_const.mul (continuous_finsetSum _ fun j _ ↦ ?_)
        exact (hω j).2.comp_continuous (continuous_id.min continuous_const)
          (fun t ↦ Set.mem_Iic.mpr (min_le_right t T))
      obtain ⟨q, hq⟩ := (continuous_crossing_rational_grid hcont H (a - ε / 2)).mp
        ⟨t₀, ht₀, by linarith⟩
      have hqT : rationalGridTime H q ≤ T := (min_le_right _ _).trans hH
      have htend0 : Tendsto (fun n ↦ ∑ j, simpleIto B j (Vn n j) (rationalGridTime H q) ω)
          atTop (𝓝 (itoVecCont B T f (rationalGridTime H q) ω)) := by
        refine tendsto_finsetSum _ fun j _ ↦ ?_
        rw [itoCont, min_eq_left hqT]
        exact (hω j).1.tendsto_at (Set.mem_Iic.mpr hqT)
      have hsm : ∀ n, ∑ j, simpleIto B j (σ • Vn n j) (rationalGridTime H q) ω
          = σ * ∑ j, simpleIto B j (Vn n j) (rationalGridTime H q) ω := fun n ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [simpleIto_smul]; rfl
      have htend : Tendsto (fun n ↦ ∑ j, simpleIto B j (σ • Vn n j) (rationalGridTime H q) ω)
          atTop (𝓝 (σ * itoVecCont B T f (rationalGridTime H q) ω)) := by
        simp_rw [hsm]
        exact htend0.const_mul σ
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (htend.eventually (lt_mem_nhds (show a - ε < σ * itoVecCont B T f
          (rationalGridTime H q) ω by linarith)))
      exact Set.mem_iUnion.mpr ⟨N, Set.mem_iInter₂.mpr fun n hn ↦ ⟨⟨q, (hN n hn).le⟩, hQ⟩⟩
    -- (c) every intersection is within the bound
    have hI : ∀ N : ℕ, μ (⋂ n ≥ N, A n) ≤ ENNReal.ofReal c := by
      intro N
      have hle : ∀ n ≥ N, μ (⋂ n ≥ N, A n) ≤ ENNReal.ofReal c
          + ENNReal.ofReal (Fintype.card J * (4⁻¹ : ℝ) ^ n / δ) := fun n hn ↦
        (measure_mono (Set.biInter_subset_of_mem hn)).trans (hA n)
      have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal c
          + ENNReal.ofReal (Fintype.card J * (4⁻¹ : ℝ) ^ n / δ)) atTop
          (𝓝 (ENNReal.ofReal c + ENNReal.ofReal 0)) := by
        refine tendsto_const_nhds.add (ENNReal.tendsto_ofReal ?_)
        have h0 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 4⁻¹)
          (by norm_num)).const_mul (Fintype.card J : ℝ)).div_const δ
        simpa using h0
      rw [ENNReal.ofReal_zero, add_zero] at htend
      exact ge_of_tendsto htend (eventually_atTop.mpr ⟨N, hle⟩)
    have hmono : Monotone fun N : ℕ ↦ ⋂ n ≥ N, A n := fun N M hNM ↦
      Set.biInter_subset_biInter_left fun n hn ↦ le_trans hNM hn
    calc μ E ≤ μ (⋃ N : ℕ, ⋂ n ≥ N, A n) := measure_mono_ae hev
      _ = ⨆ N : ℕ, μ (⋂ n ≥ N, A n) := hmono.directed_le.measure_iUnion
      _ ≤ ENNReal.ofReal c := iSup_le hI
  -- the limit `ε, η → 0`
  set r : ℕ → ℝ≥0 := fun m ↦ ⟨1 / ((m : ℝ) + 1), by positivity⟩
  have hr0 : ∀ m, 0 < r m := fun m ↦ by
    change (0 : ℝ) < 1 / ((m : ℝ) + 1)
    positivity
  have hrt : Tendsto (fun m ↦ ((r m : ℝ≥0) : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun m ↦ ENNReal.ofReal (Real.exp (-l * (a - r m)
      + l ^ 2 * ((1 + (r m : ℝ)) * V + r m + (r m : ℝ) ^ 2) / 2))) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-l * a + l ^ 2 * V / 2)))) := by
    refine ENNReal.tendsto_ofReal (Real.continuous_exp.continuousAt.tendsto.comp ?_)
    have h := ((((tendsto_const_nhds (x := a)).sub hrt).const_mul (-l)).add
      ((((tendsto_const_nhds (x := (1 : ℝ))).add hrt).mul_const V).add hrt |>.add
        (hrt.pow 2) |>.const_mul (l ^ 2) |>.div_const 2))
    simpa using h
  exact ge_of_tendsto hlim (Eventually.of_forall fun m ↦ by
    simpa using key (r m) (hr0 m) (r m) (hr0 m))

/-- **The two-sided exponential bound, on the event of a bounded bracket**: for `a, V > 0`, the
chance that `|Σⱼ ∫₀ᵗ fⱼ dBʲ|` reaches `a` by `H ≤ T` while `∫₀ᴴ Σⱼ fⱼ² ds ≤ V` is at most
`2 exp(-a²/(2V))`. -/
theorem itoVecCont_exp_bound_abs [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    {T : ℝ≥0} (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) {H : ℝ≥0} (hH : H ≤ T) {a V : ℝ}
    (ha : 0 < a) (hV : 0 < V) :
    μ {ω | (∃ t ≤ H, a ≤ |itoVecCont B T f t ω|) ∧
      sqIntegral H (fun z j ↦ f j z) ω ≤ ENNReal.ofReal V}
      ≤ ENNReal.ofReal (2 * Real.exp (-a ^ 2 / (2 * V))) := by
  have hl : 0 < a / V := div_pos ha hV
  have hexp : -(a / V) * a + (a / V) ^ 2 * V / 2 = -a ^ 2 / (2 * V) := by
    field_simp
    ring
  have h1 := itoVecCont_exp_bound hB f hH (σ := 1) (by simp) hl a hV.le
  have h2 := itoVecCont_exp_bound hB f hH (σ := -1) (by simp) hl a hV.le
  rw [hexp] at h1 h2
  have hsub : {ω | (∃ t ≤ H, a ≤ |itoVecCont B T f t ω|) ∧
      sqIntegral H (fun z j ↦ f j z) ω ≤ ENNReal.ofReal V}
      ⊆ {ω | (∃ t ≤ H, a ≤ 1 * itoVecCont B T f t ω) ∧
          sqIntegral H (fun z j ↦ f j z) ω ≤ ENNReal.ofReal V}
        ∪ {ω | (∃ t ≤ H, a ≤ -1 * itoVecCont B T f t ω) ∧
          sqIntegral H (fun z j ↦ f j z) ω ≤ ENNReal.ofReal V} := by
    rintro ω ⟨⟨t, ht, hat⟩, hQ⟩
    rcases le_or_gt 0 (itoVecCont B T f t ω) with h | h
    · exact Or.inl ⟨⟨t, ht, by rwa [one_mul, ← abs_of_nonneg h]⟩, hQ⟩
    · exact Or.inr ⟨⟨t, ht, by rwa [neg_one_mul, ← abs_of_neg h]⟩, hQ⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  exact add_le_add h1 h2

end ItoFiltration

end
end MindFormal
