/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
set_option linter.style.header false

/-! **The finite Baire classes of maps** (P3-12 §1, P3-61 C.1). Between topological spaces, a map
is of class `0` when it is continuous and of class `k + 1` when it is the pointwise limit of a
sequence of maps of class `k`. A class only grows with `k`; it is kept under composition with a
continuous map on either side, under pairing and finite products, and a map of class `a` after a
map of class `k` is of class `a + k`. On a metric space a lower semicontinuous real function
bounded below, and the indicator of a closed or of an open set, are of class one. Into a
metrizable Borel space every finite-class map is Borel. **The expectation lemma**: if a random
element `Ψ z` of a Borel space has measurable sections and is continuous in `z` off one null set,
then `z ↦ 𝔼 F(Ψ z)` has the class of any `[0, 1]`-valued finite-class `F`; one deterministic tree
of approximants of `F`, each node clipped to `[0, 1]`, serves every sample. -/

namespace MindFormal.A1067NativeFlowKernel
noncomputable section
open Set Filter Topology MeasureTheory

variable {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]

/-- **Baire class `k`**: class `0` is the continuous maps, class `k + 1` the pointwise limits of
sequences of class-`k` maps. -/
def BaireClass : ℕ → (X → Y) → Prop
  | 0, f => Continuous f
  | k + 1, f => ∃ g : ℕ → X → Y, (∀ n, BaireClass k (g n)) ∧
      ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x))

theorem baireClass_zero {f : X → Y} : BaireClass 0 f ↔ Continuous f := Iff.rfl

theorem baireClass_succ {k : ℕ} {f : X → Y} :
    BaireClass (k + 1) f ↔ ∃ g : ℕ → X → Y, (∀ n, BaireClass k (g n)) ∧
      ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) := Iff.rfl

theorem BaireClass.succ {k : ℕ} {f : X → Y} (hf : BaireClass k f) : BaireClass (k + 1) f :=
  ⟨fun _ ↦ f, fun _ ↦ hf, fun _ ↦ tendsto_const_nhds⟩

theorem BaireClass.mono {k m : ℕ} {f : X → Y} (hf : BaireClass k f) (hkm : k ≤ m) :
    BaireClass m f := by
  induction hkm with
  | refl => exact hf
  | step _ ih => exact ih.succ

theorem BaireClass.of_continuous {f : X → Y} (hf : Continuous f) (k : ℕ) : BaireClass k f :=
  BaireClass.mono (k := 0) hf (Nat.zero_le k)

theorem baireClass_const (k : ℕ) (y : Y) : BaireClass k (fun _ : X ↦ y) :=
  BaireClass.of_continuous continuous_const k

/-- A continuous map after a class-`k` map is of class `k`. -/
theorem BaireClass.comp_left {k : ℕ} {h : Y → W} (hh : Continuous h) :
    ∀ {f : X → Y}, BaireClass k f → BaireClass k (h ∘ f) := by
  induction k with
  | zero => exact fun hf ↦ hh.comp hf
  | succ k ih =>
    rintro f ⟨g, hg, hlim⟩
    exact ⟨fun n ↦ h ∘ g n, fun n ↦ ih (hg n),
      fun x ↦ (hh.tendsto (f x)).comp (hlim x)⟩

/-- A class-`k` map after a continuous map is of class `k`. -/
theorem BaireClass.comp_right {k : ℕ} {g : W → X} (hg : Continuous g) :
    ∀ {f : X → Y}, BaireClass k f → BaireClass k (f ∘ g) := by
  induction k with
  | zero => exact fun hf ↦ hf.comp hg
  | succ k ih =>
    rintro f ⟨u, hu, hlim⟩
    exact ⟨fun n ↦ u n ∘ g, fun n ↦ ih (hu n), fun x ↦ hlim (g x)⟩

/-- **Composition adds classes**: a class-`a` map after a class-`k` map is of class `a + k`. -/
theorem BaireClass.comp {a k : ℕ} {g : X → Y} (hg : BaireClass k g) :
    ∀ {f : Y → W}, BaireClass a f → BaireClass (a + k) (f ∘ g) := by
  induction a with
  | zero => intro f hf; rw [zero_add]; exact hg.comp_left hf
  | succ a ih =>
    rintro f ⟨u, hu, hlim⟩
    rw [Nat.add_right_comm]
    exact ⟨fun n ↦ u n ∘ g, fun n ↦ ih (hu n), fun x ↦ hlim (g x)⟩

/-- **Pairing** keeps the class. -/
theorem BaireClass.prodMk {k : ℕ} :
    ∀ {f : X → Y} {g : X → W}, BaireClass k f → BaireClass k g →
      BaireClass k (fun x ↦ (f x, g x)) := by
  induction k with
  | zero => exact fun hf hg ↦ Continuous.prodMk hf hg
  | succ k ih =>
    rintro f g ⟨u, hu, hul⟩ ⟨v, hv, hvl⟩
    exact ⟨fun n x ↦ (u n x, v n x), fun n ↦ ih (hu n) (hv n),
      fun x ↦ (hul x).prodMk_nhds (hvl x)⟩

/-- **Finite products** keep the class. -/
theorem BaireClass.pi {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)] {k : ℕ} :
    ∀ {f : ∀ i, X → Z i}, (∀ i, BaireClass k (f i)) → BaireClass k (fun x i ↦ f i x) := by
  induction k with
  | zero => exact fun hf ↦ continuous_pi hf
  | succ k ih =>
    intro f hf
    choose u hu hul using hf
    exact ⟨fun n x i ↦ u i n x, fun n ↦ ih (fun i ↦ hu i n),
      fun x ↦ tendsto_pi_nhds.mpr fun i ↦ hul i x⟩

/-- A coordinate of a class-`k` map into a product is of class `k`. -/
theorem BaireClass.apply {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)] {k : ℕ}
    {f : X → ∀ i, Z i} (hf : BaireClass k f) (i : ι) : BaireClass k (fun x ↦ f x i) :=
  hf.comp_left (continuous_apply i)

theorem BaireClass.fst {k : ℕ} {f : X → Y × W} (hf : BaireClass k f) :
    BaireClass k (fun x ↦ (f x).1) := hf.comp_left continuous_fst

theorem BaireClass.snd {k : ℕ} {f : X → Y × W} (hf : BaireClass k f) :
    BaireClass k (fun x ↦ (f x).2) := hf.comp_left continuous_snd

/-- A continuous binary operation of two class-`k` maps is of class `k`. -/
theorem BaireClass.binop {Z : Type*} [TopologicalSpace Z] {k : ℕ} {op : Y → W → Z}
    (hop : Continuous fun p : Y × W ↦ op p.1 p.2) {f : X → Y} {g : X → W}
    (hf : BaireClass k f) (hg : BaireClass k g) : BaireClass k (fun x ↦ op (f x) (g x)) :=
  (hf.prodMk hg).comp_left hop

/-- A limit of class-`k` maps is of class `k + 1`. -/
theorem BaireClass.of_tendsto {k : ℕ} {f : X → Y} {g : ℕ → X → Y} (hg : ∀ n, BaireClass k (g n))
    (hlim : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x))) : BaireClass (k + 1) f :=
  ⟨g, hg, hlim⟩

section Real

variable {k : ℕ} {f g : X → ℝ}

theorem BaireClass.add (hf : BaireClass k f) (hg : BaireClass k g) :
    BaireClass k (fun x ↦ f x + g x) := hf.binop continuous_add hg

theorem BaireClass.sub (hf : BaireClass k f) (hg : BaireClass k g) :
    BaireClass k (fun x ↦ f x - g x) := hf.binop continuous_sub hg

theorem BaireClass.mul (hf : BaireClass k f) (hg : BaireClass k g) :
    BaireClass k (fun x ↦ f x * g x) := hf.binop continuous_mul hg

theorem BaireClass.maxOf (hf : BaireClass k f) (hg : BaireClass k g) :
    BaireClass k (fun x ↦ max (f x) (g x)) := hf.binop continuous_max hg

theorem BaireClass.minOf (hf : BaireClass k f) (hg : BaireClass k g) :
    BaireClass k (fun x ↦ min (f x) (g x)) := hf.binop continuous_min hg

theorem BaireClass.const_sub (hf : BaireClass k f) (c : ℝ) :
    BaireClass k (fun x ↦ c - f x) := (baireClass_const k c).sub hf

/-- A finite product of class-`k` real maps is of class `k`. -/
theorem BaireClass.finset_prod {ι : Type*} (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, BaireClass k (f i)) : BaireClass k (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using baireClass_const k (1 : ℝ)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- A finite sum of class-`k` real maps is of class `k`. -/
theorem BaireClass.finset_sum {ι : Type*} (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, BaireClass k (f i)) : BaireClass k (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using baireClass_const k (0 : ℝ)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The `[0, 1]` clipping keeps the class. -/
theorem BaireClass.clip (hf : BaireClass k f) :
    BaireClass k (fun x ↦ Max.max 0 (Min.min 1 (f x))) :=
  hf.comp_left (f := f) (h := fun t : ℝ ↦ Max.max 0 (Min.min 1 t)) (by fun_prop)

end Real

section Metric

variable {M : Type*} [PseudoMetricSpace M] [Nonempty M]

/-- The inf-convolution approximant `x ↦ inf_y (h y + n d(x, y))` of a function bounded below. -/
def infConv (h : M → ℝ) (n : ℕ) (x : M) : ℝ := ⨅ y, (h y + n * dist x y)

omit [Nonempty M] in
theorem infConv_bdd {h : M → ℝ} {b : ℝ} (hb : ∀ y, b ≤ h y) (n : ℕ) (x : M) :
    BddBelow (range fun y ↦ h y + n * dist x y) :=
  ⟨b, by rintro _ ⟨y, rfl⟩; nlinarith [hb y, dist_nonneg (x := x) (y := y),
    (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩

omit [Nonempty M] in
theorem infConv_le {h : M → ℝ} {b : ℝ} (hb : ∀ y, b ≤ h y) (n : ℕ) (x : M) :
    infConv h n x ≤ h x :=
  (ciInf_le (infConv_bdd hb n x) x).trans (by simp)

theorem le_infConv {h : M → ℝ} {b : ℝ} (hb : ∀ y, b ≤ h y) (n : ℕ) (x : M) :
    b ≤ infConv h n x :=
  le_ciInf fun y : M ↦ by nlinarith [hb y, dist_nonneg (x := x) (y := y),
    (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem lipschitz_infConv {h : M → ℝ} {b : ℝ} (hb : ∀ y, b ≤ h y) (n : ℕ) :
    LipschitzWith (n : NNReal) (infConv h n) := by
  refine LipschitzWith.of_le_add_mul (n : NNReal) fun x x' ↦ ?_
  have key : infConv h n x - n * dist x x' ≤ infConv h n x' := by
    refine le_ciInf fun y : M ↦ ?_
    have h1 : infConv h n x ≤ h y + n * dist x y := ciInf_le (infConv_bdd hb n x) y
    have h2 : dist x y ≤ dist x x' + dist x' y := dist_triangle _ _ _
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  push_cast
  linarith

theorem infConv_mono {h : M → ℝ} {b : ℝ} (hb : ∀ y, b ≤ h y) (x : M) :
    Monotone fun n ↦ infConv h n x := by
  intro m n hmn
  refine le_ciInf fun y : M ↦ (ciInf_le (infConv_bdd hb m x) y).trans ?_
  have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
  nlinarith [dist_nonneg (x := x) (y := y)]

/-- The inf-convolutions of a lower semicontinuous function bounded below increase to it. -/
theorem tendsto_infConv {h : M → ℝ} {b : ℝ} (hb : ∀ y, b ≤ h y) (hh : LowerSemicontinuous h)
    (x : M) : Tendsto (fun n ↦ infConv h n x) atTop (𝓝 (h x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ y, dist y x < δ → h x - ε / 2 < h y := by
    have := hh x (h x - ε / 2) (by linarith)
    rw [Metric.eventually_nhds_iff] at this
    exact this
  obtain ⟨N, hN⟩ := exists_nat_gt ((h x - b) / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hup := infConv_le hb n x
  have hlow : h x - ε / 2 ≤ infConv h n x := by
    refine le_ciInf fun y : M ↦ ?_
    rcases lt_or_ge (dist y x) δ with hy | hy
    · have := hball y hy
      nlinarith [dist_nonneg (x := x) (y := y), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      have hd : δ ≤ dist x y := by rwa [dist_comm]
      have h1 : (h x - b) / δ * δ = h x - b := div_mul_cancel₀ _ hδ.ne'
      have h2 : (h x - b) ≤ n * dist x y := by
        calc h x - b = (h x - b) / δ * δ := h1.symm
          _ ≤ n * δ := by
            apply mul_le_mul_of_nonneg_right _ hδ.le
            linarith
          _ ≤ n * dist x y := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n)
      linarith [hb y]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **A lower semicontinuous real function bounded below is of class one.** -/
theorem baireClass_one_of_lsc {h : M → ℝ} (hh : LowerSemicontinuous h) {b : ℝ}
    (hb : ∀ y, b ≤ h y) : BaireClass 1 h :=
  ⟨infConv h, fun n ↦ (lipschitz_infConv hb n).continuous, tendsto_infConv hb hh⟩

omit [Nonempty M] in
/-- **The indicator of a closed set is of class one.** -/
theorem baireClass_indicator_closed {F : Set M} (hF : IsClosed F) :
    BaireClass 1 (F.indicator fun _ ↦ (1 : ℝ)) := by
  rcases F.eq_empty_or_nonempty with he | hne
  · subst he
    simpa using baireClass_const (X := M) 1 (0 : ℝ)
  refine ⟨fun n x ↦ max 0 (1 - (n + 1) * Metric.infDist x F), fun n ↦ ?_, fun x ↦ ?_⟩
  · change Continuous _
    fun_prop
  change Tendsto (fun n : ℕ ↦ max 0 (1 - ((n : ℝ) + 1) * Metric.infDist x F)) atTop _
  by_cases hx : x ∈ F
  · rw [indicator_of_mem hx, Metric.infDist_zero_of_mem hx]
    simp
  · rw [indicator_of_notMem hx]
    have hpos : 0 < Metric.infDist x F := (hF.notMem_iff_infDist_pos hne).mp hx
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x F)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    have : 1 ≤ ((n : ℝ) + 1) * Metric.infDist x F := by
      have := (div_lt_iff₀ hpos).mp hN
      nlinarith
    symm
    exact max_eq_left (by linarith)

omit [Nonempty M] in
/-- **The indicator of an open set is of class one.** -/
theorem baireClass_indicator_open {U : Set M} (hU : IsOpen U) :
    BaireClass 1 (U.indicator fun _ ↦ (1 : ℝ)) := by
  have h := (baireClass_indicator_closed hU.isClosed_compl).const_sub 1
  have he : (fun x ↦ 1 - Uᶜ.indicator (fun _ ↦ (1 : ℝ)) x) = U.indicator fun _ ↦ (1 : ℝ) := by
    funext x; by_cases hx : x ∈ U <;> simp [hx]
  rwa [he] at h

end Metric

section Measurable

variable [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace.PseudoMetrizableSpace Y]

omit [OpensMeasurableSpace X] in
/-- **Finite-class maps into a metrizable Borel space are Borel.** -/
theorem BaireClass.measurable [OpensMeasurableSpace X] {k : ℕ} :
    ∀ {f : X → Y}, BaireClass k f → Measurable f := by
  induction k with
  | zero => exact fun hf ↦ Continuous.measurable hf
  | succ k ih =>
    rintro f ⟨g, hg, hlim⟩
    exact measurable_of_tendsto_metrizable (fun n ↦ ih (hg n)) (tendsto_pi_nhds.mpr hlim)

end Measurable

section Expectation

variable {Z E Ω : Type*} [TopologicalSpace Z] [FirstCountableTopology Z] [TopologicalSpace E]
  [MeasurableSpace E]
  [OpensMeasurableSpace E] [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- **The expectation lemma** (P3-61 (C1)). If the random element `Ψ z` has measurable sections
and is continuous in `z` off one common null set, then for every `[0, 1]`-valued `F` of class `k`,
`z ↦ 𝔼 F(Ψ z)` is of class `k`. -/
theorem baireClass_integral {Ψ : Z → Ω → E} (hΨm : ∀ z, Measurable (Ψ z))
    (hΨc : ∀ᵐ ω ∂μ, Continuous fun z ↦ Ψ z ω) :
    ∀ (k : ℕ) {F : E → ℝ}, BaireClass k F → (∀ e, F e ∈ Icc (0 : ℝ) 1) →
      BaireClass k (fun z ↦ ∫ ω, F (Ψ z ω) ∂μ) := by
  intro k
  induction k with
  | zero =>
    intro F hF hF01
    refine continuous_of_dominated (bound := fun _ ↦ 1)
      (fun z ↦ (hF.measurable.comp (hΨm z)).aestronglyMeasurable)
      (fun z ↦ .of_forall fun ω ↦ ?_) (integrable_const _) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (hF01 _).1]; exact (hF01 _).2
    · filter_upwards [hΨc] with ω hω using Continuous.comp (f := fun z ↦ Ψ z ω) hF hω
  | succ k ih =>
    rintro F ⟨g, hg, hlim⟩ hF01
    set g' : ℕ → E → ℝ := fun n e ↦ max 0 (min 1 (g n e))
    have hg'01 : ∀ n e, g' n e ∈ Icc (0 : ℝ) 1 := fun n e ↦
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hg'lim : ∀ e, Tendsto (fun n ↦ g' n e) atTop (𝓝 (F e)) := by
      intro e
      have hc : Continuous fun t : ℝ ↦ max 0 (min 1 t) := by fun_prop
      have := (hc.tendsto (F e)).comp (hlim e)
      rwa [show max 0 (min 1 (F e)) = F e by
        rw [min_eq_right (hF01 e).2, max_eq_right (hF01 e).1]] at this
    refine ⟨fun n z ↦ ∫ ω, g' n (Ψ z ω) ∂μ, fun n ↦ ih (hg n).clip (hg'01 n), fun z ↦ ?_⟩
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun n ↦ (((hg n).clip).measurable.comp (hΨm z)).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ .of_forall fun ω ↦ ?_) (.of_forall fun ω ↦ hg'lim _)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg'01 _ _).1]; exact (hg'01 _ _).2

end Expectation

end
end MindFormal.A1067NativeFlowKernel
