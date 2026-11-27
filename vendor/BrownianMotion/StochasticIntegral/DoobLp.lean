/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Thomas Zhu
Modified for MindFormal (2026-10-06): ported to its pinned Lean and Mathlib; see NOTICE.
-/
module

public import BrownianMotion.Auxiliary.Martingale
public import BrownianMotion.StochasticIntegral.Cadlag
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Doob's Lᵖ inequality

-/

@[expose] public section

open MeasureTheory Filter Finset Function TopologicalSpace
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-- `∫ t in (0, a], t ^ (p - 2) = a ^ (p - 1) / (p - 1)` for `p > 1`, as a lower integral. -/
lemma lintegral_Ioc_rpow_sub_two {p : ℝ} (hp : 1 < p) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ t in Set.Ioc 0 a, ENNReal.ofReal (t ^ (p - 2)) = ENNReal.ofReal (a ^ (p - 1) / (p - 1)) := by
  have hr : -1 < p - 2 := by linarith
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).1
      (intervalIntegral.intervalIntegrable_rpow' hr))
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht ↦
      Real.rpow_nonneg ht.1.le _)),
    ← intervalIntegral.integral_of_le ha, integral_rpow (Or.inl hr),
    show p - 2 + 1 = p - 1 by ring, Real.zero_rpow (by linarith : p - 1 ≠ 0), sub_zero]

/-- Doob's step from the weak-type inequality to the strong one, for a bounded function: if
`t · P(t ≤ h) ≤ ∫_{t ≤ h} f` for every `t > 0`, then `∫ h ^ p ≤ (p / (p - 1)) ^ p ∫ f ^ p`. -/
lemma lintegral_rpow_le_of_weak_of_bounded {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {f h : Ω → ℝ} (hf : Measurable f) (hh : Measurable h) (hf0 : 0 ≤ f)
    (hh0 : 0 ≤ h) {N : ℝ} (hhN : ∀ ω, h ω ≤ N)
    (hweak : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal t * P {ω | t ≤ h ω} ≤ ∫⁻ ω in {ω | t ≤ h ω}, ENNReal.ofReal (f ω) ∂P)
    {p : ℝ} (hp : 1 < p) :
    ∫⁻ ω, ENNReal.ofReal (h ω ^ p) ∂P
      ≤ ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ ω, ENNReal.ofReal (f ω ^ p) ∂P := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  set A := ∫⁻ ω, ENNReal.ofReal (h ω ^ p) ∂P with hA
  set B := ∫⁻ ω, ENNReal.ofReal (f ω ^ p) ∂P with hB
  have hA_top : A ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal (N ^ p) ∂P) ?_ ?_
    · rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    · exact lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (hh0 ω) (hhN ω) hp0.le)
  -- the layer cake, the weak inequality, and Tonelli
  have hjoint : Measurable (uncurry fun (t : ℝ) (ω : Ω) ↦
      ENNReal.ofReal (t ^ (p - 2)) * (if t ≤ h ω then ENNReal.ofReal (f ω) else 0)) :=
    (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const (p - 2))).mul
      (Measurable.ite (measurableSet_le measurable_fst (hh.comp measurable_snd))
        (ENNReal.measurable_ofReal.comp (hf.comp measurable_snd)) measurable_const)
  have inner : ∀ ω, ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (t ^ (p - 2)) *
      (if t ≤ h ω then ENNReal.ofReal (f ω) else 0)
        = ENNReal.ofReal (f ω) * ENNReal.ofReal (h ω ^ (p - 1) / (p - 1)) := by
    intro ω
    have : (fun t : ℝ ↦ ENNReal.ofReal (t ^ (p - 2)) *
        (if t ≤ h ω then ENNReal.ofReal (f ω) else 0))
        = fun t ↦ ENNReal.ofReal (f ω) * (Set.Iic (h ω)).indicator
            (fun t ↦ ENNReal.ofReal (t ^ (p - 2))) t := by
      ext t
      by_cases ht : t ≤ h ω <;> simp [ht, mul_comm]
    rw [this, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Set.Iic_inter_Ioi, lintegral_Ioc_rpow_sub_two hp (hh0 ω)]
  have key : A ≤ ENNReal.ofReal (p / (p - 1)) *
      ∫⁻ ω, ENNReal.ofReal (f ω) * ENNReal.ofReal (h ω ^ (p - 1)) ∂P := by
    rw [hA, lintegral_rpow_eq_lintegral_meas_le_mul P (Eventually.of_forall hh0) hh.aemeasurable
      hp0]
    calc ENNReal.ofReal p * ∫⁻ t in Set.Ioi 0, P {a | t ≤ h a} * ENNReal.ofReal (t ^ (p - 1))
        ≤ ENNReal.ofReal p * ∫⁻ t in Set.Ioi 0, ∫⁻ ω, ENNReal.ofReal (t ^ (p - 2)) *
            (if t ≤ h ω then ENNReal.ofReal (f ω) else 0) ∂P := by
          gcongr 1
          refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
          have ht' : (0 : ℝ) < t := ht
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          have hset : (fun ω ↦ if t ≤ h ω then ENNReal.ofReal (f ω) else 0)
              = {ω | t ≤ h ω}.indicator fun ω ↦ ENNReal.ofReal (f ω) := by
            ext ω; simp [Set.indicator_apply]
          rw [hset, lintegral_indicator (measurableSet_le measurable_const hh),
            show t ^ (p - 1) = t ^ (p - 2) * t by
              rw [← Real.rpow_add_one ht'.ne']; ring_nf,
            ENNReal.ofReal_mul (Real.rpow_nonneg ht'.le _)]
          calc P {a | t ≤ h a} * (ENNReal.ofReal (t ^ (p - 2)) * ENNReal.ofReal t)
              = ENNReal.ofReal (t ^ (p - 2)) * (ENNReal.ofReal t * P {a | t ≤ h a}) := by ring
            _ ≤ _ := by gcongr; exact hweak t ht'
      _ = ENNReal.ofReal p * ∫⁻ ω, ENNReal.ofReal (f ω) *
            ENNReal.ofReal (h ω ^ (p - 1) / (p - 1)) ∂P := by
          rw [lintegral_lintegral_swap hjoint.aemeasurable]
          simp_rw [inner]
      _ = _ := by
          have : ∀ ω, ENNReal.ofReal (f ω) * ENNReal.ofReal (h ω ^ (p - 1) / (p - 1))
              = ENNReal.ofReal (f ω) * ENNReal.ofReal (h ω ^ (p - 1)) * ENNReal.ofReal (p - 1)⁻¹ := by
            intro ω
            rw [div_eq_mul_inv, ENNReal.ofReal_mul (Real.rpow_nonneg (hh0 ω) _), mul_assoc]
          simp_rw [this]
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, div_eq_mul_inv,
            ENNReal.ofReal_mul hp0.le]
          ring
  -- Hölder with the conjugate exponent `p / (p - 1)`
  have hq := Real.HolderConjugate.conjExponent hp
  have hqv : p.conjExponent = p / (p - 1) := rfl
  have holder : ∫⁻ ω, ENNReal.ofReal (f ω) * ENNReal.ofReal (h ω ^ (p - 1)) ∂P ≤
      (∫⁻ ω, ENNReal.ofReal (f ω) ^ p ∂P) ^ (1 / p) *
        (∫⁻ ω, ENNReal.ofReal (h ω ^ (p - 1)) ^ p.conjExponent ∂P) ^ (1 / p.conjExponent) :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq P hq (f := fun ω ↦ ENNReal.ofReal (f ω))
      (g := fun ω ↦ ENNReal.ofReal (h ω ^ (p - 1)))
      (ENNReal.measurable_ofReal.comp hf).aemeasurable
      (ENNReal.measurable_ofReal.comp (hh.pow_const (p - 1))).aemeasurable
  have hF : ∫⁻ ω, ENNReal.ofReal (f ω) ^ p ∂P = B :=
    lintegral_congr fun ω ↦ ENNReal.ofReal_rpow_of_nonneg (hf0 ω) hp0.le
  have hG : ∫⁻ ω, ENNReal.ofReal (h ω ^ (p - 1)) ^ p.conjExponent ∂P = A := by
    refine lintegral_congr fun ω ↦ ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hh0 ω) _) (by rw [hqv]; positivity),
      ← Real.rpow_mul (hh0 ω), hqv, show (p - 1) * (p / (p - 1)) = p by field_simp]
  rw [hF, hG] at holder
  have hmain : A ≤ ENNReal.ofReal (p / (p - 1)) * (B ^ (1 / p) * A ^ (1 / p.conjExponent)) :=
    key.trans (mul_le_mul' le_rfl holder)
  rcases eq_or_ne A 0 with h0 | h0
  · rw [h0]; exact zero_le
  have hsplit : A = A ^ (1 / p) * A ^ (1 / p.conjExponent) := by
    rw [← ENNReal.rpow_add _ _ h0 hA_top, hq.one_div_add_one_div, one_div_one, ENNReal.rpow_one]
  have hApos : A ^ (1 / p.conjExponent) ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0) hA_top).ne'
  have hAfin : A ^ (1 / p.conjExponent) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by rw [hqv]; positivity) hA_top
  have h1 : A ^ (1 / p) ≤ ENNReal.ofReal (p / (p - 1)) * B ^ (1 / p) := by
    rw [← ENNReal.mul_le_mul_iff_left hApos hAfin, ← hsplit, mul_assoc]; exact hmain
  calc A = (A ^ (1 / p)) ^ p := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ (ENNReal.ofReal (p / (p - 1)) * B ^ (1 / p)) ^ p := ENNReal.rpow_le_rpow h1 hp0.le
    _ = ENNReal.ofReal ((p / (p - 1)) ^ p) * B := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
        ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg (div_pos hp0 hp1).le hp0.le]

variable {ι Ω E : Type*} [LinearOrder ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → E} {𝓕 : Filtration ι mΩ}
  {Y : ι → Ω → ℝ} [IsFiniteMeasure P]

section Countable

-- TODO: Mathlib version uses `ε • (P ...) ≤ ENNReal.ofReal (∫ ω in ..., ... ∂P)`
-- which should be changed to `ε • (P.real ...) ≤ ∫ ω in ..., ... ∂P`,
-- using the more recent `Measure.real` API as follows:
lemma maximal_ineq' {𝓕 : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ} (hsub : Submartingale f 𝓕 P)
    (hnonneg : 0 ≤ f) (ε : ℝ≥0) (n : ℕ) :
    ε • P.real {ω | (ε : ℝ) ≤ (range (n + 1)).sup' nonempty_range_add_one fun k => f k ω} ≤
    ∫ ω in {ω | (ε : ℝ) ≤ (range (n + 1)).sup' nonempty_range_add_one fun k => f k ω},
      f n ω ∂P := by
  calc
    _ = (ε * P {ω | (ε : ℝ) ≤ (range (n + 1)).sup' nonempty_range_add_one fun k => f k ω}).toReal :=
      (ENNReal.toReal_smul ..).symm
    _ ≤ _ := by
      apply ENNReal.toReal_le_of_le_ofReal (integral_nonneg (hnonneg n))
      exact maximal_ineq hsub hnonneg n

-- NB: This might be shortended, if the mathlib result is generalized to
-- a more general discrete index space.
/-- Auxiliary lemma for `maximal_ineq_countable` where the index set is a Finset. -/
lemma maximal_ineq_finset (hsub : Submartingale Y 𝓕 P) (hnonneg : 0 ≤ Y) (ε : ℝ≥0) {n : ι}
    {J : Finset ι} (hJn : ∀ i ∈ J, i ≤ n) (hnJ : n ∈ J) :
    ε • P.real {ω | (ε : ℝ) ≤ J.sup' ⟨n, hnJ⟩ fun i ↦ Y i ω} ≤
     ∫ ω in {ω | (ε : ℝ) ≤ J.sup' ⟨n, hnJ⟩ fun i ↦ Y i ω}, Y n ω ∂P := by
  -- Convert to ℕ-indexed submartingale defined by (Y(j₁), ⋯, Y(jₘ), Y(n), Y(n), ⋯)
  -- where J = {j₁, ⋯, jₘ, n}, and j₁ < ⋯ < jₘ = n
  classical
  let toι (k : ℕ) : ι := if hn : k < #J then J.orderEmbOfFin rfl ⟨k, hn⟩ else n
  have toι_mono : Monotone toι := fun k l hkl ↦ by
    unfold toι
    split_ifs with hk hl hl
    exacts [(J.orderEmbOfFin rfl).monotone hkl, hJn _ (orderEmbOfFin_mem ..), by omega, le_refl _]
  have hcongr (ω : Ω) : J.sup' ⟨n, hnJ⟩ (fun i ↦ Y i ω) =
      (range (#J + 1)).sup' nonempty_range_add_one fun k ↦ Y (toι k) ω := by
    unfold toι
    apply le_antisymm
    · refine sup'_le _ _ fun i hi ↦ ?_
      refine le_sup'_of_le _ (b := ((J.orderIsoOfFin rfl).symm ⟨i, hi⟩ : ℕ)) ?_ ?_
      · simp
      · simp [orderEmbOfFin]
    · refine sup'_le _ _ fun k hk ↦ ?_
      apply le_sup' fun i ↦ Y i ω
      split_ifs
      exacts [orderEmbOfFin_mem .., hnJ]
  calc
    _ = ε • P.real
        {ω | (ε : ℝ) ≤ (range (#J + 1)).sup' nonempty_range_add_one fun k ↦ Y (toι k) ω} := by
      simp_rw [hcongr]
    _ ≤ ∫ ω in {ω | (ε : ℝ) ≤ (range (#J + 1)).sup' nonempty_range_add_one fun k ↦ Y (toι k) ω},
        Y n ω ∂P := by
      convert maximal_ineq' (hsub.indexComap toι_mono) (fun _ ↦ hnonneg _) ε #J
      · rfl
      · rfl
      · simp [toι]
    _ = _ := by
      congr! with ω
      simp_rw [hcongr]

variable [Countable ι]

lemma _root_.tendsto_inv_add_atTop_nhds_zero_nat {𝕜 : Type*} [DivisionSemiring 𝕜] [CharZero 𝕜]
    [TopologicalSpace 𝕜] [ContinuousSMul ℚ≥0 𝕜] :
    Tendsto (fun n : ℕ ↦ ((n : 𝕜) + 1)⁻¹) atTop (𝓝 0) :=
  by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := 𝕜)

lemma maximal_ineq_countable_ennreal (hsub : Submartingale Y 𝓕 P) (hnonneg : 0 ≤ Y) (ε : ℝ≥0)
    (n : ι) :
    ε • P.real {ω | (ε : ℝ≥0∞) ≤ ⨆ i ≤ n, ENNReal.ofReal (Y i ω)} ≤
      ∫ ω in {ω | (ε : ℝ≥0∞) ≤ ⨆ i ≤ n, ENNReal.ofReal (Y i ω)}, Y n ω ∂P := by
  let supY (ω : Ω) := ⨆ i ≤ n, ENNReal.ofReal (Y i ω)
  -- WLOG `ε > 0`
  rcases eq_or_ne ε 0 with rfl | hε0
  · simpa using integral_nonneg (hnonneg n)
  -- Construct an increasing sequence `J k` of finite sets with union `(-∞, n]`
  have : Nonempty ι := ⟨n⟩
  obtain ⟨f : ℕ → ι, hf⟩ := exists_surjective_nat ι
  let J (k : ℕ) : Finset ι := insert n ((range k).image f |>.filter (· ≤ n))
  have hJn (k) : ∀ i ∈ J k, i ≤ n := by simp [J]
  have hnJ (k) : n ∈ J k := by simp [J]
  have hJne (k) : (J k).Nonempty := Finset.insert_nonempty ..
  have hJmono {k l : ℕ} (hkl : k ≤ l) : J k ⊆ J l := by unfold J; gcongr
  have hmemJ (k) (h : f k ≤ n) : f k ∈ J (k + 1) := by
    simpa [J, h] using .inr ⟨k, by omega, rfl⟩
  -- The long inequality (see blueprint)
  have hlt (ε' : ℝ≥0) (hε' : ε' < ε) :
    ε' • P.real {ω | (ε' : ℝ≥0∞) < supY ω} ≤ ∫ ω in {ω | (ε' : ℝ≥0∞) ≤ supY ω}, Y n ω ∂P := by
    have hbdd : BddAbove <| Set.range fun k ↦
        ∫ ω in {ω | (ε' : ℝ) ≤ (J k).sup' (hJne k) fun i ↦ Y i ω}, Y n ω ∂P := by
      use ∫ ω, Y n ω ∂P
      simpa [upperBounds] using fun k ↦
        setIntegral_le_integral (hsub.integrable n) (.of_forall (hnonneg n))
    calc
      _ = ε' • P.real (⋃ i ≤ n, {ω | (ε' : ℝ) < Y i ω}) := by
        congr!
        ext ω
        simp_rw [supY, lt_iSup_iff]
        lift Y to ι → Ω → ℝ≥0 using hnonneg
        simp
      _ = ε' • P.real (⋃ k, {ω | (ε' : ℝ) < (J k).sup' (hJne k) fun i ↦ Y i ω}) := by
        congr!
        ext ω
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, lt_sup'_iff]
        constructor
        · rintro ⟨i, hi, h⟩
          obtain ⟨k, rfl⟩ := hf i
          use k + 1, f k, hmemJ k hi
        · rintro ⟨k, i, hi, h⟩
          use i, by simp [hJn k i hi]
      _ = ⨆ k, ε' • P.real {ω | (ε' : ℝ) < (J k).sup' (hJne k) fun i ↦ Y i ω} := by
        rw [Measure.real, Monotone.measure_iUnion, ENNReal.toReal_iSup]
        · apply Real.mul_iSup_of_nonneg
          simp
        · finiteness
        intro k l hkl
        simpa using fun ω i hi h ↦ ⟨i, hJmono hkl hi, h⟩
      _ ≤ ⨆ k, ε' • P.real {ω | (ε' : ℝ) ≤ (J k).sup' (hJne k) fun i ↦ Y i ω} := by
        gcongr
        · use ε' • P.real Set.univ
          simp only [upperBounds, le_sup'_iff, Set.mem_range, forall_exists_index,
            forall_apply_eq_imp_iff, Set.mem_ofPred_eq]
          intro k
          gcongr
          · finiteness -- gcongr bug?
          simp
        · finiteness -- gcongr bug?
        · exact fun h ↦ h.le
      _ ≤ ⨆ k, ∫ ω in {ω | (ε' : ℝ) ≤ (J k).sup' (hJne k) fun i ↦ Y i ω}, Y n ω ∂P := by
        gcongr with k
        exact maximal_ineq_finset hsub hnonneg ε' (hJn k) (hnJ k)
      _ ≤ ∫ ω in {ω | (ε' : ℝ≥0∞) ≤ supY ω}, Y n ω ∂P := by
        refine (ciSup_le_iff hbdd).mpr fun k ↦ ?_
        gcongr with ω
        · filter_upwards; exact fun ω ↦ hnonneg _ _
        · exact (hsub.integrable n).restrict
        · simp only [le_sup'_iff, forall_exists_index, and_imp]
          intro i hi h
          apply le_iSup₂_of_le i (hJn k i hi)
          lift Y to ι → Ω → ℝ≥0 using hnonneg
          simpa using h
  -- Take `ε' := ε - 1 / (r + 1) ↑ ε` where `r → ∞`
  -- (This is needed instead of `ε' ↑ ε` directly, because `tendsto_measure_iInter_atTop` and
  -- `tendsto_setIntegral_of_antitone` lemmas require `atTop` instead of `𝓝[<] ε`)
  clear * - hε0 hsub hlt
  let ε' (r : ℕ) : ℝ≥0 := ε - (r + 1 : ℝ≥0)⁻¹
  -- TODO: is there a way to avoid duplicaiton below
  have hinter_lt (c : Ω → ℝ≥0∞) : {ω | ε ≤ c ω} = ⋂ r : ℕ, {ω | ε' r < c ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h r
      push_cast [ε']
      exact h.trans_lt' (ENNReal.sub_lt_self (by simp) (by simpa) (by simp))
    · refine fun h ↦ le_of_forall_lt fun ε' hε' ↦ ?_
      have : Tendsto (fun r : ℕ ↦ (((r + 1)⁻¹ : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
        rw [← ENNReal.tendsto_toNNReal_iff (by finiteness) (by finiteness)]
        change Tendsto (fun r : ℕ ↦ _) _ _
        simp only [ne_eq, add_eq_zero, Nat.cast_eq_zero, one_ne_zero, and_false,
          not_false_eq_true, ENNReal.coe_inv, ENNReal.coe_add, ENNReal.coe_natCast, ENNReal.coe_one,
          comp_apply, ENNReal.toNNReal_inv, ENNReal.toNNReal_zero]
        exact tendsto_inv_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
      obtain ⟨r, hr⟩ := this.eventually_lt_const (tsub_pos_of_lt hε') |>.exists
      exact (lt_tsub_comm.mp hr).trans (h r)
  have hinter_le (c : Ω → ℝ≥0∞) : {ω | ε ≤ c ω} = ⋂ r : ℕ, {ω | ε' r ≤ c ω} := by
    -- same as hinter, but with ≤ instead of <
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h r
      push_cast [ε']
      exact h.trans' tsub_le_self
    · refine fun h ↦ le_of_forall_lt fun ε' hε' ↦ ?_
      have : Tendsto (fun r : ℕ ↦ (((r + 1)⁻¹ : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
        rw [← ENNReal.tendsto_toNNReal_iff (by finiteness) (by finiteness)]
        change Tendsto (fun r : ℕ ↦ _) _ _
        simp only [ne_eq, add_eq_zero, Nat.cast_eq_zero, one_ne_zero, and_false,
          not_false_eq_true, ENNReal.coe_inv, ENNReal.coe_add, ENNReal.coe_natCast, ENNReal.coe_one,
          comp_apply, ENNReal.toNNReal_inv, ENNReal.toNNReal_zero]
        exact tendsto_inv_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
      obtain ⟨r, hr⟩ := this.eventually_lt_const (tsub_pos_of_lt hε') |>.exists
      exact (lt_tsub_comm.mp hr).trans_le (h r)
  have hmeasY (i : ι) : Measurable (Y i) :=
    (hsub.stronglyMeasurable i).measurable.mono (𝓕.le _) (le_refl _)
  have hε'mono : Monotone fun r ↦ (ε' r : ℝ≥0∞) := by intro _ _ _; dsimp [ε']; gcongr
  -- LHS of `hlt` tends to LHS of `⊢`
  have hl : Tendsto
      (fun r : ℕ ↦ ε' r • P.real {ω | ε' r < supY ω})
      atTop (𝓝 <| ε • P.real {ω | ε ≤ supY ω}) := by
    apply (show Tendsto .. by simpa using tendsto_inv_add_atTop_nhds_zero_nat.const_sub ε).smul
    erw [ENNReal.tendsto_toReal_iff (by finiteness) (by finiteness)]
    convert tendsto_measure_iInter_atTop ?_ ?_ ?_
    · rfl
    · exact hinter_lt _
    · infer_instance
    · exact fun r ↦ (measurableSet_lt measurable_const (by fun_prop)).nullMeasurableSet
    · exact Set.monotone_preimage.comp_antitone hε'mono.Ioi
    · use 0; finiteness
  -- RHS of `hlt` tends to RHS of `⊢`
  have hr : Tendsto
      (fun r : ℕ ↦ ∫ ω in {ω | ε' r ≤ supY ω}, Y n ω ∂P)
      atTop (𝓝 <| ∫ ω in {ω | ε ≤ supY ω}, Y n ω ∂P) := by
    convert tendsto_setIntegral_of_antitone ?_ ?_ ?_
    · exact hinter_le _
    · infer_instance
    · exact fun r ↦ measurableSet_le measurable_const (by fun_prop)
    · exact Set.monotone_preimage.comp_antitone hε'mono.Ici
    · use 0; exact (hsub.integrable n).integrableOn
  -- Conclude
  exact le_of_tendsto_of_tendsto hl hr (.of_forall fun r ↦ hlt _ (by simpa [ε'] using hε0.bot_lt))

-- TODO: add this to Mathlib
attribute [aesop (rule_sets := [finiteness]) safe apply] ENNReal.nnreal_smul_ne_top

lemma _root_.ENNReal.ofReal_smul {a : ℝ≥0} {b : ℝ} :
    ENNReal.ofReal (a • b) = a • ENNReal.ofReal b := by
  erw [ENNReal.ofReal_mul (by simp)]
  simp
  rfl

/-- Alternative form of `Submartingale.ae_bddAbove`. -/
lemma _root_.MeasureTheory.Submartingale.iSup_ofReal_ne_top (hsub : Submartingale Y 𝓕 P)
    (hnonneg : 0 ≤ Y) (n : ι) : ∀ᵐ ω ∂P, ⨆ i ≤ n, ENNReal.ofReal (Y i ω) ≠ ∞ := by
  let supY (ω : Ω) := ⨆ i ≤ n, ENNReal.ofReal (Y i ω)
  have hmeasY (i : ι) : Measurable (Y i) :=
    (hsub.stronglyMeasurable i).measurable.mono (𝓕.le _) (le_refl _)
  change P {ω | ¬supY ω ≠ ∞} = 0
  push Not
  convert Antitone.measure_iInter (s := fun ε : ℝ≥0 ↦ {ω | (ε : ℝ≥0∞) ≤ supY ω}) ?_ ?_ ?_
  · ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · simp +contextual
    · apply ENNReal.eq_top_of_forall_nnreal_le
  · symm
    erw [← le_bot_iff]
    calc
      _ ≤ ⨅ ε > (0 : ℝ≥0), ENNReal.ofReal (ε⁻¹ • ∫ ω in {ω | ε ≤ supY ω}, Y n ω ∂P) := by
        gcongr with ε
        refine le_iInf fun hε0 ↦ ?_
        rw [ENNReal.ofReal_smul, le_inv_smul_iff_of_pos hε0, ENNReal.le_ofReal_iff_toReal_le]
        · simp only [Measure.nnreal_smul_coe_apply, ENNReal.toReal_mul, ENNReal.coe_toReal]
          exact maximal_ineq_countable_ennreal hsub hnonneg ε n
        · finiteness
        · exact setIntegral_nonneg (measurableSet_le measurable_const (by fun_prop))
            fun ω _ ↦ hnonneg n ω
      _ ≤ ⨅ ε > (0 : ℝ≥0), ENNReal.ofReal (ε⁻¹ • ∫ ω, Y n ω ∂P) := by
        gcongr with ε hε0
        · exact .of_forall (hnonneg n)
        · exact hsub.integrable n
        · exact P.restrict_le_self
      _ = 0 := by
        apply iInf_eq_of_tendsto
        · intro ε₁ ε₂ h
          refine le_iInf fun hε₁ ↦ ?_
          simp only [iInf_pos (hε₁.trans_le h)]
          gcongr
          exact integral_nonneg (hnonneg n)
        · convert (ENNReal.tendsto_ofReal ((tendsto_inv_atTop_zero (𝕜 := ℝ≥0)).smul_const
            (∫ ω, Y n ω ∂P))).congr' ?_
          · simp
          · filter_upwards [eventually_gt_atTop 0] with ε hε0
            simp [hε0]
  · exact Set.monotone_preimage.comp_antitone ENNReal.coe_mono.Ici
  · exact fun r ↦ (measurableSet_le measurable_const (by fun_prop)).nullMeasurableSet
  · use 0; finiteness

/-- Doob's maximal inequality implies that the supremum process of a nonnegative submartingale is
a.s. bounded. -/
lemma _root_.MeasureTheory.Submartingale.ae_bddAbove_Iic (hsub : Submartingale Y 𝓕 P)
    (hnonneg : 0 ≤ Y) (n : ι) :
    ∀ᵐ ω ∂P, BddAbove ((fun i ↦ Y i ω) '' Set.Iic n) := by
  filter_upwards [hsub.iSup_ofReal_ne_top hnonneg n] with ω h
  use (⨆ i ≤ n, ENNReal.ofReal (Y i ω)).toReal
  rintro _ ⟨i, hi : i ≤ n, rfl⟩
  rw [← ENNReal.ofReal_le_iff_le_toReal h]
  exact le_iSup₂ (f := fun i _ ↦ ENNReal.ofReal (Y i ω)) i hi

/-- **Doob's maximal inequality** for a countable index set. -/
theorem maximal_ineq_countable (hsub : Submartingale Y 𝓕 P) (hnonneg : 0 ≤ Y) (ε : ℝ≥0) (n : ι) :
    -- We use `⨆ i : Set.Iic n` instead of `⨆ i ≤ n` because of incomplete API for `cbiSup`.
    ε • P.real {ω | (ε : ℝ) ≤ ⨆ i : Set.Iic n, Y i ω} ≤
      ∫ ω in {ω | (ε : ℝ) ≤ ⨆ i : Set.Iic n, Y i ω}, Y n ω ∂P := by
  have (ω : Ω) : ⨆ i : Set.Iic n, Y i ω = (⨆ i ≤ n, ENNReal.ofReal (Y i ω)).toReal := by
    rw [iSup_subtype', ENNReal.toReal_iSup]
    · congr with i
      rw [ENNReal.toReal_ofReal (hnonneg _ _)]
    · finiteness
  have : {ω | ε ≤ ⨆ i : Set.Iic n, Y i ω} =ᵐ[P] {ω | ε ≤ ⨆ i ≤ n, ENNReal.ofReal (Y i ω)} := by
    filter_upwards [hsub.iSup_ofReal_ne_top hnonneg n] with ω htop
    ext
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_iff_le_toReal htop, this]
  rw [measureReal_congr this, setIntegral_congr_set this]
  exact maximal_ineq_countable_ennreal hsub hnonneg ε n

lemma maximal_ineq_norm_countable (hmar : Martingale X 𝓕 P) (ε : ℝ≥0) (n : ι) :
    ε • P.real {ω | (ε : ℝ) ≤ ⨆ i : Set.Iic n, ‖X i ω‖} ≤
      ∫ ω in {ω | (ε : ℝ) ≤ ⨆ i : Set.Iic n, ‖X i ω‖}, ‖X n ω‖ ∂P :=
  maximal_ineq_countable hmar.submartingale_norm (fun _ _ ↦ norm_nonneg _) ε n

end Countable

@[simp]
lemma preimage_iSup {ι β : Type*} [CompleteLinearOrder β] (f : ι → Ω → β)
    (b : β) : (⨆ i, f i) ⁻¹' (Set.Ioi b) = ⋃ i, f i ⁻¹' (Set.Ioi b) := by
  ext; simp [lt_iSup_iff]

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]

lemma measurable_iSup_of_rightContinuous {β : Type*} {f : ι → Ω → β}
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] [CompleteLinearOrder β]
    [OrderTopology β] [SecondCountableTopology β] (hX_cont : ∀ ω, IsRightContinuous (f · ω))
    (hm : ∀ t, Measurable (f t)) :
    Measurable (⨆ i, f i) := by
  refine measurable_of_Ioi fun b => ?_
  simp only [preimage_iSup]
  obtain ⟨T, hT_countable, hT_dense⟩ := TopologicalSpace.exists_countable_dense ι
  let S := T ∪ {x | 𝓝[>] x = ⊥}
  suffices h : ⋃ i, f i ⁻¹' Set.Ioi b = ⋃ i ∈ S, f i ⁻¹' Set.Ioi b from by
    rw [h]
    exact MeasurableSet.biUnion (hT_countable.union countable_setOfPred_isolated_right)
      fun t ht => hm t measurableSet_Ioi
  ext x
  refine ⟨fun h => ?_, fun h => Set.iUnion₂_subset_iUnion _ _ h⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
  by_cases hni : 𝓝[>] i = ⊥
  · have : i ∈ S := by grind
    exact Set.mem_biUnion this hi
  · simp only [nhdsGT_eq_bot_iff, IsTop, not_or, not_forall, not_le, not_exists] at hni
    obtain ⟨j, hj⟩ := hni.1
    have := (hX_cont x i).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hi)
    simp only [mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hj, Set.mem_Ioc] at this
    obtain ⟨u, hu⟩ := this
    have hu2 := hni.2 u
    simp only [CovBy, not_lt, not_and, not_forall, not_le] at hu2
    obtain ⟨v, hiv, hvu⟩ := hu2 hu.1.1
    have : (Set.Ioo i u).Nonempty := Set.nonempty_of_mem ⟨hiv, hvu⟩
    have hS : Dense S := hT_dense.mono (by grind)
    obtain ⟨k, hk⟩ := hS.exists_mem_open isOpen_Ioo this
    exact Set.mem_biUnion hk.1 (hu.2 hk.2)

lemma maximal_ineq_ennreal (hsub : Submartingale Y 𝓕 P) (hnonneg : 0 ≤ Y) (ε : ℝ≥0) (n : ι)
    (hY_cont : ∀ ω, IsRightContinuous (Y · ω)) :
    ε * P.real {ω | (ε : ℝ≥0∞) ≤ ⨆ i : Set.Iic n, ENNReal.ofReal (Y i ω)} ≤
      ∫ ω in {ω | (ε : ℝ≥0∞) ≤ ⨆ i : Set.Iic n, ENNReal.ofReal (Y i ω)}, Y n ω ∂P := by
  obtain ⟨T, hT_countable, hT_dense⟩ := TopologicalSpace.exists_countable_dense (Set.Iic n)
  let S : Set (Set.Iic n) := T ∪ {x | 𝓝[>] x = ⊥}
  have hS : Countable S := by
    rw [Set.countable_coe_iff]
    exact (Set.Countable.mono (by simp) hT_countable).union countable_setOfPred_isolated_right
  have hn : ⟨n, le_rfl⟩ ∈ S := by
    refine Set.mem_union_right ?_ ?_
    have : Set.Ioi (⟨n, le_rfl⟩ : Set.Iic n) = ∅ := by ext x; aesop
    simp_all [nhdsWithin]
  -- `h1` probably should be generalized
  have h1 (ω : Ω) : ⨆ s : S, ENNReal.ofReal (Y s ω) = ⨆ i : Set.Iic n, ENNReal.ofReal (Y i ω) := by
    refine iSup_eq_of_forall_le_of_forall_lt_exists_gt (fun s => ?_) (fun a ha => ?_)
    · exact le_iSup (fun i : Set.Iic n => ENNReal.ofReal (Y i ω)) s
    · obtain ⟨i, hi⟩ := lt_iSup_iff.1 ha
      by_cases hni : 𝓝[>] i = ⊥
      · have : i ∈ S := by grind
        exact ⟨⟨i, this⟩, hi⟩
      · simp only [nhdsGT_eq_bot_iff, IsTop, not_or, not_forall, not_le, not_exists] at hni
        obtain ⟨j, hj⟩ := hni.1
        have hc : IsRightContinuous fun x : Set.Iic n ↦ ENNReal.ofReal (Y x ω) := by
          refine fun a => ((hY_cont ω).continuous_comp ENNReal.continuous_ofReal a).comp ?_ ?_
          · exact continuous_subtype_val.continuousWithinAt
          · exact fun x => by simp
        have := (hc i).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hi)
        simp only [mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hj, Set.mem_Ioc] at this
        obtain ⟨u, hu⟩ := this
        have hu2 := hni.2 u
        simp only [CovBy, not_lt, Subtype.forall, Set.mem_Iic, not_and, not_forall, not_le] at hu2
        obtain ⟨v, h, hiv, hvu⟩ := hu2 hu.1.1
        have : (Set.Ioo i u).Nonempty := Set.nonempty_of_mem ⟨hiv, hvu⟩
        have hS : Dense S := hT_dense.mono (by grind)
        obtain ⟨k, hk⟩ := hS.exists_mem_open isOpen_Ioo this
        exact ⟨⟨k, hk.1⟩, hu.2 hk.2⟩
  have h2 (ω : Ω) : ⨆ s : S, ENNReal.ofReal (Y s ω) =
    ⨆ s ≤ (⟨⟨n, le_rfl⟩, hn⟩ : S), ENNReal.ofReal (Y s ω) := by
    have hle (s : S) : s ≤ (⟨⟨n, le_rfl⟩, hn⟩ : S) := s.1.2
    simp [hle]
  calc
  _ = ε * P.real {ω | ε ≤ ⨆ s : S, ENNReal.ofReal (Y s ω)} := by simp [h1]
  _ = ε * P.real {ω | ε ≤ ⨆ s ≤ (⟨⟨n, le_rfl⟩, hn⟩ : S), ENNReal.ofReal (Y s ω)} := by simp [h2]
  _ ≤ ∫ ω in {ω | (ε : ℝ≥0∞) ≤ ⨆ s ≤ (⟨⟨n, le_rfl⟩, hn⟩ : S), ENNReal.ofReal (Y s ω)},
    Y n ω ∂P := by
    have : Monotone (fun x : S => x.1.1) := Subtype.mono_coe _
    exact maximal_ineq_countable_ennreal (hsub.indexComap this) (fun x => hnonneg _) ε _
  _ ≤ ∫ ω in {ω | (ε : ℝ≥0∞) ≤ ⨆ s : S, ENNReal.ofReal (Y s ω)}, Y n ω ∂P := by simp [h2]
  _ = _ := by simp [h1]

lemma _root_.MeasureTheory.Submartingale.rightCont_iSup_ofReal_ne_top (hsub : Submartingale Y 𝓕 P)
    (hnonneg : 0 ≤ Y) (n : ι) (hY_cont : ∀ ω, IsRightContinuous (Y · ω)) :
    ∀ᵐ ω ∂P, ⨆ i : Set.Iic n, ENNReal.ofReal (Y i ω) ≠ ∞ := by
  let supY (ω : Ω) := ⨆ i : Set.Iic n, ENNReal.ofReal (Y i ω)
  have hmeasY (i : ι) : Measurable (Y i) :=
    (hsub.stronglyMeasurable i).measurable.mono (𝓕.le _) (le_refl _)
  have hmY : Measurable supY := by
    have : supY = ⨆ i : Set.Iic n, (fun ω => ENNReal.ofReal (Y i ω)) := by ext; simp [supY]
    rw [this]
    refine measurable_iSup_of_rightContinuous (fun ω => ?_) fun t => ?_
    · refine fun a => ((hY_cont ω).continuous_comp ENNReal.continuous_ofReal a).comp ?_ ?_
      · exact continuous_subtype_val.continuousWithinAt
      · exact fun x => by simp
    · exact Measurable.ennreal_ofReal (hmeasY t)
  change P {ω | ¬supY ω ≠ ∞} = 0
  push Not
  convert Antitone.measure_iInter (s := fun ε : ℝ≥0 ↦ {ω | (ε : ℝ≥0∞) ≤ supY ω}) ?_ ?_ ?_
  · ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · simp +contextual
    · apply ENNReal.eq_top_of_forall_nnreal_le
  · symm
    erw [← le_bot_iff]
    calc
      _ ≤ ⨅ ε > (0 : ℝ≥0), ENNReal.ofReal (ε⁻¹ • ∫ ω in {ω | ε ≤ supY ω}, Y n ω ∂P) := by
        gcongr with ε
        refine le_iInf fun hε0 ↦ ?_
        rw [ENNReal.ofReal_smul, le_inv_smul_iff_of_pos hε0, ENNReal.le_ofReal_iff_toReal_le]
        · simp only [Measure.nnreal_smul_coe_apply, ENNReal.toReal_mul, ENNReal.coe_toReal]
          exact maximal_ineq_ennreal hsub hnonneg ε n hY_cont
        · finiteness
        · exact setIntegral_nonneg (measurableSet_le measurable_const hmY) fun ω _ ↦ hnonneg n ω
      _ ≤ ⨅ ε > (0 : ℝ≥0), ENNReal.ofReal (ε⁻¹ • ∫ ω, Y n ω ∂P) := by
        gcongr with ε hε0
        · exact .of_forall (hnonneg n)
        · exact hsub.integrable n
        · exact P.restrict_le_self
      _ = 0 := by
        apply iInf_eq_of_tendsto
        · intro ε₁ ε₂ h
          refine le_iInf fun hε₁ ↦ ?_
          simp only [iInf_pos (hε₁.trans_le h)]
          gcongr
          exact integral_nonneg (hnonneg n)
        · convert (ENNReal.tendsto_ofReal ((tendsto_inv_atTop_zero (𝕜 := ℝ≥0)).smul_const
            (∫ ω, Y n ω ∂P))).congr' ?_
          · simp
          · filter_upwards [eventually_gt_atTop 0] with ε hε0
            simp [hε0]
  · exact Set.monotone_preimage.comp_antitone ENNReal.coe_mono.Ici
  · exact fun r ↦ (measurableSet_le measurable_const hmY).nullMeasurableSet
  · use 0; finiteness

lemma maximal_ineq_nonneg (hsub : Submartingale Y 𝓕 P) (hnonneg : 0 ≤ Y) (ε : ℝ≥0) (n : ι)
    (hY_cont : ∀ ω, IsRightContinuous (Y · ω)) :
    ε * P.real {ω | (ε : ℝ) ≤ ⨆ i : Set.Iic n, Y i ω} ≤
      ∫ ω in {ω | (ε : ℝ) ≤ ⨆ i : Set.Iic n, Y i ω}, Y n ω ∂P := by
  have (ω : Ω) : ⨆ i : Set.Iic n, Y i ω = (⨆ i : Set.Iic n, ENNReal.ofReal (Y i ω)).toReal := by
    rw [ENNReal.toReal_iSup]
    · congr with i
      rw [ENNReal.toReal_ofReal (hnonneg _ _)]
    · finiteness
  have : {ω | ε ≤ ⨆ i : Set.Iic n, Y i ω} =ᵐ[P]
    {ω | ε ≤ ⨆ i : Set.Iic n, ENNReal.ofReal (Y i ω)} := by
    filter_upwards [hsub.rightCont_iSup_ofReal_ne_top hnonneg n hY_cont] with ω htop
    ext
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_iff_le_toReal htop, this]
  rw [measureReal_congr this, setIntegral_congr_set this]
  exact maximal_ineq_ennreal hsub hnonneg ε n hY_cont

-- Remove the nonnegative constraint on `ε`.
theorem maximal_ineq (hsub : Submartingale Y 𝓕 P) (hnonneg : 0 ≤ Y) (ε : ℝ) (n : ι)
    (hY_cont : ∀ ω, IsRightContinuous (Y · ω)) :
    ε * P.real {ω | ε ≤ ⨆ i : Set.Iic n, Y i ω} ≤
      ∫ ω in {ω | ε ≤ ⨆ i : Set.Iic n, Y i ω}, Y n ω ∂P := by
  by_cases! hε : 0 ≤ ε
  · exact maximal_ineq_nonneg hsub hnonneg ⟨ε, hε⟩ n hY_cont
  · exact (mul_nonpos_of_nonpos_of_nonneg hε.le measureReal_nonneg).trans
      (integral_nonneg (hnonneg n))

lemma maximal_ineq_norm (hmar : Martingale X 𝓕 P) (ε : ℝ) (n : ι)
    (hX_cont : ∀ ω, IsRightContinuous (X · ω)) :
    ε • P.real {ω | ε ≤ ⨆ i : Set.Iic n, ‖X i ω‖} ≤
      ∫ ω in {ω | ε ≤ ⨆ i : Set.Iic n, ‖X i ω‖}, ‖X n ω‖ ∂P := by
  refine maximal_ineq hmar.submartingale_norm (fun _ _ ↦ norm_nonneg _) ε n fun ω => ?_
  exact (hX_cont ω).continuous_comp continuous_norm

omit [CompleteSpace E] [IsFiniteMeasure P] in
/-- The running supremum up to `T` of the norm of a right-continuous martingale is measurable. -/
lemma measurable_iSup_le_enorm (hmar : Martingale X 𝓕 P)
    (hX_cont : ∀ ω, IsRightContinuous (X · ω)) (T : ι) :
    Measurable fun ω ↦ ⨆ t ≤ T, ‖X t ω‖ₑ := by
  have heq : (fun ω ↦ ⨆ t ≤ T, ‖X t ω‖ₑ) = ⨆ t, fun ω ↦ ‖X (min t T) ω‖ₑ := by
    ext ω
    rw [iSup_apply]
    refine le_antisymm (iSup₂_le fun t ht ↦ ?_) (iSup_le fun t ↦ ?_)
    · exact le_iSup_of_le t (by rw [min_eq_left ht])
    · exact le_iSup₂_of_le (min t T) (min_le_right _ _) le_rfl
  rw [heq]
  refine measurable_iSup_of_rightContinuous (fun ω ↦ ?_) fun t ↦ ?_
  · exact ((hX_cont ω).comp_of_monotone_of_continuous (monotone_id.min monotone_const)
      (continuous_id.min continuous_const)).continuous_comp continuous_enorm
  · exact ((hmar.stronglyAdapted (min t T)).mono (𝓕.le _)).enorm

theorem integral_iSup_le_norm_rpow_le (hmar : Martingale X 𝓕 P) (T : ι)
    (hX_cont : ∀ ω, IsRightContinuous (X · ω)) {p : ℝ} (hp : 1 < p) :
    ∫⁻ ω, (⨆ t ≤ T, ‖X t ω‖ₑ) ^ p ∂P ≤
      (.ofReal ((p / (p - 1)) ^ p : ℝ)) * ∫⁻ ω, ‖X T ω‖ₑ ^ p ∂P := by
  have hp0 : 0 < p := by linarith
  set S : Ω → ℝ≥0∞ := fun ω ↦ ⨆ t ≤ T, ‖X t ω‖ₑ with hS
  have hSm : Measurable S := measurable_iSup_le_enorm hmar hX_cont T
  have hXT : Measurable fun ω ↦ ‖X T ω‖ :=
    ((hmar.stronglyAdapted T).mono (𝓕.le _)).norm.measurable
  have hY_cont : ∀ ω, IsRightContinuous fun t ↦ ‖X t ω‖ :=
    fun ω ↦ (hX_cont ω).continuous_comp continuous_norm
  -- the weak-type inequality for the running supremum, in `ℝ≥0∞`
  have hweakS : ∀ ε : ℝ≥0, (ε : ℝ≥0∞) * P {ω | (ε : ℝ≥0∞) ≤ S ω}
      ≤ ∫⁻ ω in {ω | (ε : ℝ≥0∞) ≤ S ω}, ENNReal.ofReal ‖X T ω‖ ∂P := by
    intro ε
    have hset : {ω | (ε : ℝ≥0∞) ≤ ⨆ i : Set.Iic T, ENNReal.ofReal ‖X i ω‖}
        = {ω | (ε : ℝ≥0∞) ≤ S ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, hS, ofReal_norm, iSup_subtype, Set.mem_Iic]
    have h := maximal_ineq_ennreal hmar.submartingale_norm (fun _ _ ↦ norm_nonneg _) ε T hY_cont
    rw [hset] at h
    have h' := ENNReal.ofReal_le_ofReal h
    rwa [ENNReal.ofReal_mul (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _), ofReal_integral_eq_lintegral_ofReal
        (hmar.integrable T).norm.restrict (Eventually.of_forall fun _ ↦ norm_nonneg _)] at h'
  -- truncate at `N`, apply the bounded step, and let `N → ∞`
  have hN : ∀ N : ℕ, ∫⁻ ω, (min (S ω) N) ^ p ∂P
      ≤ ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ ω, ‖X T ω‖ₑ ^ p ∂P := by
    intro N
    have hmin_ne : ∀ ω, min (S ω) N ≠ ∞ :=
      fun ω ↦ ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (min_le_right _ _)
    have hbound : ∀ ω, (min (S ω) N).toReal ≤ N := fun ω ↦
      ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg N)
        (by rw [ENNReal.ofReal_natCast]; exact min_le_right _ _)
    have hweak : ∀ t : ℝ, 0 < t → ENNReal.ofReal t * P {ω | t ≤ (min (S ω) N).toReal}
        ≤ ∫⁻ ω in {ω | t ≤ (min (S ω) N).toReal}, ENNReal.ofReal ‖X T ω‖ ∂P := by
      intro t ht
      rcases le_or_gt t N with htN | htN
      · have hset : {ω | t ≤ (min (S ω) N).toReal} = {ω | ((t.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ S ω} := by
          ext ω
          simp only [Set.mem_ofPred_eq]
          rw [← ENNReal.ofReal_le_iff_le_toReal (hmin_ne ω), le_min_iff]
          have : ENNReal.ofReal t ≤ N := by
            rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal htN
          simp only [this, and_true]
          rfl
        rw [hset]
        exact hweakS t.toNNReal
      · have hset : {ω | t ≤ (min (S ω) N).toReal} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          exact (hbound ω).trans_lt htN
        simp [hset]
    have key := lintegral_rpow_le_of_weak_of_bounded (P := P) (f := fun ω ↦ ‖X T ω‖)
      (h := fun ω ↦ (min (S ω) N).toReal) hXT (hSm.min measurable_const).ennreal_toReal
      (fun ω ↦ norm_nonneg _) (fun ω ↦ ENNReal.toReal_nonneg) hbound hweak hp
    have e1 : ∫⁻ ω, (min (S ω) N) ^ p ∂P = ∫⁻ ω, ENNReal.ofReal ((min (S ω) N).toReal ^ p) ∂P :=
      lintegral_congr fun ω ↦ by
        rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
          ENNReal.ofReal_toReal (hmin_ne ω)]
    have e2 : ∫⁻ ω, ‖X T ω‖ₑ ^ p ∂P = ∫⁻ ω, ENNReal.ofReal (‖X T ω‖ ^ p) ∂P :=
      lintegral_congr fun ω ↦ by rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
    rw [e1, e2]
    exact key
  have hlim : ∫⁻ ω, S ω ^ p ∂P = ⨆ N : ℕ, ∫⁻ ω, (min (S ω) N) ^ p ∂P := by
    have h := lintegral_iSup (μ := P) (f := fun (N : ℕ) ω ↦ (min (S ω) N) ^ p)
      (fun N ↦ (hSm.min measurable_const).pow_const p)
      (fun N M hNM ω ↦ ENNReal.rpow_le_rpow (min_le_min le_rfl (Nat.cast_le.2 hNM)) hp0.le)
    beta_reduce at h
    rw [← h]
    refine lintegral_congr fun ω ↦ ?_
    have hsup : ⨆ N : ℕ, min (S ω) (N : ℝ≥0∞) = S ω := by
      rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
    rw [← Monotone.map_iSup_of_continuousAt (f := fun x : ℝ≥0∞ ↦ x ^ p)
      (g := fun N : ℕ ↦ min (S ω) (N : ℝ≥0∞)) ENNReal.continuous_rpow_const.continuousAt
      (ENNReal.monotone_rpow_of_nonneg hp0.le) (by simp [hp0]), hsup]
  show ∫⁻ ω, S ω ^ p ∂P ≤ _
  rw [hlim]
  exact iSup_le hN

theorem integral_iSup_norm_rpow_le (hmar : Martingale X 𝓕 P)
    (hX_cont : ∀ ω, IsRightContinuous (X · ω)) {p : ℝ} (hp : 1 < p) :
    ∫⁻ ω, (⨆ t, ‖X t ω‖ₑ) ^ p ∂P ≤
      (.ofReal ((p / (p - 1)) ^ p : ℝ)) * ⨆ t, ∫⁻ ω, ‖X t ω‖ₑ ^ p ∂P := by
  have hp0 : 0 < p := by linarith
  -- a countable cofinal set of times: a dense countable set and the top element, if any
  obtain ⟨D₀, hD₀c, hD₀d⟩ := TopologicalSpace.exists_countable_dense ι
  set D : Set ι := D₀ ∪ {x | IsTop x} with hD
  have hDc : D.Countable := hD₀c.union (Set.Subsingleton.countable fun x hx y hy ↦
    le_antisymm (hy x) (hx y))
  have hcof : ∀ t, ∃ d ∈ D, t ≤ d := by
    intro t
    by_cases ht : IsTop t
    · exact ⟨t, Or.inr ht, le_rfl⟩
    · obtain ⟨s, hs⟩ : ∃ s, t < s := by simpa [IsTop] using ht
      obtain ⟨d, hdD, hd⟩ := hD₀d.exists_mem_open isOpen_Ioi ⟨s, hs⟩
      exact ⟨d, Or.inl hdD, le_of_lt hd⟩
  have : Countable D := hDc.to_subtype
  set F : D → Ω → ℝ≥0∞ := fun d ω ↦ (⨆ t ≤ (d : ι), ‖X t ω‖ₑ) ^ p with hF
  have hFm : ∀ d, Measurable (F d) := fun d ↦
    (measurable_iSup_le_enorm hmar hX_cont d).pow_const p
  have hFmono : Monotone F := fun d e hde ω ↦ ENNReal.rpow_le_rpow
    (iSup₂_le fun t ht ↦ le_iSup₂_of_le (f := fun t (_ : t ≤ (e : ι)) ↦ ‖X t ω‖ₑ) t
      (ht.trans hde) le_rfl) hp0.le
  have hsup : ∀ ω, (⨆ t, ‖X t ω‖ₑ) ^ p = ⨆ d, F d ω := by
    intro ω
    have : ⨆ t, ‖X t ω‖ₑ = ⨆ d : D, ⨆ t ≤ (d : ι), ‖X t ω‖ₑ := by
      refine le_antisymm (iSup_le fun t ↦ ?_) (iSup_le fun d ↦ iSup₂_le fun t _ ↦ le_iSup (fun t ↦ ‖X t ω‖ₑ) t)
      obtain ⟨d, hdD, htd⟩ := hcof t
      exact le_iSup_of_le ⟨d, hdD⟩ (le_iSup₂_of_le (f := fun t (_ : t ≤ d) ↦ ‖X t ω‖ₑ) t htd le_rfl)
    rw [this, Monotone.map_iSup_of_continuousAt (f := fun x : ℝ≥0∞ ↦ x ^ p)
      ENNReal.continuous_rpow_const.continuousAt (ENNReal.monotone_rpow_of_nonneg hp0.le)
      (by simp [hp0])]
  simp_rw [hsup]
  rw [lintegral_iSup_directed_of_measurable hFm hFmono.directed_le]
  refine iSup_le fun d ↦ (integral_iSup_le_norm_rpow_le hmar d hX_cont hp).trans ?_
  exact mul_le_mul' le_rfl (le_iSup (fun t ↦ ∫⁻ ω, ‖X t ω‖ₑ ^ p ∂P) d)

end ProbabilityTheory
