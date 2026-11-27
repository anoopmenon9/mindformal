/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.A1067NativeFlowKernel.Bdg
import MindFormal.Tools.ReflectedGlobal
import MindFormal.Tools.A617Settling.FiniteEnergy
set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! **Higher-moment stability of the reflected equation** (P3-14 §1, the estimate behind P3-12 (6)
and P3-61 (C3)). Two reflected equations on one ground, with coefficients `c, c'` bounded by `K`,
Lipschitz in the state with constant `L`, and differing by at most a deterministic `δ_b(u)` in the
drift and `δ_σ(u)` in each amplitude entry, started at deterministic states `x₀, x₀'`: at each even
exponent `P = 2m + 2`, the mean `P`-th power of the running maximum of the difference of their
solutions on `[0, T]` is at most a constant times
`‖x₀ − x₀'‖^P + (∫₀ᵀ δ_b)^P + (∫₀ᵀ δ_σ²)^{P/2}`.
The reflection multiplies the free paths' difference by its constant; the drift difference is
handled by Hölder's inequality in time, the integrals against the sources by the even maximal bound;
the resulting integral inequality closes by Grönwall's lemma. -/

namespace MindFormal.A1067NativeFlowKernel
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set GroupsWorld ItoFiltration A783TwiceDynkin
open MathFin.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open scoped NNReal ENNReal Topology

/-- Hölder in time: `(∫ f)^p ≤ ν(univ)^{p−1} ∫ f^p` for `p ≥ 1`. -/
theorem lintegral_rpow_le {α : Type*} [MeasurableSpace α] (ν : Measure α) {f : α → ℝ≥0∞}
    (hf : AEMeasurable f ν) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, f x ∂ν) ^ p ≤ ν univ ^ (p - 1) * ∫⁻ x, f x ^ p ∂ν := by
  rcases eq_or_lt_of_le hp with h1 | h1
  · subst h1; simp
  have hpq : p.HolderConjugate (p / (p - 1)) := .conjExponent h1
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq hf (aemeasurable_const (b := (1 : ℝ≥0∞)))
  have e1 : ∫⁻ a, (f * fun _ ↦ (1 : ℝ≥0∞) : α → ℝ≥0∞) a ∂ν = ∫⁻ a, f a ∂ν :=
    lintegral_congr fun a ↦ by simp
  have e2 : ∫⁻ _a, (1 : ℝ≥0∞) ^ (p / (p - 1)) ∂ν = ν univ := by simp
  rw [e1, e2] at h
  have hp0 : 0 < p := by linarith
  calc (∫⁻ x, f x ∂ν) ^ p
      ≤ ((∫⁻ x, f x ^ p ∂ν) ^ (1 / p) * ν univ ^ (1 / (p / (p - 1)))) ^ p :=
        ENNReal.rpow_le_rpow h hp0.le
    _ = ν univ ^ (p - 1) * ∫⁻ x, f x ^ p ∂ν := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one, mul_comm]
        congr 2
        field_simp

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- Predictable almost-everywhere statements hold, on almost every path, at almost every time of
`(0, T]`. -/
theorem ae_ae_of_ae_predMeasure {T : ℝ≥0} {P : ℝ≥0 × Ω → Prop}
    (hP : MeasurableSet[ℱ.predictable] {z | P z}) (h : ∀ᵐ z ∂(predMeasure ℱ μ T), P z) :
    ∀ᵐ ω ∂μ, ∀ᵐ u ∂(timeMeasure.restrict (Ioc 0 T)), P (u, ω) := by
  have hc : MeasurableSet[ℱ.predictable] {z | P z}ᶜ := hP.compl
  have h0 : predMeasure ℱ μ T {z | P z}ᶜ = 0 := ae_iff.mp h
  rw [predMeasure, trim_measurableSet_eq ℱ.predictable_le_prod hc] at h0
  have hprod : ∀ᵐ z ∂((MathFin.ItoIntegralCLM.timeMeasure_T T).prod μ), P z := ae_iff.mpr h0
  have hsw := (Measure.ae_ae_comm (μ := MathFin.ItoIntegralCLM.timeMeasure_T T) (ν := μ)
    (p := fun u ω ↦ P (u, ω)) (ℱ.predictable_le_prod _ hP)).mp
    (Measure.ae_ae_of_ae_prod hprod)
  exact hsw

theorem enorm_le_sum_enorm (v : I → ℝ) : ‖v‖ₑ ≤ ∑ i, ‖v i‖ₑ := by
  have hle : ‖v‖ ≤ ∑ i, ‖v i‖ := (pi_norm_le_iff_of_nonneg
    (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)).mpr fun i ↦
      Finset.single_le_sum (f := fun i ↦ ‖v i‖) (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)
  rw [← ofReal_norm]
  calc ENNReal.ofReal ‖v‖ ≤ ENNReal.ofReal (∑ i, ‖v i‖) := ENNReal.ofReal_le_ofReal hle
    _ = ∑ i, ‖v i‖ₑ := by
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ norm_nonneg _]
      exact Finset.sum_congr rfl fun j _ ↦ ofReal_norm _

/-- **Two coefficient families at a deterministic gap**: Lipschitz in the state with constant at
most `L`, the drifts differing by at most `δ_b(u)` and each amplitude entry by at most `δ_σ(u)` at
time `u`. -/
structure CoeffGap (c c' : LipschitzCoeff ℱ I J) (L : ℝ≥0) (δb δσ : ℝ≥0 × Ω → ℝ≥0∞) : Prop where
  lip : c.L ≤ L
  lip' : c'.L ≤ L
  drift : ∀ z x, ‖c.drift z x - c'.drift z x‖ₑ ≤ δb z
  amp : ∀ z x i k, ‖c.amp z x i k - c'.amp z x i k‖ₑ ≤ δσ z

namespace CoeffGap

variable {c c' : LipschitzCoeff ℱ I J} {L : ℝ≥0} {δb δσ : ℝ≥0 × Ω → ℝ≥0∞}
  (hg : CoeffGap c c' L δb δσ)
include hg

theorem drift_le (z : ℝ≥0 × Ω) (x x' : I → ℝ) :
    ‖c.drift z x - c'.drift z x'‖ₑ ≤ L * ‖x - x'‖ₑ + δb z := by
  calc ‖c.drift z x - c'.drift z x'‖ₑ
      = ‖(c.drift z x - c.drift z x') + (c.drift z x' - c'.drift z x')‖ₑ := by
        congr 1; abel
    _ ≤ ‖c.drift z x - c.drift z x'‖ₑ + ‖c.drift z x' - c'.drift z x'‖ₑ := enorm_add_le _ _
    _ ≤ c.L * ‖x - x'‖ₑ + δb z := add_le_add (c.enorm_drift_sub_le z x x') (hg.drift z x')
    _ ≤ L * ‖x - x'‖ₑ + δb z := by gcongr; exact_mod_cast hg.lip

theorem amp_le (z : ℝ≥0 × Ω) (x x' : I → ℝ) (i : I) (k : J) :
    ‖c.amp z x i k - c'.amp z x' i k‖ₑ ≤ L * ‖x - x'‖ₑ + δσ z := by
  calc ‖c.amp z x i k - c'.amp z x' i k‖ₑ
      = ‖(c.amp z x i k - c.amp z x' i k) + (c.amp z x' i k - c'.amp z x' i k)‖ₑ := by
        congr 1; abel
    _ ≤ ‖c.amp z x i k - c.amp z x' i k‖ₑ + ‖c.amp z x' i k - c'.amp z x' i k‖ₑ :=
        enorm_add_le _ _
    _ ≤ c.L * ‖x - x'‖ₑ + δσ z := add_le_add (c.enorm_amp_sub_le z x x' i k) (hg.amp z x' i k)
    _ ≤ L * ‖x - x'‖ₑ + δσ z := by gcongr; exact_mod_cast hg.lip

end CoeffGap

variable (hB : BrownianFiltration μ ℱ B) (reflect : PathReflection I)

/-- The difference of the integrals against the sources, coordinate by coordinate. -/
def gapNoise (c c' : LipschitzCoeff ℱ I J) {T : ℝ≥0}
    (X X' : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (i : I) (r : ℝ≥0) (ω : Ω) : ℝ :=
  itoVecCont B T (c.ampLp X i - c'.ampLp X' i) r ω

include hB in
/-- **The pathwise step**: up to `t ≤ T`, the running maximum of the difference of the two
reflected paths is at most the reflection's constant times the start gap, plus the time integral
of `L` times the states' gap plus `δ_b`, plus the coordinates' running maxima of the noise gap. -/
theorem iSup_solPath_sub_le {c c' : LipschitzCoeff ℱ I J} {L : ℝ≥0} {δb δσ : ℝ≥0 × Ω → ℝ≥0∞}
    (hg : CoeffGap c c' L δb δσ) {T : ℝ≥0} (x₀ x₀' : Ω → I → ℝ)
    (X X' : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (t : ℝ≥0) :
    ∀ᵐ ω ∂μ, (⨆ r ≤ t, ‖c.solPath B reflect x₀ X r ω -
        c'.solPath B reflect x₀' X' r ω‖ₑ) ≤
      reflect.lip * (‖x₀ ω - x₀' ω‖ₑ + ∫⁻ u in Ioc 0 t, (L * ‖X (u, ω) - X' (u, ω)‖ₑ + δb (u, ω))
        ∂timeMeasure + ∑ i, ⨆ r ≤ t, ‖gapNoise (B := B) c c' X X' i r ω‖ₑ) := by
  set β : ℝ≥0 × Ω → I → ℝ := fun z ↦ c.drift z (X z) - c'.drift z (X' z)
  filter_upwards [c.continuous_freePath hB x₀ X,
    c'.continuous_freePath hB x₀' X',
    ae_integrableOn_section ((c.memLp_drift X).integrable one_le_two),
    ae_integrableOn_section ((c'.memLp_drift X').integrable one_le_two),
    ae_all_iff.mpr fun i ↦ itoVecCont_sub hB T (c.ampLp X i) (c'.ampLp X' i)]
    with ω hf hf' hX hX' hM
  -- the free paths' difference
  have hdiff : ∀ r, c.freePath B x₀ X r ω - c'.freePath B x₀' X' r ω =
      (x₀ ω - x₀' ω) + driftPath β T r ω + fun i ↦ gapNoise (B := B) c c' X X' i r ω := by
    intro r
    have hsub : Ioc 0 (min r T) ⊆ Ioc 0 T := Ioc_subset_Ioc_right (min_le_right r T)
    have hd : driftPath (fun z ↦ c.drift z (X z)) T r ω -
        driftPath (fun z ↦ c'.drift z (X' z)) T r ω = driftPath β T r ω :=
      (integral_sub (hX.mono_set hsub) (hX'.mono_set hsub)).symm
    funext i
    have hMi := hM i r
    simp only [LipschitzCoeff.freePath, Pi.add_apply, Pi.sub_apply] at hMi ⊢
    rw [← congrFun hd i, Pi.sub_apply, gapNoise, ← hMi]
    ring
  -- each free-path difference up to `t`
  have hfree : ∀ s ≤ t, ‖c.freePath B x₀ X s ω -
      c'.freePath B x₀' X' s ω‖ₑ ≤ ‖x₀ ω - x₀' ω‖ₑ +
        ∫⁻ u in Ioc 0 t, (L * ‖X (u, ω) - X' (u, ω)‖ₑ + δb (u, ω)) ∂timeMeasure +
          ∑ i, ⨆ r ≤ t, ‖gapNoise (B := B) c c' X X' i r ω‖ₑ := by
    intro s hs
    rw [hdiff s]
    refine (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans (add_le_add le_rfl ?_))
      ((enorm_le_sum_enorm _).trans (Finset.sum_le_sum fun i _ ↦
        le_iSup₂_of_le (f := fun r (_ : r ≤ t) ↦ ‖gapNoise (B := B) c c' X X' i r ω‖ₑ)
          s hs le_rfl)))
    refine (enorm_driftPath_le β T s ω).trans ?_
    refine (lintegral_mono_set (Ioc_subset_Ioc_right ((min_le_left s T).trans hs))).trans ?_
    exact lintegral_mono fun u ↦ hg.drift_le (u, ω) (X (u, ω)) (X' (u, ω))
  refine iSup₂_le fun r hr ↦ ?_
  unfold LipschitzCoeff.solPath
  refine (enorm_reflectPath_sub_le reflect T hf hf' r).trans ?_
  gcongr
  exact iSup₂_le fun s hs ↦ hfree s (hs.trans hr)

/-- The sum of a start, a drift and finitely many coordinates, to an exponent `p ≥ 1`. -/
theorem rpow_add_add_sum_le (a b : ℝ≥0∞) (m : I → ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) :
    (a + b + ∑ i, m i) ^ p ≤
      ((Fintype.card I + 2 : ℕ) : ℝ≥0∞) ^ (p - 1) * (a ^ p + b ^ p + ∑ i, m i ^ p) := by
  classical
  let f : Option (Option I) → ℝ≥0∞ := fun o ↦ o.elim a fun o' ↦ o'.elim b m
  have hs : ∑ o, f o = a + b + ∑ i, m i := by
    simp only [f, Fintype.sum_option, Option.elim]; ring
  have hs' : ∑ o, f o ^ p = a ^ p + b ^ p + ∑ i, m i ^ p := by
    simp only [f, Fintype.sum_option, Option.elim]; ring
  have h := ENNReal.rpow_sum_le_const_mul_sum_rpow (s := Finset.univ) (f := f) hp
  rw [hs, hs', Finset.card_univ, Fintype.card_option, Fintype.card_option] at h
  simpa [add_assoc] using h

section Expectation

variable {c c' : LipschitzCoeff ℱ I J} {L : ℝ≥0} {δb δσ : ℝ≥0 × Ω → ℝ≥0∞} {T : ℝ≥0}

include hB in
/-- **The states' gap on the cut is the solutions' gap**, integrated in time; at each time it is
at most the running maximum up to that time. -/
theorem cut_state_gap_le (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    {x₀ x₀' : Ω → I → ℝ} (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀' : StronglyMeasurable[ℱ 0] x₀')
    (X X' : Lp (I → ℝ) 2 (predMeasure ℱ μ T))
    (hX : X =ᵐ[predMeasure ℱ μ T] fun z ↦ c.solPath B reflect x₀ X z.1 z.2)
    (hX' : X' =ᵐ[predMeasure ℱ μ T] fun z ↦ c'.solPath B reflect x₀' X' z.1 z.2)
    {p : ℝ} (hp : 0 ≤ p) (t : ℝ≥0) :
    ∫⁻ z in cutSet t, ‖X z - X' z‖ₑ ^ p ∂(predMeasure ℱ μ T) ≤
      ∫⁻ u in Ioc 0 (min t T), ∫⁻ ω, (⨆ r ≤ u, ‖c.solPath B reflect x₀ X r ω -
        c'.solPath B reflect x₀' X' r ω‖ₑ) ^ p ∂μ ∂timeMeasure := by
  have hS := c.stronglyMeasurable_solPath hB reflect hnull hx₀ X
  have hS' := c'.stronglyMeasurable_solPath hB reflect hnull hx₀' X'
  have hg : Measurable[ℱ.predictable] fun z : ℝ≥0 × Ω ↦
      ‖c.solPath B reflect x₀ X z.1 z.2 -
        c'.solPath B reflect x₀' X' z.1 z.2‖ₑ ^ p := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (hS.sub hS').measurable.enorm.pow_const p
  have hcongr : ∫⁻ z in cutSet t, ‖X z - X' z‖ₑ ^ p ∂(predMeasure ℱ μ T) =
      ∫⁻ z in cutSet t, ‖c.solPath B reflect x₀ X z.1 z.2 -
        c'.solPath B reflect x₀' X' z.1 z.2‖ₑ ^ p ∂(predMeasure ℱ μ T) := by
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hX, hX'] with z h1 h2
    rw [h1, h2]
  rw [hcongr, lintegral_cutSet' hg]
  refine lintegral_mono fun u ↦ lintegral_mono fun ω ↦ ?_
  exact ENNReal.rpow_le_rpow (le_iSup₂_of_le (f := fun r (_ : r ≤ u) ↦
    ‖c.solPath B reflect x₀ X r ω - c'.solPath B reflect x₀' X' r ω‖ₑ)
    u le_rfl le_rfl) hp


theorem ofReal_integral_le_lintegral {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) : ENNReal.ofReal (∫ a, f a ∂ν) ≤ ∫⁻ a, ENNReal.ofReal (f a) ∂ν := by
  calc ENNReal.ofReal (∫ a, f a ∂ν) ≤ ‖∫ a, f a ∂ν‖ₑ := by
        rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ ∫⁻ a, ‖f a‖ₑ ∂ν := enorm_integral_le_lintegral_enorm _
    _ = _ := lintegral_congr fun a ↦ by rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hf a)]

theorem add_pow_succ_le (a b : ℝ≥0∞) (n : ℕ) :
    (a + b) ^ (n + 1) ≤ 2 ^ n * (a ^ (n + 1) + b ^ (n + 1)) := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := ((n + 1 : ℕ) : ℝ))
    (by exact_mod_cast Nat.succ_pos n)
  have e : ((n + 1 : ℕ) : ℝ) - 1 = ((n : ℕ) : ℝ) := by push_cast; ring
  rw [e] at h
  simpa only [ENNReal.rpow_natCast] using h

/-- Hölder on `(0, t]`. -/
theorem lintegral_time_rpow_le {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) {p : ℝ} (hp : 1 ≤ p)
    (t : ℝ≥0) :
    (∫⁻ u in Ioc 0 t, f u ∂timeMeasure) ^ p ≤
      (t : ℝ≥0∞) ^ (p - 1) * ∫⁻ u in Ioc 0 t, f u ^ p ∂timeMeasure := by
  have h := lintegral_rpow_le (timeMeasure.restrict (Ioc 0 t)) hf.aemeasurable hp
  rwa [Measure.restrict_apply_univ, timeMeasure_Ioc_zero] at h

theorem lintegral_time_pow_le {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) (n : ℕ) (t : ℝ≥0) :
    (∫⁻ u in Ioc 0 t, f u ∂timeMeasure) ^ (n + 1) ≤
      (t : ℝ≥0∞) ^ n * ∫⁻ u in Ioc 0 t, f u ^ (n + 1) ∂timeMeasure := by
  have h := lintegral_time_rpow_le hf (p := ((n + 1 : ℕ) : ℝ)) (by exact_mod_cast Nat.succ_pos n) t
  have e : ((n + 1 : ℕ) : ℝ) - 1 = ((n : ℕ) : ℝ) := by push_cast; ring
  rw [e] at h
  simpa only [ENNReal.rpow_natCast] using h

/-- **The drift part.** -/
theorem lintegral_drift_gap_le (X X' : Lp (I → ℝ) 2 (predMeasure ℱ μ T))
    {p : ℝ} (hp : 1 ≤ p) {t : ℝ≥0} (ht : t ≤ T) :
    ∫⁻ ω, (∫⁻ u in Ioc 0 t, (L * ‖X (u, ω) - X' (u, ω)‖ₑ + δb (u, ω)) ∂timeMeasure) ^ p ∂μ ≤
      2 ^ (p - 1) * ((L : ℝ≥0∞) ^ p * (t : ℝ≥0∞) ^ (p - 1) *
        ∫⁻ z in cutSet t, ‖X z - X' z‖ₑ ^ p ∂(predMeasure ℱ μ T) +
          ∫⁻ ω, (∫⁻ u in Ioc 0 t, δb (u, ω) ∂timeMeasure) ^ p ∂μ) := by
  have hp0 : 0 ≤ p := by linarith
  have hXm' : Measurable[ℱ.predictable] fun z : ℝ≥0 × Ω ↦ ‖X z - X' z‖ₑ := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact ((Lp.stronglyMeasurable X).sub (Lp.stronglyMeasurable X')).measurable.enorm
  have hXm : Measurable fun z : ℝ≥0 × Ω ↦ ‖X z - X' z‖ₑ := hXm'.mono ℱ.predictable_le_prod le_rfl
  have hXp : Measurable[ℱ.predictable] fun z : ℝ≥0 × Ω ↦ ‖X z - X' z‖ₑ ^ p := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact ((Lp.stronglyMeasurable X).sub (Lp.stronglyMeasurable X')).measurable.enorm.pow_const p
  have hpt : ∀ ω, (∫⁻ u in Ioc 0 t, (L * ‖X (u, ω) - X' (u, ω)‖ₑ + δb (u, ω)) ∂timeMeasure) ^ p ≤
      2 ^ (p - 1) * ((L : ℝ≥0∞) ^ p * (t : ℝ≥0∞) ^ (p - 1) *
        ∫⁻ u in Ioc 0 t, ‖X (u, ω) - X' (u, ω)‖ₑ ^ p ∂timeMeasure +
          (∫⁻ u in Ioc 0 t, δb (u, ω) ∂timeMeasure) ^ p) := by
    intro ω
    have hmω : Measurable fun u ↦ ‖X (u, ω) - X' (u, ω)‖ₑ := hXm.comp measurable_prodMk_right
    rw [lintegral_add_left (hmω.const_mul _), lintegral_const_mul _ hmω]
    refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp).trans ?_
    gcongr
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, mul_assoc]
    gcongr
    exact lintegral_time_rpow_le hmω hp t
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  have h2 : (2 : ℝ≥0∞) ^ (p - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  have hLt : (L : ℝ≥0∞) ^ p * (t : ℝ≥0∞) ^ (p - 1) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0 (by simp))
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
  have hm1 : Measurable fun ω ↦ (L : ℝ≥0∞) ^ p * (t : ℝ≥0∞) ^ (p - 1) *
      ∫⁻ u in Ioc 0 t, ‖X (u, ω) - X' (u, ω)‖ₑ ^ p ∂timeMeasure := by
    refine Measurable.const_mul ?_ _
    exact ((hXm.pow_const p).comp measurable_swap).lintegral_prod_right'
  rw [lintegral_const_mul' _ _ h2, lintegral_add_left hm1, lintegral_const_mul' _ _ hLt,
    lintegral_cutSet hXp, min_eq_left ht]

include hB in
/-- **The noise part**: the even maximal bound for one coordinate of the noise gap, with its
energy bounded by the state gap and `δ_σ`. -/
theorem lintegral_noise_gap_le (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hg : CoeffGap c c' L δb δσ) (X X' : Lp (I → ℝ) 2 (predMeasure ℱ μ T))
    (m : ℕ) (i : I) {t : ℝ≥0} (ht : t ≤ T) :
    ∫⁻ ω, (⨆ r ≤ t, ‖gapNoise (B := B) c c' X X' i r ω‖ₑ) ^ ((2 * m + 2 : ℕ) : ℝ) ∂μ ≤
      ENNReal.ofReal (bdgConst m) * ((2 * Fintype.card J : ℝ≥0∞) ^ (m + 1) * 2 ^ m *
        ((L : ℝ≥0∞) ^ (2 * (m + 1)) * (t : ℝ≥0∞) ^ m *
          ∫⁻ z in cutSet t, ‖X z - X' z‖ₑ ^ ((2 * m + 2 : ℕ) : ℝ) ∂(predMeasure ℱ μ T) +
            ∫⁻ ω, (∫⁻ u in Ioc 0 t, δσ (u, ω) ^ 2 ∂timeMeasure) ^ (m + 1) ∂μ)) := by
  set g : J → Lp ℝ 2 (predMeasure ℱ μ T) := c.ampLp X i - c'.ampLp X' i
  set f : OriginalRow ℱ μ T J := A617Settling.finiteRow T g
  have hspec := itoVecCont_spec hB T g
  have hNv : ∀ᵐ ω ∂μ, ∀ s, gapNoise (B := B) c c' X X' i s ω = rowCont hB T f s ω := by
    filter_upwards [rowCont_finite hB T f] with ω h s
    exact (h s).symm
  have hbdg := bdg_even_ae hnull f hspec.1 hspec.2.2.1 hspec.2.1 hNv m ht
  refine hbdg.trans (mul_le_mul' le_rfl ?_)
  have hXm' : Measurable[ℱ.predictable] fun z : ℝ≥0 × Ω ↦ ‖X z - X' z‖ₑ := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact ((Lp.stronglyMeasurable X).sub (Lp.stronglyMeasurable X')).measurable.enorm
  have hXm : Measurable fun z : ℝ≥0 × Ω ↦ ‖X z - X' z‖ₑ := hXm'.mono ℱ.predictable_le_prod le_rfl
  -- the loading gap is the amplitude gap at the two states, predictably almost everywhere
  have hidm : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω |
      ∀ k, f k z = c.amp z (X z) i k - c'.amp z (X' z) i k} := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun k : J ↦ ?_
    exact (Lp.stronglyMeasurable (f k)).measurableSet_eq_fun
      ((c.stronglyMeasurable_amp (Lp.stronglyMeasurable X).measurable i k).sub
        (c'.stronglyMeasurable_amp (Lp.stronglyMeasurable X').measurable i k))
  have hid : ∀ᵐ z ∂(predMeasure ℱ μ T), ∀ k, f k z = c.amp z (X z) i k - c'.amp z (X' z) i k := by
    filter_upwards [ae_all_iff.mpr fun k : J ↦ Lp.coeFn_sub (c.ampLp X i k) (c'.ampLp X' i k),
      ae_all_iff.mpr fun k : J ↦ c.coeFn_ampLp X i k,
      ae_all_iff.mpr fun k : J ↦ c'.coeFn_ampLp X' i k] with z h1 h2 h3 k
    change (c.ampLp X i - c'.ampLp X' i) k z = _
    rw [Pi.sub_apply, h1 k, Pi.sub_apply, h2 k, h3 k]
  have hid' := ae_ae_of_ae_predMeasure hidm hid
  -- the energy, path by path
  have hpath : ∀ᵐ ω ∂μ, ENNReal.ofReal (∫ s in Ioc 0 t, rowEnergyDensity f (s, ω) ∂timeMeasure) ≤
      2 * Fintype.card J * ((L : ℝ≥0∞) ^ 2 * ∫⁻ u in Ioc 0 t, ‖X (u, ω) - X' (u, ω)‖ₑ ^ 2
        ∂timeMeasure + ∫⁻ u in Ioc 0 t, δσ (u, ω) ^ 2 ∂timeMeasure) := by
    filter_upwards [hid'] with ω hω
    refine (ofReal_integral_le_lintegral fun u ↦ rowEnergyDensity_nonneg f _).trans ?_
    have hmω : Measurable fun u ↦ ‖X (u, ω) - X' (u, ω)‖ₑ := hXm.comp measurable_prodMk_right
    have hpt : ∀ᵐ u ∂(timeMeasure.restrict (Ioc 0 t)), ENNReal.ofReal (rowEnergyDensity f (u, ω))
        ≤ 2 * Fintype.card J * ((L : ℝ≥0∞) ^ 2 * ‖X (u, ω) - X' (u, ω)‖ₑ ^ 2 + δσ (u, ω) ^ 2) := by
      have hω' := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht) hω
      filter_upwards [hω'] with u hu
      rw [rowEnergyDensity_eq, tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun k _ ↦ sq_nonneg _]
      have hk : ∀ k, ENNReal.ofReal (f k (u, ω) ^ 2) ≤
          2 * ((L : ℝ≥0∞) ^ 2 * ‖X (u, ω) - X' (u, ω)‖ₑ ^ 2 + δσ (u, ω) ^ 2) := by
        intro k
        rw [hu k, ← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.enorm_eq_ofReal_abs]
        refine (pow_le_pow_left₀ bot_le (hg.amp_le (u, ω) (X (u, ω)) (X' (u, ω)) i k) 2).trans ?_
        refine (add_sq_le_two _ _).trans (le_of_eq ?_)
        rw [mul_pow]
      calc ∑ k, ENNReal.ofReal (f k (u, ω) ^ 2)
          ≤ ∑ _k : J, 2 * ((L : ℝ≥0∞) ^ 2 * ‖X (u, ω) - X' (u, ω)‖ₑ ^ 2 + δσ (u, ω) ^ 2) :=
            Finset.sum_le_sum fun k _ ↦ hk k
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    refine (lintegral_mono_ae hpt).trans (le_of_eq ?_)
    rw [lintegral_const_mul' _ _ (by simp [ENNReal.mul_eq_top]),
      lintegral_add_left ((hmω.pow_const 2).const_mul _),
      lintegral_const_mul' _ _ (by simp)]
  -- to the power `m + 1`, then integrate over paths
  have hpow : ∀ᵐ ω ∂μ, ENNReal.ofReal (∫ s in Ioc 0 t, rowEnergyDensity f (s, ω) ∂timeMeasure)
      ^ (m + 1) ≤ (2 * Fintype.card J : ℝ≥0∞) ^ (m + 1) * 2 ^ m *
        ((L : ℝ≥0∞) ^ (2 * (m + 1)) * (t : ℝ≥0∞) ^ m *
          ∫⁻ u in Ioc 0 t, ‖X (u, ω) - X' (u, ω)‖ₑ ^ ((2 * m + 2 : ℕ) : ℝ) ∂timeMeasure +
            (∫⁻ u in Ioc 0 t, δσ (u, ω) ^ 2 ∂timeMeasure) ^ (m + 1)) := by
    filter_upwards [hpath] with ω hω
    have hmω : Measurable fun u ↦ ‖X (u, ω) - X' (u, ω)‖ₑ := hXm.comp measurable_prodMk_right
    refine (pow_le_pow_left₀ bot_le hω (m + 1)).trans ?_
    rw [mul_pow, mul_assoc]
    gcongr
    refine (add_pow_succ_le _ _ m).trans ?_
    gcongr
    rw [mul_pow, ← pow_mul, mul_comm 2 (m + 1), mul_assoc]
    gcongr
    refine (lintegral_time_pow_le (f := fun u ↦ ‖X (u, ω) - X' (u, ω)‖ₑ ^ 2)
      (hmω.pow_const 2) m t).trans (le_of_eq ?_)
    congr 1
    refine lintegral_congr fun u ↦ ?_
    rw [← pow_mul, ← ENNReal.rpow_natCast]
    congr 1
    try push_cast
    try ring
  refine (lintegral_mono_ae hpow).trans (le_of_eq ?_)
  have hm1 : Measurable fun ω ↦ (L : ℝ≥0∞) ^ (2 * (m + 1)) * (t : ℝ≥0∞) ^ m *
      ∫⁻ u in Ioc 0 t, ‖X (u, ω) - X' (u, ω)‖ₑ ^ ((2 * m + 2 : ℕ) : ℝ) ∂timeMeasure := by
    refine Measurable.const_mul ?_ _
    exact ((hXm.pow_const _).comp measurable_swap).lintegral_prod_right'
  have hXp : Measurable[ℱ.predictable] fun z : ℝ≥0 × Ω ↦
      ‖X z - X' z‖ₑ ^ ((2 * m + 2 : ℕ) : ℝ) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact hXm'.pow_const _
  have hc1 : (2 * Fintype.card J : ℝ≥0∞) ^ (m + 1) * 2 ^ m ≠ ∞ := by
    apply ENNReal.mul_ne_top <;> apply ENNReal.pow_ne_top <;> simp [ENNReal.mul_eq_top]
  have hc2 : (L : ℝ≥0∞) ^ (2 * (m + 1)) * (t : ℝ≥0∞) ^ m ≠ ∞ := by
    apply ENNReal.mul_ne_top <;> apply ENNReal.pow_ne_top <;> simp
  rw [lintegral_const_mul' _ _ hc1, lintegral_add_left hm1,
    lintegral_const_mul' _ _ hc2, lintegral_cutSet hXp, min_eq_left ht]

/-- The multiplier of the stability estimate's sum. -/
def stabKappa (lip : ℝ≥0) (m : ℕ) (I : Type*) [Fintype I] : ℝ≥0∞ :=
  (lip : ℝ≥0∞) ^ ((2 * m + 2 : ℕ) : ℝ) *
    ((Fintype.card I + 2 : ℕ) : ℝ≥0∞) ^ (((2 * m + 2 : ℕ) : ℝ) - 1)

/-- The noise constant: the even maximal bound times the energy's split. -/
def stabNoise (m : ℕ) (J : Type*) [Fintype J] : ℝ≥0∞ :=
  ENNReal.ofReal (bdgConst m) * ((2 * Fintype.card J : ℝ≥0∞) ^ (m + 1) * 2 ^ m)

/-- **The stability estimate's rate.** -/
def stabRate (lip L T : ℝ≥0) (m : ℕ) (I J : Type*) [Fintype I] [Fintype J] : ℝ≥0∞ :=
  stabKappa lip m I * (2 ^ (((2 * m + 2 : ℕ) : ℝ) - 1) * ((L : ℝ≥0∞) ^ ((2 * m + 2 : ℕ) : ℝ) *
    (T : ℝ≥0∞) ^ (((2 * m + 2 : ℕ) : ℝ) - 1)) +
      Fintype.card I * (stabNoise m J * ((L : ℝ≥0∞) ^ (2 * (m + 1)) * (T : ℝ≥0∞) ^ m)))

/-- **The stability estimate's size of the data**: the start gap and the coefficient gaps. -/
def stabData (lip T : ℝ≥0) (m : ℕ) (I J : Type*) [Fintype I] [Fintype J] (μ : Measure Ω)
    (x₀ x₀' : Ω → I → ℝ) (δb δσ : ℝ≥0 × Ω → ℝ≥0∞) : ℝ≥0∞ :=
  stabKappa lip m I * (∫⁻ ω, ‖x₀ ω - x₀' ω‖ₑ ^ ((2 * m + 2 : ℕ) : ℝ) ∂μ +
    2 ^ (((2 * m + 2 : ℕ) : ℝ) - 1) *
      ∫⁻ ω, (∫⁻ u in Ioc 0 T, δb (u, ω) ∂timeMeasure) ^ ((2 * m + 2 : ℕ) : ℝ) ∂μ +
    Fintype.card I * (stabNoise m J *
      ∫⁻ ω, (∫⁻ u in Ioc 0 T, δσ (u, ω) ^ 2 ∂timeMeasure) ^ (m + 1) ∂μ))

theorem stabRate_ne_top (lip L T : ℝ≥0) (m : ℕ) (I J : Type*) [Fintype I] [Fintype J] :
    stabRate lip L T m I J ≠ ∞ := by
  have hP : (0 : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
  have hP0 : (0 : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) := by positivity
  unfold stabRate stabKappa stabNoise
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hP0 (by simp))
    (ENNReal.rpow_ne_top_of_nonneg hP (by simp))) (ENNReal.add_ne_top.mpr ⟨?_, ?_⟩)
  · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hP (by simp))
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hP0 (by simp))
        (ENNReal.rpow_ne_top_of_nonneg hP (by simp)))
  · refine ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp [ENNReal.mul_eq_top]))
        (ENNReal.pow_ne_top (by simp)))) (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp))
          (ENNReal.pow_ne_top (by simp))))

include hB in
/-- **One step of the stability estimate**: up to `t ≤ T`, the mean `P`-th power of the running
maximum of the solutions' gap is at most the data's size plus the rate times its time integral. -/
theorem stab_step (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hg : CoeffGap c c' L δb δσ) (hδb : Measurable δb)
    {x₀ x₀' : Ω → I → ℝ} (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀' : StronglyMeasurable[ℱ 0] x₀')
    (X X' : Lp (I → ℝ) 2 (predMeasure ℱ μ T))
    (hX : X =ᵐ[predMeasure ℱ μ T] fun z ↦ c.solPath B reflect x₀ X z.1 z.2)
    (hX' : X' =ᵐ[predMeasure ℱ μ T] fun z ↦ c'.solPath B reflect x₀' X' z.1 z.2)
    (m : ℕ) {t : ℝ≥0} (ht : t ≤ T) :
    ∫⁻ ω, (⨆ r ≤ t, ‖c.solPath B reflect x₀ X r ω -
        c'.solPath B reflect x₀' X' r ω‖ₑ) ^ ((2 * m + 2 : ℕ) : ℝ) ∂μ ≤
      stabData reflect.lip T m I J μ x₀ x₀' δb δσ + stabRate reflect.lip L T m I J *
        ∫⁻ u in Ioc 0 t, ∫⁻ ω, (⨆ r ≤ u, ‖c.solPath B reflect x₀ X r ω -
          c'.solPath B reflect x₀' X' r ω‖ₑ) ^ ((2 * m + 2 : ℕ) : ℝ) ∂μ ∂timeMeasure := by
  set P : ℝ := ((2 * m + 2 : ℕ) : ℝ) with hPdef
  have hP1 : 1 ≤ P := by rw [hPdef]; push_cast; linarith
  have hP0 : 0 ≤ P := by linarith
  set a : Ω → ℝ≥0∞ := fun ω ↦ ‖x₀ ω - x₀' ω‖ₑ
  set b : Ω → ℝ≥0∞ := fun ω ↦
    ∫⁻ u in Ioc 0 t, (L * ‖X (u, ω) - X' (u, ω)‖ₑ + δb (u, ω)) ∂timeMeasure
  set mi : I → Ω → ℝ≥0∞ := fun i ω ↦ ⨆ r ≤ t, ‖gapNoise (B := B) c c' X X' i r ω‖ₑ
  set G : ℝ≥0 → ℝ≥0∞ := fun u ↦ ∫⁻ ω, (⨆ r ≤ u, ‖c.solPath B reflect x₀ X r ω -
    c'.solPath B reflect x₀' X' r ω‖ₑ) ^ P ∂μ
  set Q := ∫⁻ z in cutSet t, ‖X z - X' z‖ₑ ^ P ∂(predMeasure ℱ μ T)
  have hQ : Q ≤ ∫⁻ u in Ioc 0 t, G u ∂timeMeasure := by
    have h := cut_state_gap_le hB reflect hnull hx₀ hx₀' X X' hX hX' hP0 t
    rwa [min_eq_left ht] at h
  -- measurability of the pieces
  have hXm' : Measurable[ℱ.predictable] fun z : ℝ≥0 × Ω ↦ ‖X z - X' z‖ₑ := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact ((Lp.stronglyMeasurable X).sub (Lp.stronglyMeasurable X')).measurable.enorm
  have ham : Measurable a :=
    ((hx₀.mono (ℱ.le 0)).sub (hx₀'.mono (ℱ.le 0))).measurable.enorm
  have hbm : Measurable b := by
    have hj : Measurable fun p : Ω × ℝ≥0 ↦ L * ‖X (p.2, p.1) - X' (p.2, p.1)‖ₑ + δb (p.2, p.1) :=
      (((hXm'.mono ℱ.predictable_le_prod le_rfl).comp measurable_swap).const_mul _).add
        (hδb.comp measurable_swap)
    exact hj.lintegral_prod_right'
  have hmim : ∀ i, AEMeasurable (mi i) μ := fun i ↦
    aemeasurable_iSup_le
      (fun r ↦ (((itoVecCont_spec hB T _).2.2.1 r).mono (ℱ.le r)).measurable.enorm)
      (itoVecCont_spec hB T _).1 t
  -- the pathwise bound to the power `P`
  have hpt : ∀ᵐ ω ∂μ, (⨆ r ≤ t, ‖c.solPath B reflect x₀ X r ω -
      c'.solPath B reflect x₀' X' r ω‖ₑ) ^ P ≤
        stabKappa reflect.lip m I * (a ω ^ P + b ω ^ P + ∑ i, mi i ω ^ P) := by
    filter_upwards [iSup_solPath_sub_le hB reflect hg x₀ x₀' X X' t] with ω hω
    refine (ENNReal.rpow_le_rpow hω hP0).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hP0, stabKappa, mul_assoc]
    gcongr
    exact rpow_add_add_sum_le (a ω) (b ω) (fun i ↦ mi i ω) hP1
  refine (lintegral_mono_ae hpt).trans ?_
  have hκ : stabKappa reflect.lip m I ≠ ∞ := by
    unfold stabKappa
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hP0 (by simp))
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
  have hsum : ∫⁻ ω, (a ω ^ P + b ω ^ P + ∑ i, mi i ω ^ P) ∂μ =
      ∫⁻ ω, a ω ^ P ∂μ + ∫⁻ ω, b ω ^ P ∂μ + ∑ i, ∫⁻ ω, mi i ω ^ P ∂μ := by
    have h1 : ∫⁻ ω, (a ω ^ P + b ω ^ P + ∑ i, mi i ω ^ P) ∂μ =
        ∫⁻ ω, (a ω ^ P + b ω ^ P) ∂μ + ∫⁻ ω, ∑ i, mi i ω ^ P ∂μ :=
      lintegral_add_right' _ (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hmim i).pow_const P)
    have h2 : ∫⁻ ω, (a ω ^ P + b ω ^ P) ∂μ = ∫⁻ ω, a ω ^ P ∂μ + ∫⁻ ω, b ω ^ P ∂μ :=
      lintegral_add_left (ham.pow_const P) _
    rw [h1, h2, lintegral_finsetSum' _ fun i _ ↦ (hmim i).pow_const P]
  rw [lintegral_const_mul' _ _ hκ, hsum]
  -- the drift and the noise parts
  have hb := lintegral_drift_gap_le (μ := μ) (L := L) (δb := δb) X X' hP1 ht
  have hm := fun i ↦ lintegral_noise_gap_le hB hnull hg X X' m i ht
  have hδbT : ∫⁻ ω, (∫⁻ u in Ioc 0 t, δb (u, ω) ∂timeMeasure) ^ P ∂μ ≤
      ∫⁻ ω, (∫⁻ u in Ioc 0 T, δb (u, ω) ∂timeMeasure) ^ P ∂μ :=
    lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (lintegral_mono_set (Ioc_subset_Ioc_right ht)) hP0
  have hδσT : ∫⁻ ω, (∫⁻ u in Ioc 0 t, δσ (u, ω) ^ 2 ∂timeMeasure) ^ (m + 1) ∂μ ≤
      ∫⁻ ω, (∫⁻ u in Ioc 0 T, δσ (u, ω) ^ 2 ∂timeMeasure) ^ (m + 1) ∂μ :=
    lintegral_mono fun ω ↦ pow_le_pow_left₀ bot_le
      (lintegral_mono_set (Ioc_subset_Ioc_right ht)) _
  have htT : (t : ℝ≥0∞) ≤ T := by exact_mod_cast ht
  set Db := ∫⁻ ω, (∫⁻ u in Ioc 0 T, δb (u, ω) ∂timeMeasure) ^ P ∂μ
  set Dσ := ∫⁻ ω, (∫⁻ u in Ioc 0 T, δσ (u, ω) ^ 2 ∂timeMeasure) ^ (m + 1) ∂μ
  have hbound : ∫⁻ ω, a ω ^ P ∂μ + ∫⁻ ω, b ω ^ P ∂μ + ∑ i, ∫⁻ ω, mi i ω ^ P ∂μ ≤
      (∫⁻ ω, a ω ^ P ∂μ + 2 ^ (P - 1) * Db + Fintype.card I * (stabNoise m J * Dσ)) +
      (2 ^ (P - 1) * ((L : ℝ≥0∞) ^ P * (T : ℝ≥0∞) ^ (P - 1)) +
        Fintype.card I * (stabNoise m J * ((L : ℝ≥0∞) ^ (2 * (m + 1)) * (T : ℝ≥0∞) ^ m))) * Q := by
    have h1 : ∫⁻ ω, b ω ^ P ∂μ ≤ 2 ^ (P - 1) * ((L : ℝ≥0∞) ^ P * (T : ℝ≥0∞) ^ (P - 1) * Q +
        Db) := by
      refine hb.trans ?_
      gcongr
    have h2 : ∀ i, ∫⁻ ω, mi i ω ^ P ∂μ ≤ stabNoise m J * ((L : ℝ≥0∞) ^ (2 * (m + 1)) *
        (T : ℝ≥0∞) ^ m * Q + Dσ) := by
      intro i
      refine (hm i).trans ?_
      unfold stabNoise
      rw [mul_assoc (ENNReal.ofReal (bdgConst m))]
      gcongr
    have h3 : ∑ i, ∫⁻ ω, mi i ω ^ P ∂μ ≤ Fintype.card I * (stabNoise m J *
        ((L : ℝ≥0∞) ^ (2 * (m + 1)) * (T : ℝ≥0∞) ^ m * Q + Dσ)) := by
      refine (Finset.sum_le_sum fun i _ ↦ h2 i).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc ∫⁻ ω, a ω ^ P ∂μ + ∫⁻ ω, b ω ^ P ∂μ + ∑ i, ∫⁻ ω, mi i ω ^ P ∂μ
        ≤ ∫⁻ ω, a ω ^ P ∂μ + 2 ^ (P - 1) * ((L : ℝ≥0∞) ^ P * (T : ℝ≥0∞) ^ (P - 1) * Q +
            Db) + Fintype.card I * (stabNoise m J *
              ((L : ℝ≥0∞) ^ (2 * (m + 1)) * (T : ℝ≥0∞) ^ m * Q + Dσ)) := by gcongr
      _ = _ := by ring
  calc stabKappa reflect.lip m I *
        (∫⁻ ω, a ω ^ P ∂μ + ∫⁻ ω, b ω ^ P ∂μ + ∑ i, ∫⁻ ω, mi i ω ^ P ∂μ)
      ≤ stabKappa reflect.lip m I *
        ((∫⁻ ω, a ω ^ P ∂μ + 2 ^ (P - 1) * Db + Fintype.card I * (stabNoise m J * Dσ)) +
      (2 ^ (P - 1) * ((L : ℝ≥0∞) ^ P * (T : ℝ≥0∞) ^ (P - 1)) +
        Fintype.card I * (stabNoise m J * ((L : ℝ≥0∞) ^ (2 * (m + 1)) * (T : ℝ≥0∞) ^ m))) * Q) :=
        mul_le_mul' le_rfl hbound
    _ = stabData reflect.lip T m I J μ x₀ x₀' δb δσ + stabRate reflect.lip L T m I J * Q := by
        unfold stabData stabRate
        ring
    _ ≤ _ := by gcongr

include hB in
/-- **The higher-moment stability of the reflected equation.** If the mean `P`-th power of the
running maximum of the two solutions' gap is finite, it is at most the data's size times
`exp(rate · T)`. -/
theorem stab_bound (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hg : CoeffGap c c' L δb δσ) (hδb : Measurable δb)
    {x₀ x₀' : Ω → I → ℝ} (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀' : StronglyMeasurable[ℱ 0] x₀')
    (X X' : Lp (I → ℝ) 2 (predMeasure ℱ μ T))
    (hX : X =ᵐ[predMeasure ℱ μ T] fun z ↦ c.solPath B reflect x₀ X z.1 z.2)
    (hX' : X' =ᵐ[predMeasure ℱ μ T] fun z ↦ c'.solPath B reflect x₀' X' z.1 z.2)
    (m : ℕ)
    (hfin : ∫⁻ ω, (⨆ r ≤ T, ‖c.solPath B reflect x₀ X r ω -
        c'.solPath B reflect x₀' X' r ω‖ₑ) ^ ((2 * m + 2 : ℕ) : ℝ) ∂μ < ∞) :
    ∫⁻ ω, (⨆ r ≤ T, ‖c.solPath B reflect x₀ X r ω -
        c'.solPath B reflect x₀' X' r ω‖ₑ) ^ ((2 * m + 2 : ℕ) : ℝ) ∂μ ≤
      stabData reflect.lip T m I J μ x₀ x₀' δb δσ *
        ENNReal.ofReal (Real.exp ((stabRate reflect.lip L T m I J).toNNReal * T)) := by
  set G : ℝ≥0 → ℝ≥0∞ := fun u ↦ ∫⁻ ω, (⨆ r ≤ u, ‖c.solPath B reflect x₀ X r ω -
    c'.solPath B reflect x₀' X' r ω‖ₑ) ^ ((2 * m + 2 : ℕ) : ℝ) ∂μ
  set F : ℝ≥0 → ℝ≥0∞ := fun u ↦ G (min u T)
  have hGmono : Monotone G := fun u v huv ↦ lintegral_mono fun ω ↦
    ENNReal.rpow_le_rpow (iSup₂_le fun r hr ↦ le_iSup₂_of_le r (hr.trans huv) le_rfl)
      (by positivity)
  have hFT : F T = G T := by simp [F]
  have hstep : ∀ t, F t ≤ stabData reflect.lip T m I J μ x₀ x₀' δb δσ +
      (stabRate reflect.lip L T m I J).toNNReal * ∫⁻ u in Ioc 0 (min t T), F u ∂timeMeasure := by
    intro t
    have h := stab_step hB reflect hnull hg hδb hx₀ hx₀' X X' hX hX' m (min_le_right t T)
    rw [ENNReal.coe_toNNReal (stabRate_ne_top _ _ _ _ _ _)]
    refine h.trans (le_of_eq ?_)
    congr 2
    refine setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    change G u = G (min u T)
    rw [min_eq_left (hu.2.trans (min_le_right t T))]
  have h := le_exp_of_le_add_integral (F := F) (by rw [hFT]; exact hfin)
    (fun t ↦ by rw [hFT]; exact hGmono (min_le_right t T)) hstep
  rwa [hFT] at h

end Expectation

section Finite

variable {c c' : LipschitzCoeff ℱ I J} {T : ℝ≥0}

include hB in
/-- **Finite moments for bounded coefficients**: with the drift and every amplitude entry bounded
by `K` and the start bounded by `R₀`, the reflected path's running maximum has a finite `P`-th
moment. -/
theorem lintegral_iSup_solPath_lt_top (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    {K : ℝ≥0} (hKd : ∀ z x, ‖c.drift z x‖ₑ ≤ K) (hKa : ∀ z x i k, ‖c.amp z x i k‖ₑ ≤ K)
    {x₀ : Ω → I → ℝ} {R₀ : ℝ≥0} (hR₀ : ∀ ω, ‖x₀ ω‖ₑ ≤ R₀)
    (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (m : ℕ) :
    ∫⁻ ω, (⨆ r ≤ T, ‖c.solPath B reflect x₀ X r ω‖ₑ) ^ ((2 * m + 2 : ℕ) : ℝ) ∂μ < ∞ := by
  set P : ℝ := ((2 * m + 2 : ℕ) : ℝ) with hPdef
  have hP1 : 1 ≤ P := by rw [hPdef]; push_cast; linarith
  have hP0 : 0 ≤ P := by linarith
  set M : I → ℝ≥0 → Ω → ℝ := fun i r ω ↦ itoVecCont B T (c.ampLp X i) r ω
  set mi : I → Ω → ℝ≥0∞ := fun i ω ↦ ⨆ r ≤ T, ‖M i r ω‖ₑ
  have hpt : ∀ᵐ ω ∂μ, (⨆ r ≤ T, ‖c.solPath B reflect x₀ X r ω‖ₑ) ≤
      reflect.lip * ((R₀ : ℝ≥0∞) + (K : ℝ≥0∞) * T + ∑ i, mi i ω) := by
    filter_upwards [c.continuous_freePath hB x₀ X] with ω hf
    refine iSup₂_le fun r hr ↦ (enorm_reflectPath_le reflect T hf r).trans ?_
    gcongr
    refine iSup₂_le fun s hs ↦ ?_
    simp only [LipschitzCoeff.freePath]
    refine (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans (add_le_add (hR₀ ω)
      ?_)) ((enorm_le_sum_enorm _).trans (Finset.sum_le_sum fun i _ ↦
        le_iSup₂_of_le (f := fun r (_ : r ≤ T) ↦ ‖M i r ω‖ₑ) s (hs.trans hr) le_rfl)))
    refine (enorm_driftPath_le _ T s ω).trans ?_
    calc ∫⁻ u in Ioc 0 (min s T), ‖c.drift (u, ω) (X (u, ω))‖ₑ ∂timeMeasure
        ≤ ∫⁻ u in Ioc 0 (min s T), (K : ℝ≥0∞) ∂timeMeasure := lintegral_mono fun u ↦ hKd _ _
      _ = K * (min s T : ℝ≥0) := by rw [setLIntegral_const, timeMeasure_Ioc_zero, mul_comm]
      _ ≤ K * T := by gcongr; exact_mod_cast min_le_right s T
  have hmim : ∀ i, AEMeasurable (mi i) μ := fun i ↦
    aemeasurable_iSup_le
      (fun r ↦ (((itoVecCont_spec hB T _).2.2.1 r).mono (ℱ.le r)).measurable.enorm)
      (itoVecCont_spec hB T _).1 T
  -- each coordinate's noise has a finite moment
  have hmi : ∀ i, ∫⁻ ω, mi i ω ^ P ∂μ < ∞ := by
    intro i
    set f : OriginalRow ℱ μ T J := A617Settling.finiteRow T (c.ampLp X i)
    have hspec := itoVecCont_spec hB T (c.ampLp X i)
    have hNv : ∀ᵐ ω ∂μ, ∀ s, M i s ω = rowCont hB T f s ω := by
      filter_upwards [rowCont_finite hB T f] with ω h s
      exact (h s).symm
    have hbdg := bdg_even_ae hnull f hspec.1 hspec.2.2.1 hspec.2.1 hNv m le_rfl
    refine lt_of_le_of_lt hbdg (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    -- the energy is bounded by `|J| K² T`
    have hidm : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω |
        ∀ k, f k z = c.amp z (X z) i k} := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun k : J ↦ (Lp.stronglyMeasurable (f k)).measurableSet_eq_fun
        (c.stronglyMeasurable_amp (Lp.stronglyMeasurable X).measurable i k)
    have hid : ∀ᵐ z ∂(predMeasure ℱ μ T), ∀ k, f k z = c.amp z (X z) i k := by
      filter_upwards [ae_all_iff.mpr fun k : J ↦ c.coeFn_ampLp X i k] with z h k
      exact h k
    have hid' := ae_ae_of_ae_predMeasure hidm hid
    have hE : ∀ᵐ ω ∂μ, ENNReal.ofReal (∫ s in Ioc 0 T, rowEnergyDensity f (s, ω) ∂timeMeasure) ≤
        Fintype.card J * (K : ℝ≥0∞) ^ 2 * T := by
      filter_upwards [hid'] with ω hω
      refine (ofReal_integral_le_lintegral fun u ↦ rowEnergyDensity_nonneg f _).trans ?_
      have hpt : ∀ᵐ u ∂(timeMeasure.restrict (Ioc 0 T)),
          ENNReal.ofReal (rowEnergyDensity f (u, ω)) ≤ Fintype.card J * (K : ℝ≥0∞) ^ 2 := by
        filter_upwards [hω] with u hu
        rw [rowEnergyDensity_eq, tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun k _ ↦ sq_nonneg _]
        calc ∑ k, ENNReal.ofReal (f k (u, ω) ^ 2) ≤ ∑ _k : J, (K : ℝ≥0∞) ^ 2 := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [hu k, ← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.enorm_eq_ofReal_abs]
              exact pow_le_pow_left₀ bot_le (hKa _ _ i k) 2
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      refine (lintegral_mono_ae hpt).trans (le_of_eq ?_)
      rw [setLIntegral_const, timeMeasure_Ioc_zero]
    refine lt_of_le_of_lt (lintegral_mono_ae (hE.mono fun ω h ↦ pow_le_pow_left₀ bot_le h _)) ?_
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.pow_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp)
      (ENNReal.pow_lt_top (by simp))) (by simp))
  refine lt_of_le_of_lt (lintegral_mono_ae (hpt.mono fun ω h ↦ ENNReal.rpow_le_rpow h hP0)) ?_
  have hsplit : ∀ ω, (reflect.lip * ((R₀ : ℝ≥0∞) + (K : ℝ≥0∞) * T + ∑ i, mi i ω)) ^ P ≤
      (reflect.lip : ℝ≥0∞) ^ P * (((Fintype.card I + 2 : ℕ) : ℝ≥0∞) ^ (P - 1) *
        ((R₀ : ℝ≥0∞) ^ P + ((K : ℝ≥0∞) * T) ^ P + ∑ i, mi i ω ^ P)) := fun ω ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hP0]
    gcongr
    exact rpow_add_add_sum_le _ _ _ hP1
  refine lt_of_le_of_lt (lintegral_mono hsplit) ?_
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hP0 (by simp)),
    lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)),
    lintegral_add_right' _ (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hmim i).pow_const P),
    lintegral_finsetSum' _ fun i _ ↦ (hmim i).pow_const P]
  refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hP0 (by simp))
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) (by simp))
      (ENNReal.add_lt_top.mpr ⟨?_, ENNReal.sum_lt_top.mpr fun i _ ↦ hmi i⟩))
  rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.rpow_lt_top_of_nonneg hP0 (by simp),
    ENNReal.rpow_lt_top_of_nonneg hP0 (by simp [ENNReal.mul_eq_top])⟩

include hB in
/-- The gap of two such paths has a finite `P`-th moment. -/
theorem lintegral_iSup_solPath_sub_lt_top (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    {K : ℝ≥0} (hKd : ∀ z x, ‖c.drift z x‖ₑ ≤ K) (hKa : ∀ z x i k, ‖c.amp z x i k‖ₑ ≤ K)
    (hKd' : ∀ z x, ‖c'.drift z x‖ₑ ≤ K) (hKa' : ∀ z x i k, ‖c'.amp z x i k‖ₑ ≤ K)
    {x₀ x₀' : Ω → I → ℝ} (hx₀ : StronglyMeasurable[ℱ 0] x₀) {R₀ : ℝ≥0}
    (hR₀ : ∀ ω, ‖x₀ ω‖ₑ ≤ R₀) (hR₀' : ∀ ω, ‖x₀' ω‖ₑ ≤ R₀)
    (X X' : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (m : ℕ) :
    ∫⁻ ω, (⨆ r ≤ T, ‖c.solPath B reflect x₀ X r ω -
      c'.solPath B reflect x₀' X' r ω‖ₑ) ^ ((2 * m + 2 : ℕ) : ℝ) ∂μ < ∞ := by
  set P : ℝ := ((2 * m + 2 : ℕ) : ℝ) with hPdef
  have hP1 : 1 ≤ P := by rw [hPdef]; push_cast; linarith
  have hP0 : 0 ≤ P := by linarith
  have h1 := lintegral_iSup_solPath_lt_top hB reflect hnull hKd hKa hR₀ X m
  have h2 := lintegral_iSup_solPath_lt_top hB reflect hnull hKd' hKa' hR₀' X' m
  have hpt : ∀ ω, (⨆ r ≤ T, ‖c.solPath B reflect x₀ X r ω - c'.solPath B reflect x₀' X' r ω‖ₑ)
      ^ P ≤ 2 ^ (P - 1) * ((⨆ r ≤ T, ‖c.solPath B reflect x₀ X r ω‖ₑ) ^ P +
        (⨆ r ≤ T, ‖c'.solPath B reflect x₀' X' r ω‖ₑ) ^ P) := by
    intro ω
    refine le_trans (ENNReal.rpow_le_rpow (iSup₂_le fun r hr ↦ enorm_sub_le.trans
      (add_le_add (le_iSup₂_of_le r hr le_rfl) (le_iSup₂_of_le r hr le_rfl))) hP0) ?_
    exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hP1
  refine lt_of_le_of_lt (lintegral_mono hpt) ?_
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))]
  refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) (by simp)) ?_
  have ha : AEMeasurable (fun ω ↦ (⨆ r ≤ T, ‖c.solPath B reflect x₀ X r ω‖ₑ) ^ P) μ := by
    refine (aemeasurable_iSup_le (fun r ↦ ?_) (.of_forall fun ω ↦
      c.continuous_solPath reflect x₀ X ω) T).pow_const P
    exact ((c.stronglyAdapted_solPath hB reflect hnull hx₀ X r).mono (ℱ.le r)).measurable.enorm
  rw [lintegral_add_left' ha]
  exact ENNReal.add_lt_top.mpr ⟨h1, h2⟩

end Finite

end
end MindFormal.A1067NativeFlowKernel
