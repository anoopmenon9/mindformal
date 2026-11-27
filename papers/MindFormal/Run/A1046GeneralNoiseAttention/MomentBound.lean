/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1046GeneralNoiseAttention.WindowNoise
import MindFormal.Run.WritingVariation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Paper 2, attention timing, (12): from any time `s`, on any event `A` known at `s`,
`E[1_A x_i(s + r)²] ≤ e^{−νr} E[1_A x_i(s)²] + (1 − e^{−νr})((1 − g)² + G_i²/ν) Pr(A)`.
The martingale increment has zero mean on `A`, the convex tests' generator bound is integrated
by Fubini, and Grönwall is applied from every intermediate time; `R → ∞` by Fatou. -/

namespace MindFormal.A1046GeneralNoiseAttention
noncomputable section
open MindFormal.A1029AttentionTiming
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld A699Shared A891MomentSupport
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal Topology

theorem exp_integral {ν k r : ℝ} (hν : 0 < ν) :
    ∫ w in (0 : ℝ)..r, Real.exp (w * ν) * k = k * (Real.exp (r * ν) - 1) / ν := by
  have hd : ∀ w ∈ uIcc 0 r, HasDerivAt (fun w ↦ k / ν * Real.exp (w * ν))
      (Real.exp (w * ν) * k) w := by
    intro w _
    have := ((hasDerivAt_mul_const ν : HasDerivAt (fun y : ℝ ↦ y * ν) ν w).exp).const_mul
      (k / ν)
    convert this using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun w ↦ Real.exp (w * ν) * k).intervalIntegrable _ _)]
  simp only [zero_mul, Real.exp_zero]
  field_simp

/-- **Grönwall from every intermediate time.** A continuous `m` on `[0, r]` with
`m(u) − m(v) ≤ ∫_v^u (C − νm)` for all `v ≤ u` satisfies
`m(r) ≤ e^{−νr}m(0) + (C/ν)(1 − e^{−νr})`. -/
theorem gronwall_steps {r ν C : ℝ} (hr : 0 ≤ r) (hν : 0 < ν) {m : ℝ → ℝ}
    (hm : ContinuousOn m (Icc 0 r))
    (hstep : ∀ v u, 0 ≤ v → v ≤ u → u ≤ r → m u - m v ≤ ∫ w in v..u, (C - ν * m w)) :
    m r ≤ Real.exp (-ν * r) * m 0 + C / ν * (1 - Real.exp (-ν * r)) := by
  set p : ℝ → ℝ := fun t ↦ m (projIcc 0 r hr t)
  have hp : Continuous p :=
    hm.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun t ↦ (projIcc 0 r hr t).2)
  have hpm : ∀ t ∈ Icc 0 r, p t = m t := fun t ht ↦ by simp [p, projIcc_of_mem hr ht]
  have hgi : ∀ a b, IntervalIntegrable (fun w ↦ C - ν * p w) volume a b := fun a b ↦
    (continuous_const.sub (continuous_const.mul hp)).intervalIntegrable a b
  set D : ℝ → ℝ := fun t ↦ m 0 + (∫ w in (0 : ℝ)..t, (C - ν * p w)) - p t
  have hDc : Continuous D :=
    (continuous_const.add (intervalIntegral.continuous_primitive hgi 0)).sub hp
  have hD0 : D 0 = 0 := by simp [D, hpm 0 ⟨le_rfl, hr⟩]
  have hDm : ∀ v u, 0 ≤ v → v ≤ u → u ≤ r → D v ≤ D u := by
    intro v u hv hvu hu
    have hs := hstep v u hv hvu hu
    have hcongr : ∫ w in v..u, (C - ν * m w) = ∫ w in v..u, (C - ν * p w) := by
      apply intervalIntegral.integral_congr
      intro w hw
      rw [uIcc_of_le hvu] at hw
      simp only [hpm w ⟨hv.trans hw.1, hw.2.trans hu⟩]
    have hsub := intervalIntegral.integral_interval_sub_left (hgi 0 u) (hgi 0 v)
    simp only [D, hpm u ⟨hv.trans hvu, hu⟩, hpm v ⟨hv, hvu.trans hu⟩]
    linarith
  set ξ : ℝ → ℝ := fun t ↦ -D t
  have hlv := linear_variation (W0 := m 0) hr p ξ (fun _ ↦ ν) (fun _ ↦ C)
    intervalIntegrable_const intervalIntegrable_const hp hDc.neg (fun t _ ↦ by
      simp only [ξ, D]; ring)
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hlv
  have hI1 := exp_integral (k := C) (r := r) hν
  have hI2 : ξ r * (Real.exp (r * ν) - 1) ≤
      ∫ s in (0 : ℝ)..r, Real.exp (s * ν) * ν * ξ s := by
    have hc : ∫ s in (0 : ℝ)..r, Real.exp (s * ν) * (ν * ξ r) =
        ξ r * (Real.exp (r * ν) - 1) := by
      rw [exp_integral hν]; field_simp
    rw [← hc]
    apply intervalIntegral.integral_mono_on hr
    · exact (by fun_prop : Continuous fun s ↦ Real.exp (s * ν) * (ν * ξ r)).intervalIntegrable _ _
    · exact ((by fun_prop : Continuous fun s ↦ Real.exp (s * ν) * ν).mul
        hDc.neg).intervalIntegrable _ _
    · intro s hs
      have := hDm s r hs.1 hs.2 le_rfl
      have he := Real.exp_pos (s * ν)
      simp only [ξ]
      nlinarith [mul_pos he hν]
  have hξr : ξ r ≤ 0 := by
    have := hDm 0 r le_rfl hr le_rfl
    simp only [ξ]; linarith
  have hpr : p r = m r := hpm r ⟨hr, le_rfl⟩
  have he : Real.exp (-(r * ν)) * Real.exp (r * ν) = 1 := by
    rw [← Real.exp_add]; simp
  have hneg : Real.exp (-ν * r) = Real.exp (-(r * ν)) := by ring_nf
  rw [hpr, hI1] at hlv
  rw [hlv, hneg]
  have hpos := Real.exp_pos (-(r * ν))
  have hE := Real.exp_pos (r * ν)
  have key : Real.exp (r * ν) * ξ r - ∫ s in (0 : ℝ)..r, Real.exp (s * ν) * ν * ξ s ≤ 0 := by
    nlinarith
  have hfin : Real.exp (-(r * ν)) * (Real.exp (r * ν) * ξ r -
      ∫ s in (0 : ℝ)..r, Real.exp (s * ν) * ν * ξ s) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hpos.le key
  have hC : Real.exp (-(r * ν)) * (C * (Real.exp (r * ν) - 1) / ν) =
      C / ν * (1 - Real.exp (-(r * ν))) := by
    calc _ = C / ν * (Real.exp (-(r * ν)) * Real.exp (r * ν) - Real.exp (-(r * ν))) := by ring
      _ = _ := by rw [he]
  nlinarith [hC, hfin]

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]
  [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

theorem convex_le_linear {R x : ℝ} (hR : 0 < R) (hx : 0 ≤ x) :
    convexQuadratic R x ≤ 2 * R * x := by
  unfold convexQuadratic
  have hs : Real.sqrt (R ^ 2 + x ^ 2) ≤ R + x := by
    calc Real.sqrt (R ^ 2 + x ^ 2) ≤ Real.sqrt ((R + x) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = R + x := Real.sqrt_sq (by linarith)
  nlinarith

/-- **(12), averaged over an event known at `s`**, for one convex test. -/
theorem act_convex_moment (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N)
    [ActivityRow E i] (s r : ℝ≥0)
    {R : ℝ} (hR : 0 < R) {A : Set Ω} (hA : MeasurableSet[E.ground.filtration s] A)
    (hx : IntegrableOn (act E i s) A E.ground.μ) :
    ∫ ω in A, convexQuadratic R (act E i (s + r) ω) ∂E.ground.μ ≤
      Real.exp (-E.mind.drift.activity.ν * r) *
          ∫ ω in A, convexQuadratic R (act E i s ω) ∂E.ground.μ +
        (E.mind.drift.activity.ν * (1 - E.mind.drift.activity.g) ^ 2 +
            loadNormSq (actRow E i)) * E.ground.μ.real A / E.mind.drift.activity.ν *
          (1 - Real.exp (-E.mind.drift.activity.ν * r)) := by
  set μ := E.ground.μ
  set ν := E.mind.drift.activity.ν
  set c := 1 - E.mind.drift.activity.g
  set G2 := loadNormSq (actRow E i)
  set f := convexQuadratic R
  have hν : 0 < ν := E.mind.drift.activity.ν_pos
  set Y := fun ω ↦ ‖winNoise E i s r ω‖
  set bnd : Ω → ℝ := fun ω ↦ 2 * R * (act E i s ω + c + 2 * Y ω)
  have hbnd : IntegrableOn bnd A μ :=
    ((hx.add (integrableOn_const (by simp))).add
      (((winNoise_integrable E i s r).integrableOn).const_mul 2)).const_mul (2 * R)
  have hdom : ∀ᵐ ω ∂μ, ∀ u : ℝ≥0, s ≤ u → u ≤ s + r →
      0 ≤ f (act E i u ω) ∧ f (act E i u ω) ≤ bnd ω := by
    filter_upwards [act_window_bound E i s r] with ω hw u hsu hur
    exact ⟨(convex_bounds hR _).1, (convex_le_linear hR (act_nonneg E i u ω)).trans
      (mul_le_mul_of_nonneg_left (hw u hsu hur) (by linarith))⟩
  have hmeas : ∀ u, Measurable fun ω ↦ f (act E i u ω) := fun u ↦
    (convex_smooth hR).continuous.measurable.comp (act_measurable E i u)
  have hint : ∀ u : ℝ≥0, s ≤ u → u ≤ s + r →
      IntegrableOn (fun ω ↦ f (act E i u ω)) A μ := fun u h1 h2 ↦
    Integrable.mono' hbnd (hmeas u).aestronglyMeasurable (ae_restrict_of_ae (hdom.mono
      fun ω h ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (h u h1 h2).1]; exact (h u h1 h2).2))
  set m : ℝ → ℝ := fun w ↦ ∫ ω in A, f (act E i (s + w.toNNReal) ω) ∂μ
  have hwin : ∀ w ∈ Icc (0 : ℝ) r, s ≤ s + w.toNNReal ∧ s + w.toNNReal ≤ s + r := fun w hw ↦
    ⟨le_add_of_nonneg_right bot_le, add_le_add le_rfl (Real.toNNReal_le_iff_le_coe.mpr hw.2)⟩
  have hcont : ContinuousOn m (Icc 0 r) := by
    apply continuousOn_of_dominated (bound := bnd)
    · intro w _; exact (hmeas _).aestronglyMeasurable
    · intro w hw
      filter_upwards [ae_restrict_of_ae hdom] with ω h
      have h' := h _ (hwin w hw).1 (hwin w hw).2
      rw [Real.norm_eq_abs, abs_of_nonneg h'.1]
      exact h'.2
    · exact hbnd
    · exact .of_forall fun ω ↦ ((convex_smooth hR).continuous.comp ((act_continuous E i ω).comp
        (continuous_const.add continuous_real_toNNReal))).continuousOn
  set H := s + r
  have hmart : Martingale (actMart E i H hR) E.ground.filtration μ :=
    rowCont_martingale (groundBasis E) H _
  obtain ⟨g, hg⟩ : ∃ g : ℝ≥0 → Ω → ℝ, g = fun t ω ↦ ν * (c ^ 2 - f (act E i t ω)) + G2 :=
    ⟨_, rfl⟩
  have hstep : ∀ v u, 0 ≤ v → v ≤ u → u ≤ (r : ℝ) →
      m u - m v ≤ ∫ w in v..u, ((ν * c ^ 2 + G2) * μ.real A - ν * m w) := by
    intro v u hv hvu hu
    set a : ℝ≥0 := s + v.toNNReal
    set b : ℝ≥0 := s + u.toNNReal
    have hab : a ≤ b := add_le_add le_rfl (Real.toNNReal_le_toNNReal hvu)
    have hsa : s ≤ a := le_add_of_nonneg_right bot_le
    have hbH : b ≤ H := (hwin u ⟨hv.trans hvu, hu⟩).2
    have hAa : MeasurableSet[E.ground.filtration a] A := E.ground.filtration.mono hsa A hA
    have hAm : MeasurableSet A := E.ground.filtration.le s A hA
    -- Fubini integrability on `A × (a, b]`
    have hfin : IsFiniteMeasure (timeMeasure.restrict (Ioc a b)) :=
      isFiniteMeasure_restrict.mpr (ne_of_lt (measure_Ioc_lt_top (μ := timeMeasure)))
    have hjoint : Measurable (Function.uncurry fun ω t ↦ g t ω) := by
      have hu := measurable_uncurry_of_continuous_of_measurable (u := g)
        (fun ω ↦ by
          rw [hg]
          exact (continuous_const.mul (continuous_const.sub
            ((convex_smooth hR).continuous.comp (act_continuous E i ω)))).add continuous_const)
        (fun t ↦ by
          rw [hg]
          exact (measurable_const.mul (measurable_const.sub (hmeas t))).add measurable_const)
      exact hu.comp measurable_swap
    have hG : Integrable (Function.uncurry fun ω t ↦ g t ω)
        ((μ.restrict A).prod (timeMeasure.restrict (Ioc a b))) := by
      have hb : Integrable (fun p : Ω × ℝ≥0 ↦ ν * (c ^ 2 + bnd p.1) + G2)
          ((μ.restrict A).prod (timeMeasure.restrict (Ioc a b))) :=
        ((((integrable_const _).add hbnd).const_mul ν).add (integrable_const _)).comp_fst _
      refine hb.mono' hjoint.aestronglyMeasurable ?_
      have h1 := (Measure.quasiMeasurePreserving_fst (μ := μ.restrict A)
        (ν := timeMeasure.restrict (Ioc a b))).ae (ae_restrict_of_ae hdom)
      have h2 := (Measure.quasiMeasurePreserving_snd (μ := μ.restrict A)
        (ν := timeMeasure.restrict (Ioc a b))).ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [h1, h2] with p hp ht
      have hpt := hp p.2 (hsa.trans ht.1.le) (ht.2.trans hbH)
      have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
      have hG2 : 0 ≤ G2 := loadNormSq_nonneg _
      have hm1 := mul_le_mul_of_nonneg_left hpt.2 hν.le
      have hm2 := mul_nonneg hν.le hpt.1
      have hm3 := mul_nonneg hν.le hc2
      change ‖g p.2 p.1‖ ≤ _
      rw [hg, Real.norm_eq_abs, abs_le]
      dsimp only
      constructor <;> nlinarith
    -- integrate the pathwise inequality over `A`
    have hpath := act_convex_step E i H hR
    have hl1 := hint b (le_add_of_nonneg_right bot_le) hbH
    have hl2 := hint a hsa (hab.trans hbH)
    have hm1 : IntegrableOn (actMart E i H hR b) A μ := (hmart.integrable b).integrableOn
    have hm2 : IntegrableOn (actMart E i H hR a) A μ := (hmart.integrable a).integrableOn
    have hd1 : Integrable (fun ω ↦ f (act E i b ω) - f (act E i a ω)) (μ.restrict A) :=
      hl1.sub hl2
    have hd2 : Integrable (fun ω ↦ actMart E i H hR b ω - actMart E i H hR a ω)
        (μ.restrict A) := hm1.sub hm2
    have hl : Integrable (fun ω ↦ f (act E i b ω) - f (act E i a ω) -
        (actMart E i H hR b ω - actMart E i H hR a ω)) (μ.restrict A) := hd1.sub hd2
    have hle := integral_mono_ae hl hG.integral_prod_left
      (ae_restrict_of_ae (hpath.mono fun ω h ↦ by
        change _ ≤ ∫ y in Ioc a b, g y ω ∂timeMeasure
        rw [hg]
        exact h a b hab hbH))
    have hmart0 : ∫ ω in A, actMart E i H hR a ω ∂μ = ∫ ω in A, actMart E i H hR b ω ∂μ :=
      hmart.setIntegral_eq hab hAa
    rw [integral_sub hd1 hd2, integral_sub hl1 hl2, integral_sub hm1 hm2, hmart0, sub_self,
      sub_zero] at hle
    replace hle : (∫ ω in A, f (act E i b ω) ∂μ) - ∫ ω in A, f (act E i a ω) ∂μ ≤
        ∫ ω in A, ∫ t in Ioc a b, g t ω ∂timeMeasure ∂μ := hle
    have hswap : ∫ ω in A, ∫ t in Ioc a b, g t ω ∂timeMeasure ∂μ =
        ∫ t in Ioc a b, ∫ ω in A, g t ω ∂μ ∂timeMeasure := integral_integral_swap hG
    rw [hswap] at hle
    -- the inner integral over `A`
    have hinner : ∀ t ∈ Ioc a b, ∫ ω in A, g t ω ∂μ =
        (ν * c ^ 2 + G2) * μ.real A - ν * m ((t : ℝ) - s) := by
      intro t ht
      have hst : s ≤ t := hsa.trans ht.1.le
      have hts : s + ((t : ℝ) - s).toNNReal = t := by
        apply NNReal.eq
        rw [NNReal.coe_add, Real.coe_toNNReal _ (sub_nonneg.mpr (by exact_mod_cast hst))]
        ring
      have hft := hint t hst (ht.2.trans hbH)
      simp only [hg, m, hts]
      have e : (fun ω ↦ ν * (c ^ 2 - f (act E i t ω)) + G2) =
          fun ω ↦ (ν * c ^ 2 + G2) - ν * f (act E i t ω) := by
        funext ω; ring
      rw [e, integral_sub (integrable_const _) (hft.const_mul ν), integral_const_mul,
        setIntegral_const, smul_eq_mul]
      ring
    have hcongr : ∫ t in Ioc a b, ∫ ω in A, g t ω ∂μ ∂timeMeasure =
        ∫ t in Ioc a b, ((ν * c ^ 2 + G2) * μ.real A - ν * m ((t : ℝ) - s)) ∂timeMeasure :=
      setIntegral_congr_fun measurableSet_Ioc hinner
    rw [hcongr, StieltjesParts.setIntegral_timeMeasure_eq_interval
      (fun x : ℝ ↦ (ν * c ^ 2 + G2) * μ.real A - ν * m (x - s)) hab,
      intervalIntegral.integral_comp_sub_right
        (fun w ↦ (ν * c ^ 2 + G2) * μ.real A - ν * m w)] at hle
    have hav : (a : ℝ) - s = v := by
      simp only [a, NNReal.coe_add, Real.coe_toNNReal _ hv]; ring
    have hbu : (b : ℝ) - s = u := by
      simp only [b, NNReal.coe_add, Real.coe_toNNReal _ (hv.trans hvu)]; ring
    rw [hav, hbu] at hle
    exact hle
  have hgr := gronwall_steps r.coe_nonneg hν hcont hstep
  have hm0 : m 0 = ∫ ω in A, f (act E i s ω) ∂μ := by simp [m]
  have hmr : m r = ∫ ω in A, f (act E i (s + r) ω) ∂μ := by simp [m]
  rw [hm0, hmr] at hgr
  exact hgr.trans_eq (by ring)

/-- **(12).** From any time `s`, on any event `A` known at `s`:
`E[1_A x_i(s + r)²] ≤ e^{−νr} E[1_A x_i(s)²] + (1 − e^{−νr})((1 − g)² + G_i²/ν) Pr(A)`. -/
theorem act_moment (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N)
    [ActivityRow E i] (s r : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[E.ground.filtration s] A) :
    ∫⁻ ω in A, ENNReal.ofReal (act E i (s + r) ω ^ 2) ∂E.ground.μ ≤
      ENNReal.ofReal (Real.exp (-E.mind.drift.activity.ν * r)) *
          ∫⁻ ω in A, ENNReal.ofReal (act E i s ω ^ 2) ∂E.ground.μ +
        ENNReal.ofReal ((1 - Real.exp (-E.mind.drift.activity.ν * r)) *
          ((1 - E.mind.drift.activity.g) ^ 2 + loadNormSq (actRow E i) /
            E.mind.drift.activity.ν)) * E.ground.μ A := by
  set μ := E.ground.μ
  set ν := E.mind.drift.activity.ν
  set c := 1 - E.mind.drift.activity.g
  set G2 := loadNormSq (actRow E i)
  have hν : 0 < ν := E.mind.drift.activity.ν_pos
  set e := Real.exp (-ν * r)
  have he : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [r.coe_nonneg])
  set K := (1 - e) * (c ^ 2 + G2 / ν)
  have hK : 0 ≤ K := mul_nonneg (by linarith) (add_nonneg (sq_nonneg _)
    (div_nonneg (loadNormSq_nonneg _) hν.le))
  set RHS := ENNReal.ofReal e * ∫⁻ ω in A, ENNReal.ofReal (act E i s ω ^ 2) ∂μ +
    ENNReal.ofReal K * μ A
  by_cases hfin : ∫⁻ ω in A, ENNReal.ofReal (act E i s ω ^ 2) ∂μ = ⊤
  · have : RHS = ⊤ := by
      simp only [RHS, hfin, ENNReal.mul_top (ENNReal.ofReal_pos.mpr he).ne', top_add]
    rw [this]; exact le_top
  have hx : IntegrableOn (act E i s) A μ := by
    refine ⟨(act_measurable E i s).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    calc ∫⁻ ω in A, ‖act E i s ω‖ₑ ∂μ ≤ ∫⁻ ω in A, (1 + ENNReal.ofReal (act E i s ω ^ 2)) ∂μ := by
          refine lintegral_mono fun ω ↦ ?_
          change ‖act E i s ω‖ₑ ≤ 1 + ENNReal.ofReal (act E i s ω ^ 2)
          rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
          apply ENNReal.ofReal_le_ofReal
          nlinarith [abs_nonneg (act E i s ω), sq_abs (act E i s ω)]
      _ = μ A + ∫⁻ ω in A, ENNReal.ofReal (act E i s ω ^ 2) ∂μ := by
          rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, lt_top_iff_ne_top.mpr hfin⟩
  have hstep (k : ℕ) : ∫⁻ ω in A, ENNReal.ofReal
      (convexQuadratic ((k : ℝ) + 1) (act E i (s + r) ω)) ∂μ ≤ RHS := by
    have hR : (0 : ℝ) < k + 1 := by positivity
    have hreal : ∫ ω in A, convexQuadratic ((k : ℝ) + 1) (act E i (s + r) ω) ∂μ ≤
        e * (∫ ω in A, convexQuadratic ((k : ℝ) + 1) (act E i s ω) ∂μ) +
          (ν * c ^ 2 + G2) * μ.real A / ν * (1 - e) := act_convex_moment E i s r hR hA hx
    have hint : ∀ u : ℝ≥0, Integrable (fun ω ↦ convexQuadratic ((k : ℝ) + 1) (act E i u ω))
        (μ.restrict A) → ∫⁻ ω in A, ENNReal.ofReal (convexQuadratic ((k : ℝ) + 1)
          (act E i u ω)) ∂μ = ENNReal.ofReal (∫ ω in A, convexQuadratic ((k : ℝ) + 1)
            (act E i u ω) ∂μ) := fun u hu ↦
      (ofReal_integral_eq_lintegral_ofReal hu (.of_forall fun ω ↦
        (convex_bounds hR _).1)).symm
    have hintx : Integrable (fun ω ↦ convexQuadratic ((k : ℝ) + 1) (act E i s ω))
        (μ.restrict A) := by
      refine Integrable.mono' (hx.const_mul (2 * ((k : ℝ) + 1)))
        ((convex_smooth hR).continuous.measurable.comp
          (act_measurable E i s)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (convex_bounds hR _).1]
      exact convex_le_linear hR (act_nonneg E i s ω)
    have hintr : Integrable (fun ω ↦ convexQuadratic ((k : ℝ) + 1) (act E i (s + r) ω))
        (μ.restrict A) := by
      have hb : IntegrableOn (fun ω ↦ 2 * ((k : ℝ) + 1) *
          (act E i s ω + c + 2 * ‖winNoise E i s r ω‖)) A μ :=
        ((hx.add (integrableOn_const (by simp))).add
          (((winNoise_integrable E i s r).integrableOn).const_mul 2)).const_mul _
      refine Integrable.mono' hb ((convex_smooth hR).continuous.measurable.comp
        (act_measurable E i (s + r))).aestronglyMeasurable
        (ae_restrict_of_ae ((act_window_bound E i s r).mono fun ω hw ↦ ?_))
      rw [Real.norm_eq_abs, abs_of_nonneg (convex_bounds hR _).1]
      exact (convex_le_linear hR (act_nonneg E i _ ω)).trans (mul_le_mul_of_nonneg_left
        (hw (s + r) (le_add_of_nonneg_right bot_le) le_rfl) (by linarith))
    rw [hint _ hintr]
    calc ENNReal.ofReal (∫ ω in A, convexQuadratic ((k : ℝ) + 1) (act E i (s + r) ω) ∂μ)
        ≤ ENNReal.ofReal (e * ∫ ω in A, convexQuadratic ((k : ℝ) + 1) (act E i s ω) ∂μ +
            K * μ.real A) := by
          apply ENNReal.ofReal_le_ofReal
          refine hreal.trans (le_of_eq ?_)
          simp only [K]
          field_simp
      _ ≤ ENNReal.ofReal (e * ∫ ω in A, convexQuadratic ((k : ℝ) + 1) (act E i s ω) ∂μ) +
            ENNReal.ofReal (K * μ.real A) := ENNReal.ofReal_add_le
      _ = ENNReal.ofReal e * ∫⁻ ω in A, ENNReal.ofReal
              (convexQuadratic ((k : ℝ) + 1) (act E i s ω)) ∂μ +
            ENNReal.ofReal K * μ A := by
          rw [ENNReal.ofReal_mul he.le, ENNReal.ofReal_mul hK, hint s hintx, measureReal_def,
            ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ RHS := by
          simp only [RHS]
          gcongr with ω
          exact (convex_bounds hR _).2
  have hlim : ∀ ω, Tendsto (fun k : ℕ ↦ ENNReal.ofReal
      (convexQuadratic ((k : ℝ) + 1) (act E i (s + r) ω))) atTop
      (𝓝 (ENNReal.ofReal (act E i (s + r) ω ^ 2))) := fun ω ↦
    (ENNReal.continuous_ofReal.tendsto _).comp ((convex_tendsto _).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds |>.congr fun _ ↦ rfl))
  calc ∫⁻ ω in A, ENNReal.ofReal (act E i (s + r) ω ^ 2) ∂μ
      = ∫⁻ ω in A, liminf (fun k : ℕ ↦ ENNReal.ofReal
          (convexQuadratic ((k : ℝ) + 1) (act E i (s + r) ω))) atTop ∂μ :=
        lintegral_congr fun ω ↦ ((hlim ω).liminf_eq).symm
    _ ≤ liminf (fun k : ℕ ↦ ∫⁻ ω in A, ENNReal.ofReal
          (convexQuadratic ((k : ℝ) + 1) (act E i (s + r) ω)) ∂μ) atTop :=
        lintegral_liminf_le fun k ↦ ENNReal.measurable_ofReal.comp
          ((convex_smooth (by positivity)).continuous.measurable.comp
            (act_measurable E i (s + r)))
    _ ≤ RHS := liminf_le_of_frequently_le' (.of_forall hstep)

end
end MindFormal.A1046GeneralNoiseAttention
