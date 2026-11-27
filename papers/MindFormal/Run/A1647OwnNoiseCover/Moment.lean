/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1647OwnNoiseCover.MomentIto
import MindFormal.Run.A1046GeneralNoiseAttention.MomentBound
import MindFormal.Run.A1043LongRunAttention.Stage
import MindFormal.Tools.A617Settling.BlockMaximum

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A1647OwnNoiseCover

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter Topology GroupsWorld ItoFiltration
  A1046GeneralNoiseAttention A891MomentSupport A1029AttentionTiming A1043LongRunAttention
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω]
  {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : Run hB N n T Λ) (floor : FloorOnly E) {G : Fin N → ℝ}
  {W : Fin N → ℝ≥0 → Ω → ℝ} (D : ActivityNoise E G W)

private def rowMaximum (i : Fin N) (H : ℝ≥0) (ω : Ω) : ℝ :=
  A617Settling.noiseMaximum (rowCont D.brownian H (actRow (ℱ := ℱ) (μ := μ) G H i)) H ω

private theorem rowMaximum_bound (i : Fin N) (H : ℝ≥0) :
    MemLp (rowMaximum E D i H) 2 μ ∧
      ∀ᵐ ω ∂μ, ∀ t ≤ H,
        |rowCont D.brownian H (actRow (ℱ := ℱ) (μ := μ) G H i) t ω| ≤ rowMaximum E D i H ω := by
  have hm := A617Settling.martingale_maximum (rowCont D.brownian H (actRow (ℱ := ℱ) (μ := μ) G H i))
    (rowCont_martingale D.brownian H (actRow (ℱ := ℱ) (μ := μ) G H i))
    (rowCont_continuous D.brownian H (actRow (ℱ := ℱ) (μ := μ) G H i)) H
    (rowCont_memLp D.brownian H H (actRow (ℱ := ℱ) (μ := μ) G H i))
  exact ⟨hm.1, hm.2.2⟩

private theorem rowMaximum_integrable (i : Fin N) (H : ℝ≥0) :
    Integrable (rowMaximum E D i H) μ :=
  (rowMaximum_bound E D i H).1.integrable one_le_two

include floor in
private theorem activity_window_large (i : Fin N) (s r : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ u : ℝ≥0, s ≤ u → u ≤ s + r →
      act E i u ω ≤ act E i s ω + (1 - (mind E).activity.g) +
        4 * rowMaximum E D i (s + r) ω := by
  let H := s + r
  filter_upwards [activity_dynamics E floor D, (D.brownian.brownian i).cont, act_nonneg E,
    represented_increment E D i H, (rowMaximum_bound E D i H).2] with ω hd hw hp hr hm u hsu hu
  let K := 1 - (mind E).activity.g
  let ν := (mind E).activity.ν
  let M := max (act E i s ω) K
  let Y := rowMaximum E D i H ω
  have hsH : s ≤ H := le_self_add
  have hY : 0 ≤ Y := (abs_nonneg _).trans (hm s hsH)
  have hν : 0 < ν := (mind E).activity.ν_pos
  have hK : 0 < K := sub_pos.mpr (mind E).activity.g_lt_one
  have hdiff (t : ℝ) (ht : t ∈ Icc (s : ℝ) (u : ℝ)) :
      |G i * W i t.toNNReal ω - G i * W i s ω| ≤ 2 * Y := by
    have htH := (Real.toNNReal_le_iff_le_coe.mpr ht.2).trans hu
    have he : G i * W i t.toNNReal ω - G i * W i s ω =
        rowCont D.brownian H (actRow (ℱ := ℱ) (μ := μ) G H i) t.toNNReal ω -
          rowCont D.brownian H (actRow (ℱ := ℱ) (μ := μ) G H i) s ω := by
      rw [hr _ htH, hr s hsH]
      ring
    rw [he]
    exact (abs_sub _ _).trans (by linarith [hm _ htH, hm s hsH])
  have hsu' : (s : ℝ) ≤ (u : ℝ) := by exact_mod_cast hsu
  have hbound := activity_upper_signed (hat := hsu') hν
    (hd i (hw.const_mul _) s u s.coe_nonneg hsu')
    (fun t _ ↦ (actTarget_bounds E i t.toNNReal ω).2.le)
    (fun _ ↦ M) (fun _ ↦ 0) continuous_const continuous_const
    (fun _ _ ↦ hK.le.trans (le_max_right _ _))
    (δ := 2 * Y)
  have hreg : ∃ k : C(HorizonTime ((u : ℝ) - s), ℝ), Monotone k ∧
      ∀ v : HorizonTime ((u : ℝ) - s), M = M +
        (∫ _ in (0 : ℝ)..(v : ℝ), ν * (K - M)) + (0 - 0) + k v := by
    let k : C(HorizonTime ((u : ℝ) - s), ℝ) :=
      ⟨fun v ↦ (ν * (M - K)) * (v : ℝ), continuous_const.mul continuous_subtype_val⟩
    refine ⟨k, fun a b hab ↦ mul_le_mul_of_nonneg_left hab
      (mul_nonneg hν.le (sub_nonneg.mpr (le_max_right _ _))), fun v ↦ ?_⟩
    simp only [k, ContinuousMap.coe_mk, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      add_zero]
    ring
  have ht0 : act E i s ω - M ≤ 2 * Y :=
    (sub_nonpos.mpr (le_max_left _ _)).trans (by positivity)
  have hupper := hbound hreg (by simpa only [Real.toNNReal_coe] using ht0) (fun t ht ↦ by
    simpa only [Real.toNNReal_coe, sub_self, sub_zero] using (abs_le.mp (hdiff t ht)).1)
  have hlast := (abs_le.mp (hdiff u ⟨by exact_mod_cast hsu, le_rfl⟩)).2
  simp only [Real.toNNReal_coe, sub_self, sub_zero] at hupper hlast
  have hM : M ≤ act E i s ω + K :=
    max_le (by linarith) (by linarith [hp i s])
  linarith

include floor D

/-- **(12), averaged over an event known at `s`**, for one convex test. -/
private theorem convex_moment (i : Fin N) (s r : ℝ≥0)
    {R : ℝ} (hR : 0 < R) {A : Set Ω} (hA : MeasurableSet[ℱ s] A)
    (hx : IntegrableOn (act E i s) A μ) :
    ∫ ω in A, convexQuadratic R (act E i (s + r) ω) ∂μ ≤
      Real.exp (-(mind E).activity.ν * r) *
          ∫ ω in A, convexQuadratic R (act E i s ω) ∂μ +
        ((mind E).activity.ν * (1 - (mind E).activity.g) ^ 2 +
            (G i) ^ 2) * μ.real A / (mind E).activity.ν *
          (1 - Real.exp (-(mind E).activity.ν * r)) := by
  set ν := (mind E).activity.ν
  set c := 1 - (mind E).activity.g
  set G2 := (G i) ^ 2
  set f := convexQuadratic R
  have hν : 0 < ν := (mind E).activity.ν_pos
  set Y := fun ω ↦ rowMaximum E D i (s + r) ω
  set bnd : Ω → ℝ := fun ω ↦ 2 * R * (act E i s ω + c + 4 * Y ω)
  have hbnd : IntegrableOn bnd A μ :=
    ((hx.add (integrableOn_const (by simp))).add
      (((rowMaximum_integrable E D i (s + r)).integrableOn).const_mul 4)).const_mul (2 * R)
  have hdom : ∀ᵐ ω ∂μ, ∀ u : ℝ≥0, s ≤ u → u ≤ s + r →
      0 ≤ f (act E i u ω) ∧ f (act E i u ω) ≤ bnd ω := by
    filter_upwards [activity_window_large E floor D i s r, act_nonneg E] with ω hw hp u hsu hur
    exact ⟨(convex_bounds hR _).1, (convex_le_linear hR (hp i u)).trans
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
  have hmart : Martingale (convexMartingale E D i H hR) ℱ μ :=
    rowCont_martingale D.brownian H _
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
    have hAa : MeasurableSet[ℱ a] A := ℱ.mono hsa A hA
    have hAm : MeasurableSet A := ℱ.le s A hA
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
      have hG2 : 0 ≤ G2 := sq_nonneg (G i)
      have hm1 := mul_le_mul_of_nonneg_left hpt.2 hν.le
      have hm2 := mul_nonneg hν.le hpt.1
      have hm3 := mul_nonneg hν.le hc2
      change ‖g p.2 p.1‖ ≤ _
      rw [hg, Real.norm_eq_abs, abs_le]
      dsimp only
      constructor <;> nlinarith
    -- integrate the pathwise inequality over `A`
    have hpath := convex_step E floor D i H hR
    have hl1 := hint b (le_add_of_nonneg_right bot_le) hbH
    have hl2 := hint a hsa (hab.trans hbH)
    have hm1 : IntegrableOn (convexMartingale E D i H hR b) A μ := (hmart.integrable b).integrableOn
    have hm2 : IntegrableOn (convexMartingale E D i H hR a) A μ := (hmart.integrable a).integrableOn
    have hd1 : Integrable (fun ω ↦ f (act E i b ω) - f (act E i a ω)) (μ.restrict A) :=
      hl1.sub hl2
    have hd2 : Integrable
        (fun ω ↦ convexMartingale E D i H hR b ω - convexMartingale E D i H hR a ω)
        (μ.restrict A) := hm1.sub hm2
    have hl : Integrable (fun ω ↦ f (act E i b ω) - f (act E i a ω) -
        (convexMartingale E D i H hR b ω - convexMartingale E D i H hR a ω))
        (μ.restrict A) := hd1.sub hd2
    have hle := integral_mono_ae hl hG.integral_prod_left
      (ae_restrict_of_ae (hpath.mono fun ω h ↦ by
        change _ ≤ ∫ y in Ioc a b, g y ω ∂timeMeasure
        rw [hg]
        exact h a b hab hbH))
    have hmart0 : ∫ ω in A, convexMartingale E D i H hR a ω ∂μ =
        ∫ ω in A, convexMartingale E D i H hR b ω ∂μ :=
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
theorem conditional_activity_moment (i : Fin N) (s r : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[ℱ s] A) :
    ∫⁻ ω in A, ENNReal.ofReal (act E i (s + r) ω ^ 2) ∂μ ≤
      ENNReal.ofReal (Real.exp (-(mind E).activity.ν * r)) *
          ∫⁻ ω in A, ENNReal.ofReal (act E i s ω ^ 2) ∂μ +
        ENNReal.ofReal ((1 - Real.exp (-(mind E).activity.ν * r)) *
          ((1 - (mind E).activity.g) ^ 2 + (G i) ^ 2 /
            (mind E).activity.ν)) * μ A := by
  set ν := (mind E).activity.ν
  set c := 1 - (mind E).activity.g
  set G2 := (G i) ^ 2
  have hν : 0 < ν := (mind E).activity.ν_pos
  set e := Real.exp (-ν * r)
  have he : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [r.coe_nonneg])
  set K := (1 - e) * (c ^ 2 + G2 / ν)
  have hK : 0 ≤ K := mul_nonneg (by linarith) (add_nonneg (sq_nonneg _)
    (div_nonneg (sq_nonneg (G i)) hν.le))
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
          (ν * c ^ 2 + G2) * μ.real A / ν * (1 - e) := convex_moment E floor D i s r hR hA hx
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
          (act_measurable E i s)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_of_ae (act_nonneg E)] with ω hp
      rw [Real.norm_eq_abs, abs_of_nonneg (convex_bounds hR _).1]
      exact convex_le_linear hR (hp i s)
    have hintr : Integrable (fun ω ↦ convexQuadratic ((k : ℝ) + 1) (act E i (s + r) ω))
        (μ.restrict A) := by
      have hb : IntegrableOn (fun ω ↦ 2 * ((k : ℝ) + 1) *
          (act E i s ω + c + 4 * rowMaximum E D i (s + r) ω)) A μ :=
        ((hx.add (integrableOn_const (by simp))).add
          (((rowMaximum_integrable E D i (s + r)).integrableOn).const_mul 4)).const_mul _
      refine Integrable.mono' hb ((convex_smooth hR).continuous.measurable.comp
        (act_measurable E i (s + r))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_of_ae (activity_window_large E floor D i s r),
        ae_restrict_of_ae (act_nonneg E)] with ω hw hp
      rw [Real.norm_eq_abs, abs_of_nonneg (convex_bounds hR _).1]
      exact (convex_le_linear hR (hp i _)).trans (mul_le_mul_of_nonneg_left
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


omit floor D

/-- (6)'s `𝒳* = N T⁺² + Σ_i G_i²/ν`, written content by content. -/
def momentStar (G : Fin N → ℝ) : ℝ :=
  (N : ℝ) * (1 - (mind E).activity.g) ^ 2 + ∑ i, G i ^ 2 / (mind E).activity.ν

/-- The activity moment `𝒳(t) = Σ_i x_i(t)²`. -/
def actMoment (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i, act E i t ω ^ 2

theorem actMoment_nonneg (t : ℝ≥0) (ω : Ω) :
    0 ≤ actMoment E t ω := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem actMoment_adapted (t : ℝ≥0) :
    Measurable[ℱ t] (actMoment E t) := by
  unfold actMoment
  exact Finset.measurable_sum _ fun i _ ↦ ((act_adapted E i t).measurable).pow_const 2

private theorem momentStar_sum (G : Fin N → ℝ) :
    momentStar E G = ∑ i, ((1 - (mind E).activity.g) ^ 2 +
      G i ^ 2 / (mind E).activity.ν) := by
  simp [momentStar, Finset.sum_add_distrib, nsmul_eq_mul]

theorem momentStar_pos (hN : 0 < N) (G : Fin N → ℝ) : 0 < momentStar E G := by
  unfold momentStar
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hg : 0 < 1 - (mind E).activity.g := sub_pos.mpr (mind E).activity.g_lt_one
  have hν := (mind E).activity.ν_pos
  exact add_pos_of_pos_of_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) hν.le)

include floor D in
/-- **(12) for the activity moment.** -/
theorem sum_moment (s r : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[ℱ s] A) :
    ∫⁻ ω in A, ENNReal.ofReal (actMoment E (s + r) ω) ∂μ ≤
      ENNReal.ofReal (Real.exp (-(mind E).activity.ν * r)) *
          ∫⁻ ω in A, ENNReal.ofReal (actMoment E s ω) ∂μ +
        ENNReal.ofReal ((1 - Real.exp (-(mind E).activity.ν * r)) * momentStar E G) *
          μ A := by
  set e := Real.exp (-(mind E).activity.ν * r)
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := (mind E).activity.ν_pos; nlinarith [r.coe_nonneg])
  have hsplit : ∀ t ω, ENNReal.ofReal (actMoment E t ω) =
      ∑ i, ENNReal.ofReal (act E i t ω ^ 2) := fun t ω ↦
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _
  have hmeas : ∀ t i, Measurable fun ω ↦ ENNReal.ofReal (act E i t ω ^ 2) := fun t i ↦
    ((act_measurable E i t).pow_const 2).ennreal_ofReal
  simp_rw [hsplit, momentStar_sum]
  rw [lintegral_finsetSum _ fun i _ ↦ hmeas _ i, lintegral_finsetSum _ fun i _ ↦ hmeas _ i]
  calc ∑ i, ∫⁻ ω in A, ENNReal.ofReal (act E i (s + r) ω ^ 2) ∂μ
      ≤ ∑ i, (ENNReal.ofReal e * ∫⁻ ω in A, ENNReal.ofReal (act E i s ω ^ 2) ∂μ +
          ENNReal.ofReal ((1 - e) * ((1 - (mind E).activity.g) ^ 2 +
            G i ^ 2 / (mind E).activity.ν)) * μ A) :=
        Finset.sum_le_sum fun i _ ↦ conditional_activity_moment E floor D i s r hA
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (by linarith)
            (add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _)
              (mind E).activity.ν_pos.le)), ← Finset.mul_sum]

theorem actMoment_continuous (ω : Ω) : Continuous (fun t ↦ actMoment E t ω) := by
  unfold actMoment
  exact continuous_finsetSum _ fun i _ ↦ (act_continuous E i ω).pow 2

theorem activity_sq_le_moment (i : Fin N) (t : ℝ≥0) (ω : Ω) :
    act E i t ω ^ 2 ≤ actMoment E t ω :=
  Finset.single_le_sum (f := fun j ↦ act E j t ω ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

include floor D in
/-- On a fixed finite horizon, localization in the initial activity makes
the whole activity moment dominated by an integrable random variable. -/
theorem moment_envelope (M : ℝ) (H : ℝ≥0) :
    ∃ Y : Ω → ℝ, Integrable Y μ ∧
      ∀ᵐ ω ∂μ, ∀ t ≤ H, actMoment E 0 ω ≤ M → actMoment E t ω ≤ Y ω := by
  let c := 1 - (mind E).activity.g
  let Y (i : Fin N) (ω : Ω) := (Real.sqrt M + c + 4 * rowMaximum E D i H ω) ^ 2
  refine ⟨fun ω ↦ ∑ i, Y i ω, integrable_finsetSum _ (fun i _ ↦ ?_), ?_⟩
  · have hc : MemLp (fun _ : Ω ↦ Real.sqrt M + c) 2 μ := memLp_const _
    have hm := hc.add ((rowMaximum_bound E D i H).1.const_mul 4)
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
  · filter_upwards [ae_all_iff.mpr (fun i ↦ activity_window_large E floor D i 0 H),
      act_nonneg E] with ω hω hp t ht hm
    apply Finset.sum_le_sum
    intro i _
    have hx := Real.le_sqrt_of_sq_le ((activity_sq_le_moment E i 0 ω).trans hm)
    have hy := hω i t bot_le (by simpa only [zero_add] using ht)
    rw [zero_add] at hy
    dsimp only [Y]
    apply pow_le_pow_left₀ (hp i t) _ 2
    dsimp only [c]
    linarith

end
end MindFormal.A1647OwnNoiseCover
