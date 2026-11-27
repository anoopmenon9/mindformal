import MindFormal.Example.A705SupportPrograms.ReturnLimit
import MindFormal.Run.ResponsivePerturbation.TransverseExpansion
import Mathlib.MeasureTheory.Integral.Indicator

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! Vanishing noise along any sequence. Almost surely the actual first act is
eventually native, on the side of `t*` given by the sign of the Gaussian response
`Z`, and `(τ - t*)/χ → -Z/Ō'(t*)`; the awareness, early-act and late-act
probabilities all tend to one half. -/
namespace MindFormal.A705SupportPrograms.Return
noncomputable section
open Set MeasureTheory ProbabilityTheory Metric ResponsiveSearch Filter Topology
open scoped NNReal
attribute [local instance] Classical.propDecidable EquationGround.probability

variable {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)

/-- The retained first output record. -/
def actRecord (χ : ℝ) (hχ : 0 < χ) (ω : Ω) : ActionSlot (Fin 3) :=
  (expR G hG χ hχ).supportRecord 1 false 0 ω

/-- A first act strictly before `t*`. -/
def earlySet (χ : ℝ) (hχ : 0 < χ) : Set Ω :=
  {ω | (actRecord G hG χ hχ ω).2 = Sum.inl 1 ∧ (actRecord G hG χ hχ ω).1 < C.tstar}

/-- A first act strictly after `t*`. -/
def lateSet (χ : ℝ) (hχ : 0 < χ) : Set Ω :=
  {ω | (actRecord G hG χ hχ ω).2 = Sum.inl 1 ∧ C.tstar < (actRecord G hG χ hχ ω).1}

theorem earlySet_measurable (χ : ℝ) (hχ : 0 < χ) : MeasurableSet (earlySet G hG χ hχ) := by
  have hm := (expR G hG χ hχ).support_record_measurable 1 false 0
  exact (measurableSet_eq_fun hm.snd measurable_const).inter (measurableSet_lt hm.fst measurable_const)

/-- A native first act before the reply time. -/
def beforeSet (χ : ℝ) (hχ : 0 < χ) : Set Ω :=
  {ω | (actRecord G hG χ hχ ω).2 = Sum.inl 1 ∧ (actRecord G hG χ hχ ω).1 < 1 / 4}

theorem beforeSet_measurable (χ : ℝ) (hχ : 0 < χ) : MeasurableSet (beforeSet G hG χ hχ) := by
  have hm := (expR G hG χ hχ).support_record_measurable 1 false 0
  exact (measurableSet_eq_fun hm.snd measurable_const).inter (measurableSet_lt hm.fst measurable_const)

theorem lateSet_measurable (χ : ℝ) (hχ : 0 < χ) : MeasurableSet (lateSet G hG χ hχ) := by
  have hm := (expR G hG χ hχ).support_record_measurable 1 false 0
  exact (measurableSet_eq_fun hm.snd measurable_const).inter (measurableSet_lt measurable_const hm.fst)

/-- Eventually along a vanishing sequence, on one realization. -/
theorem eventually_package (χs : ℕ → ℝ) (hpos : ∀ n, 0 < χs n) (hlim : Tendsto χs atTop (𝓝 0))
    (ω : Ω) (hc : ∀ k, Continuous fun t ↦ G.brownian k t ω) (h0 : ∀ k, G.brownian k 0 ω = 0)
    (hgood : ∀ n, (expR G hG (χs n) (hpos n)).own.data.toPhysicalNoiseData.Good ω)
    (hdrv : ∀ n, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ c,
      ((expR G hG (χs n) (hpos n)).supportHistory ω).driver t.toNNReal c = χs n * groundPath G ω t c)
    (hZ : Zres G ω ≠ 0) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ᶠ n in atTop, ∃ τ ∈ Ioo 0 C.δ,
      actRecord G hG (χs n) (hpos n) ω = (τ, Sum.inl 1) ∧
      scoreL (((expR G hG (χs n) (hpos n)).supportHistory ω).state τ) = C.a ∧
      |τ - C.tstar| ≤ 10 * (‖scoreL‖ * (χs n * W * eL)) ∧
      ‖((expR G hG (χs n) (hpos n)).supportHistory ω).state τ - ybar τ -
        χs n • linSol (wpath G ω) τ‖ ≤ χs n ^ 2 * Qc W ∧
      (ω ∈ hit (expR G hG (χs n) (hpos n)) ↔ τ < C.tstar) ∧
      (0 < Zres G ω → τ < C.tstar) ∧ (Zres G ω < 0 → C.tstar < τ) ∧
      ∀ t ∈ Icc 0 loc.T0, ‖((expR G hG (χs n) (hpos n)).supportHistory ω).state t - ybar t -
        χs n • linSol (wpath G ω) t‖ ≤ χs n ^ 2 * Qc W := by
  obtain ⟨W, hW, χ0, hχ0, hsn⟩ := small_noise G hG ω hc h0
  have hside : ∃ χ1 : ℝ, 0 < χ1 ∧ ∀ n, χs n < χ1 → ∀ τ ∈ Ioo 0 C.δ,
      scoreL (((expR G hG (χs n) (hpos n)).supportHistory ω).state τ) = C.a →
      (∀ s ∈ Ico 0 τ, scoreL (((expR G hG (χs n) (hpos n)).supportHistory ω).state s) < C.a) →
      (∀ t ∈ Icc 0 loc.T0,
        ‖((expR G hG (χs n) (hpos n)).supportHistory ω).state t - ybar t‖ ≤ χs n * W * eL ∧
        ‖((expR G hG (χs n) (hpos n)).supportHistory ω).state t - ybar t -
          χs n • linSol (wpath G ω) t‖ ≤ χs n ^ 2 * Qc W) →
      (0 < Zres G ω → τ < C.tstar) ∧ (Zres G ω < 0 → C.tstar < τ) := by
    have hts : C.tstar ∈ Icc 0 loc.T0 := ⟨C.ht0.le, (C.htδ.trans_le C.hδT).le⟩
    rcases lt_or_gt_of_ne hZ with hneg | hposZ
    · obtain ⟨χ1, h1, hl⟩ := late_of_neg G hG ω hc h0 W hW hneg
      exact ⟨χ1, h1, fun n hn τ hτ ha _ hb ↦
        ⟨fun h ↦ absurd h (not_lt.mpr hneg.le), fun _ ↦ hl (χs n) (hpos n) hn τ hτ.1.le ha hb⟩⟩
    · obtain ⟨χ1, h1, he⟩ := early_of_pos G hG ω W hposZ
      exact ⟨χ1, h1, fun n hn τ hτ ha hbf hb ↦
        ⟨fun _ ↦ he (χs n) (hpos n) hn τ ha hbf (hb C.tstar hts).2, fun h ↦ absurd h (not_lt.mpr hposZ.le)⟩⟩
  obtain ⟨χ1, hχ1, hside⟩ := hside
  refine ⟨W, hW, ?_⟩
  filter_upwards [hlim.eventually (Iio_mem_nhds (lt_min hχ0 hχ1))] with n hn
  obtain ⟨τ, hτ, hev, hτa, hbefore, hdist, hhit, hbd⟩ :=
    hsn (χs n) (hpos n) (hn.trans_le (min_le_left _ _)) (hgood n) (hdrv n)
  have hrec : actRecord G hG (χs n) (hpos n) ω = (τ, Sum.inl 1) :=
    ((expR G hG (χs n) (hpos n)).support_record_event_iff 1 false 0 ω τ 1).mpr
      (hev 1 (by have := hτ.2; have := C.hδT; have := loc.hT01; push_cast; linarith))
  have hτT : τ ∈ Icc 0 loc.T0 := ⟨hτ.1.le, (hτ.2.trans_le C.hδT).le⟩
  have hs := hside n (hn.trans_le (min_le_right _ _)) τ hτ hτa hbefore hbd
  exact ⟨τ, hτ, hrec, hτa, hdist, (hbd τ hτT).2, hhit, hs.1, hs.2, fun t ht ↦ (hbd t ht).2⟩

/-- The response is almost surely nonzero, and has a measurable version. -/
theorem Z_facts : ∃ v : ℝ≥0, v ≠ 0 ∧ ∃ Zm : Ω → ℝ, Measurable Zm ∧ Zres G =ᵐ[G.μ] Zm ∧
    HasLaw Zm (gaussianReal 0 v) G.μ ∧ (∀ᵐ ω ∂G.μ, Zres G ω ≠ 0) := by
  obtain ⟨v, hv, hlaw⟩ := Z_law G
  refine ⟨v, hv, hlaw.aemeasurable.mk _, hlaw.aemeasurable.measurable_mk, hlaw.aemeasurable.ae_eq_mk,
    hlaw.congr hlaw.aemeasurable.ae_eq_mk.symm, ?_⟩
  let : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  have hnull : G.μ (Zres G ⁻¹' {0}) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0), hlaw.map_eq,
      measure_singleton]
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact hnull

/-- Vanishing noise along any sequence. -/
theorem seq_limits (χs : ℕ → ℝ) (hpos : ∀ n, 0 < χs n) (hlim : Tendsto χs atTop (𝓝 0)) :
    Tendsto (fun n ↦ G.μ.real (hit (expR G hG (χs n) (hpos n)))) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun n ↦ G.μ.real (earlySet G hG (χs n) (hpos n))) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun n ↦ G.μ.real (lateSet G hG (χs n) (hpos n))) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun n ↦ G.μ.real (beforeSet G hG (χs n) (hpos n))) atTop (𝓝 1) ∧
    (∀ᵐ ω ∂G.μ, ∀ᶠ n in atTop, ∃ τ ∈ Ioo 0 C.δ, actRecord G hG (χs n) (hpos n) ω = (τ, Sum.inl 1)) ∧
    (∀ᵐ ω ∂G.μ, ∃ Q : ℝ, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 loc.T0,
      ‖((expR G hG (χs n) (hpos n)).supportHistory ω).state t - ybar t - χs n • linSol (wpath G ω) t‖ ≤
        χs n ^ 2 * Q) ∧
    ∀ᵐ ω ∂G.μ, Tendsto (fun n ↦ ((actRecord G hG (χs n) (hpos n) ω).1 - C.tstar) / χs n) atTop
      (𝓝 (-Zres G ω / gbar C.tstar)) := by
  obtain ⟨v, hv, Zm, hZm, hZeq, hlawm, hZ0⟩ := Z_facts G
  obtain ⟨hneg, hposZ⟩ := ResponsivePerturbation.gaussian_center_halves hlawm hv
  have hgood : ∀ᵐ ω ∂G.μ, ∀ n, (expR G hG (χs n) (hpos n)).own.data.toPhysicalNoiseData.Good ω :=
    ae_all_iff.mpr fun n ↦ physicalBrownian_good_ae (expR G hG (χs n) (hpos n)).own.data.toPhysicalNoiseData
  have hdrv : ∀ᵐ ω ∂G.μ, ∀ n, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ c,
      ((expR G hG (χs n) (hpos n)).supportHistory ω).driver t.toNNReal c = χs n * groundPath G ω t c :=
    ae_all_iff.mpr fun n ↦
      driver_eq (χs n) (hpos n) C.a (3 / 10) G hG (discontinuousWorld (χs n) C.a G C.tstar)
  have hpack : ∀ᵐ ω ∂G.μ, Zres G ω = Zm ω ∧ Zres G ω ≠ 0 ∧ (∀ k, Continuous fun t ↦ G.brownian k t ω) ∧
      ∃ W : ℝ, 0 ≤ W ∧ ∀ᶠ n in atTop, ∃ τ ∈ Ioo 0 C.δ,
        actRecord G hG (χs n) (hpos n) ω = (τ, Sum.inl 1) ∧
        scoreL (((expR G hG (χs n) (hpos n)).supportHistory ω).state τ) = C.a ∧
        |τ - C.tstar| ≤ 10 * (‖scoreL‖ * (χs n * W * eL)) ∧
        ‖((expR G hG (χs n) (hpos n)).supportHistory ω).state τ - ybar τ -
          χs n • linSol (wpath G ω) τ‖ ≤ χs n ^ 2 * Qc W ∧
        (ω ∈ hit (expR G hG (χs n) (hpos n)) ↔ τ < C.tstar) ∧
        (0 < Zres G ω → τ < C.tstar) ∧ (Zres G ω < 0 → C.tstar < τ) ∧
        ∀ t ∈ Icc 0 loc.T0, ‖((expR G hG (χs n) (hpos n)).supportHistory ω).state t - ybar t -
          χs n • linSol (wpath G ω) t‖ ≤ χs n ^ 2 * Qc W := by
    filter_upwards [paths_good G, hgood, hdrv, hZeq, hZ0] with ω hp hg hd he hz
    exact ⟨he, hz, fun k ↦ (hp k).1, eventually_package G hG χs hpos hlim ω (fun k ↦ (hp k).1)
      (fun k ↦ (hp k).2) hg hd hz⟩
  have hAm : MeasurableSet {ω | 0 < Zm ω} := measurableSet_lt measurable_const hZm
  have hBm : MeasurableSet {ω | Zm ω < 0} := measurableSet_lt hZm measurable_const
  have hreal {As : ℕ → Set Ω} {A : Set Ω} (h : Tendsto (fun n ↦ G.μ (As n)) atTop (𝓝 (G.μ A)))
      (hA : G.μ.real A = 1 / 2) : Tendsto (fun n ↦ G.μ.real (As n)) atTop (𝓝 (1 / 2)) := by
    rw [← hA]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply hreal _ hposZ
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hAm
      (fun n ↦ hit_measurable _)
    filter_upwards [hpack] with ω hpw
    obtain ⟨he, hz, -, W, -, hev⟩ := hpw
    filter_upwards [hev] with n hpn
    obtain ⟨τ, -, -, -, -, -, hhit, hp, hn, -⟩ := hpn
    rw [hhit, ← he]
    rcases lt_or_gt_of_ne hz with h | h
    · exact ⟨fun hl ↦ absurd (hn h) (not_lt.mpr hl.le), fun hl ↦ absurd hl (not_lt.mpr h.le)⟩
    · exact ⟨fun _ ↦ h, fun _ ↦ hp h⟩
  · apply hreal _ hposZ
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hAm
      (fun n ↦ earlySet_measurable G hG _ _)
    filter_upwards [hpack] with ω hpw
    obtain ⟨he, hz, -, W, -, hev⟩ := hpw
    filter_upwards [hev] with n hpn
    obtain ⟨τ, -, hrec, -, -, -, -, hp, hn, -⟩ := hpn
    simp only [earlySet, Set.mem_ofPred_eq, hrec, true_and, ← he]
    rcases lt_or_gt_of_ne hz with h | h
    · exact ⟨fun hl ↦ absurd (hn h) (not_lt.mpr hl.le), fun hl ↦ absurd hl (not_lt.mpr h.le)⟩
    · exact ⟨fun _ ↦ h, fun _ ↦ hp h⟩
  · apply hreal _ hneg
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hBm
      (fun n ↦ lateSet_measurable G hG _ _)
    filter_upwards [hpack] with ω hpw
    obtain ⟨he, hz, -, W, -, hev⟩ := hpw
    filter_upwards [hev] with n hpn
    obtain ⟨τ, -, hrec, -, -, -, -, hp, hn, -⟩ := hpn
    simp only [lateSet, Set.mem_ofPred_eq, hrec, true_and, ← he]
    rcases lt_or_gt_of_ne hz with h | h
    · exact ⟨fun _ ↦ h, fun _ ↦ hn h⟩
    · exact ⟨fun hl ↦ absurd (hp h) (not_lt.mpr hl.le), fun hl ↦ absurd hl (not_lt.mpr h.le)⟩
  · have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.univ
      (fun n ↦ beforeSet_measurable G hG (χs n) (hpos n)) (by
        filter_upwards [hpack] with ω hpw
        obtain ⟨-, -, -, W, -, hev⟩ := hpw
        filter_upwards [hev] with n hpn
        obtain ⟨τ, hτ, hrec, -⟩ := hpn
        simp only [beforeSet, Set.mem_ofPred_eq, hrec, true_and, mem_univ, iff_true]
        linarith [hτ.2, C.hδT, loc.hT01])
    rw [measure_univ] at h
    exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
  · filter_upwards [hpack] with ω hpw
    obtain ⟨-, -, -, W, -, hev⟩ := hpw
    filter_upwards [hev] with n hpn
    obtain ⟨τ, hτ, hrec, -⟩ := hpn
    exact ⟨τ, hτ, hrec⟩
  · filter_upwards [hpack] with ω hpw
    obtain ⟨-, -, -, W, -, hev⟩ := hpw
    refine ⟨Qc W, ?_⟩
    filter_upwards [hev] with n hpn
    obtain ⟨τ, -, -, -, -, -, -, -, -, hwin⟩ := hpn
    exact hwin
  · filter_upwards [hpack, paths_good G] with ω hpk hp
    obtain ⟨-, -, hc, W, hW, hev⟩ := hpk
    have hzc := (linSol_spec (wpath G ω) (wpath_continuous G hc) (wpath_zero G fun k ↦ (hp k).2)).1
    let τ : ℕ → ℝ := fun n ↦ (actRecord G hG (χs n) (hpos n) ω).1
    let fn : ℕ → ℝ → ℝ := fun n t ↦ scoreL (((expR G hG (χs n) (hpos n)).supportHistory ω).state t)
    have hbound : Tendsto (fun n ↦ 10 * (‖scoreL‖ * (χs n * W * eL))) atTop (𝓝 0) := by
      simpa using (((hlim.mul_const W).mul_const eL).const_mul ‖scoreL‖).const_mul 10
    have hτlim : Tendsto τ atTop (𝓝 C.tstar) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
      filter_upwards [hev] with n hpn
      obtain ⟨t, -, hrec, -, hd, -⟩ := hpn
      simp only [τ, hrec, Real.norm_eq_abs]
      exact hd
    have hzlim : Tendsto (fun n ↦ scoreL (linSol (wpath G ω) (τ n))) atTop (𝓝 (Zres G ω)) :=
      ((scoreL.continuous.comp hzc).tendsto C.tstar).comp hτlim
    have hrlim : Tendsto (fun n ↦ scoreL (((expR G hG (χs n) (hpos n)).supportHistory ω).state (τ n) -
        ybar (τ n) - χs n • linSol (wpath G ω) (τ n)) / χs n) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hb2 : Tendsto (fun n ↦ ‖scoreL‖ * (χs n * Qc W)) atTop (𝓝 0) := by
        simpa using (hlim.mul_const (Qc W)).const_mul ‖scoreL‖
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hb2
      filter_upwards [hev] with n hpn
      obtain ⟨t, -, hrec, -, -, hrem, -⟩ := hpn
      have ht : τ n = t := by simp only [τ, hrec]
      rw [sub_zero, ht, norm_div, Real.norm_eq_abs (χs n), abs_of_pos (hpos n), div_le_iff₀ (hpos n)]
      calc _ ≤ ‖scoreL‖ * (χs n ^ 2 * Qc W) :=
            (scoreL.le_opNorm _).trans (mul_le_mul_of_nonneg_left hrem (norm_nonneg _))
        _ = _ := by ring
    have hp' : Tendsto (fun n ↦ (fn n (τ n) - Obar (τ n)) / χs n) atTop (𝓝 (Zres G ω)) := by
      have h := hzlim.add hrlim
      rw [add_zero] at h
      apply h.congr
      intro n
      have hne := (hpos n).ne'
      simp only [fn, Obar, map_sub, map_smul, smul_eq_mul]
      field_simp
      ring
    have hslope : gbar C.tstar ≠ 0 := by
      have := C.hslope C.tstar ⟨C.ht0.le, C.htδ.le⟩; linarith
    have := ResponsivePerturbation.transverse_expansion atTop Obar fn τ χs C.tstar (gbar C.tstar) (Zres G ω)
      Obar_hasDeriv hslope hτlim (Eventually.of_forall fun n ↦ (hpos n).ne')
      (by
        filter_upwards [hev] with n hpn
        obtain ⟨t, -, hrec, ha, -⟩ := hpn
        simp only [fn, τ, hrec, ha, C.hcross])
      hp'
    exact this

/-- The awareness limit in the source's vanishing-noise filter. -/
theorem hit_limit :
    Tendsto (fun χ : {χ : ℝ // 0 < χ} ↦ G.μ.real (hit (expR G hG χ χ.property)))
      (comap Subtype.val (𝓝[>] 0)) (𝓝 (1 / 2)) := by
  rw [tendsto_iff_seq_tendsto]
  intro x hx
  have h0 : Tendsto (fun n ↦ (x n).val) atTop (𝓝 0) :=
    (tendsto_comap_iff.mp hx).mono_right nhdsWithin_le_nhds
  exact (seq_limits G hG (fun n ↦ (x n).val) (fun n ↦ (x n).property) h0).1

theorem ybar_window (t : ℝ) (ht : t ∈ Icc 0 loc.T0) : ybar t = (refRun C.a C.tstar).state t :=
  unique_window (1 / 4) C.a 0 C.tstar t ht

/-- The linear response solves the first-variation equation along the reference
with the full Jacobian and the eighteen loaded ground paths as forcing. -/
theorem linSol_window (ω : Ω) (hc : ∀ k, Continuous fun t ↦ G.brownian k t ω)
    (h0 : ∀ k, G.brownian k 0 ω = 0) :
    Continuous (linSol (wpath G ω)) ∧ linSol (wpath G ω) 0 = 0 ∧
      ∀ t ∈ Icc 0 loc.T0, linSol (wpath G ω) t =
        (∫ s in (0 : ℝ)..t, fderiv ℝ preDrift ((refRun C.a C.tstar).state s) (linSol (wpath G ω) s)) +
          fun c ↦ noisy c * G.brownian c t.toNNReal ω := by
  obtain ⟨hzc, hz0, hzeq⟩ := linSol_spec (wpath G ω) (wpath_continuous G hc) (wpath_zero G h0)
  refine ⟨hzc, hz0, fun t ht ↦ ?_⟩
  have hI : (∫ s in (0 : ℝ)..t, Ajac s (linSol (wpath G ω) s)) =
      ∫ s in (0 : ℝ)..t, fderiv ℝ preDrift ((refRun C.a C.tstar).state s) (linSol (wpath G ω) s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    have hsI : s ∈ Icc 0 loc.T0 := ⟨hs.1, hs.2.trans ht.2⟩
    change Ajac s (linSol (wpath G ω) s) = fderiv ℝ preDrift ((refRun C.a C.tstar).state s) (linSol (wpath G ω) s)
    rw [Ajac_eq s hsI, ybar_window s hsI]
  have hW : wpath G ω t = fun c ↦ noisy c * G.brownian c t.toNNReal ω := by
    have h1 : t ≤ 1 := ht.2.trans (loc.hT01.trans (by norm_num))
    change groundPath G ω (max 0 (min t 1)) = _
    rw [min_eq_left h1, max_eq_right ht.1]
    rfl
  rw [hzeq t ht, hI, hW]
end
end MindFormal.A705SupportPrograms.Return
