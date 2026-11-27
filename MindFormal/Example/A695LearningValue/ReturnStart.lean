import MindFormal.Example.A641Awareness.NoiseCorner
import MindFormal.Tools.A695LearningValue.ReturnCurves
import MindFormal.Tools.ContinuousReadEvents

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.ReturnStart
noncomputable section
open Set MeasureTheory ProbabilityTheory A641Awareness A641Awareness.ZeroTargets
open scoped NNReal ENNReal
variable {Ω : Type*} [MeasurableSpace Ω]

def hit (P : Parameters) (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (a : ℝ≥0) (v : Fin 2 → ℝ) (H : ℝ≥0) (bar : ℝ) : Set Ω :=
  {ω | ∃ t ∈ Icc 0 H, bar ≤ mindActivity ((global P G hG a v ω).state t) 0}

theorem hit_measurable (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (a : ℝ≥0) (v : Fin 2 → ℝ) (H : ℝ≥0) (bar : ℝ) :
    MeasurableSet (hit P G hG a v H bar) := by
  let X := fun (t : ℝ≥0) ω ↦ mindActivity ((global P G hG a v ω).state t) 0
  have hm : ∀ t, StronglyMeasurable (X t) :=
    fun t ↦ (measurable_activity P G hG a v t).stronglyMeasurable
  exact measurableSet_interval_hit (Filtration.stronglyAdapted_natural hm)
    (fun ω ↦ ((continuous_apply _).comp (global P G hG a v ω).state.continuous).comp
      continuous_subtype_val) 0 H bar

theorem hit_order (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) {a b : ℝ≥0} (hab : a ≤ b)
    (v : Fin 2 → ℝ) (H : ℝ≥0) (bar : ℝ) :
    hit P G hG a v H bar ≤ᵐ[G.μ] hit P G hG b v H bar := by
  filter_upwards [ae_scalar_original P G hG a v H,
    ae_scalar_original P G hG b v H] with ω ha hb hω
  obtain ⟨t, ht, hh⟩ := hω
  let s : HorizonTime (H : ℝ) := ⟨t, t.coe_nonneg, ht.2⟩
  refine ⟨t, ht, hh.trans ?_⟩
  have he := scalarOU_start_mono H.coe_nonneg ⟨P.rate, P.rate_pos.le⟩ a.coe_nonneg
    (show (a : ℝ) ≤ b from hab) (scalePath P.noise (unitPath G H ω)) s
  rw [← ha s, ← hb s] at he
  exact he

/-- On the same native instance and original Brownian sources, strictly
larger entering activity strictly raises passage probability even when
both starts lie below awareness. All other initial coordinates agree. -/
theorem strict_passage (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) {a b : ℝ≥0} (hab : a < b)
    (v : Fin 2 → ℝ) (H : ℝ≥0) (hH : 0 < H) {bar : ℝ} (hbbar : (b : ℝ) < bar) :
    G.μ.real (hit P G hG a v H bar) < G.μ.real (hit P G hG b v H bar) := by
  let : IsProbabilityMeasure G.μ := G.probability
  let e := Real.exp (-P.rate * (H : ℝ))
  let gap := ((b : ℝ) - a) * e / 2
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr P.rate_pos.le) H.coe_nonneg)
  have hd : 0 < (b : ℝ) - a := sub_pos.mpr hab
  have hgap : 0 < gap := by positivity
  have hga : (a : ℝ) < bar - gap := by
    have hm := mul_le_mul_of_nonneg_left he1 hd.le
    dsimp only [gap]
    nlinarith
  let z : ℝ≥0 := ⟨bar - gap, a.coe_nonneg.trans hga.le⟩
  let lo := linearCurve H hH a z
  let hi := lo + decayCurve H P.rate ((b : ℝ) - a)
  have hlo : ∀ t, 0 ≤ lo t := linearCurve_nonnegative H hH a z
  have hhi : ∀ t, 0 ≤ hi t := by
    intro t
    change 0 ≤ lo t + ((b : ℝ) - a) * Real.exp (-P.rate * (t : ℝ))
    exact add_nonneg (hlo t) (mul_nonneg hd.le (Real.exp_pos _).le)
  have hlstart : lo ⟨0, le_rfl, H.coe_nonneg⟩ = a := linearCurve_start H hH a z
  have hhistart : hi ⟨0, le_rfl, H.coe_nonneg⟩ = b := by
    change lo _ + decayCurve H P.rate ((b : ℝ) - a) _ = b
    rw [hlstart, decayCurve_start]
    ring
  have hlmax (t : HorizonTime (H : ℝ)) : lo t ≤ bar - gap := by
    have hr : (t : ℝ) / H ≤ 1 := (div_le_one (show (0 : ℝ) < H from hH)).mpr t.property.2
    have hp := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hga.le)
    change (a : ℝ) + ((bar-gap) - a) * (t : ℝ) / H ≤ bar-gap
    nlinarith [show ((bar-gap) - (a : ℝ)) * (t : ℝ) / H =
      ((bar-gap) - (a : ℝ)) * ((t : ℝ) / H) by ring]
  have hhiend : hi ⟨H, H.coe_nonneg, le_rfl⟩ = bar + gap := by
    change lo _ + decayCurve H P.rate ((b : ℝ) - a) _ = _
    rw [show lo ⟨H, H.coe_nonneg, le_rfl⟩ = (z : ℝ) from linearCurve_end H hH a z]
    change (bar-gap) + ((b : ℝ)-a)*e = bar+gap
    dsimp only [gap]
    ring
  let control := fun t : ℝ≥0 ↦ curveControl H.coe_nonneg P.rate lo t / P.noise
  have hc : Continuous control :=
    ((curveControl_continuous H.coe_nonneg P.rate lo).comp continuous_subtype_val).div_const _
  have hc0 : control 0 = 0 := by simp [control, curveControl_zero]
  have hp := BrownianTube.brownian_translatedTube (G.isBrownian (.inr (.inl 0)))
    control hc hc0 H (div_pos (show 0 < gap/4 by positivity) P.noise_pos)
  have hdiff : 0 < G.μ (hit P G hG b v H bar \ hit P G hG a v H bar) := by
    apply hp.trans_le (measure_mono_ae ?_)
    filter_upwards [ae_curve_close P G hG a v H lo hlo hlstart (δ := gap/4) (by positivity),
      ae_curve_close P G hG b v H hi hhi hhistart (δ := gap/4) (by positivity)]
      with ω hloa hhia htube
    have hlcontrol : ∀ t ≤ H, |P.noise * G.brownian (.inr (.inl 0)) t ω -
        curveControl H.coe_nonneg P.rate lo t| ≤ gap/4 := by
      intro t ht
      have heq : P.noise * |G.brownian (.inr (.inl 0)) t ω - control t| =
          |P.noise * G.brownian (.inr (.inl 0)) t ω - curveControl H.coe_nonneg P.rate lo t| := by
        rw [← abs_of_pos P.noise_pos, ← abs_mul, abs_of_pos P.noise_pos]
        congr 1
        dsimp only [control]
        field_simp [P.noise_pos.ne']
      have hh := mul_lt_mul_of_pos_left (htube t ht) P.noise_pos
      rw [heq, mul_div_cancel₀ _ P.noise_pos.ne'] at hh
      exact hh.le
    have hhcontrol : ∀ t ≤ H, |P.noise * G.brownian (.inr (.inl 0)) t ω -
        curveControl H.coe_nonneg P.rate hi t| ≤ gap/4 := by
      intro t ht
      rw [show curveControl H.coe_nonneg P.rate hi t =
        curveControl H.coe_nonneg P.rate lo t from
          curveControl_add_decay H P.rate ((b : ℝ)-a) lo ⟨t, t.coe_nonneg, ht⟩]
      exact hlcontrol t ht
    have hla := hloa hlcontrol
    have hha := hhia hhcontrol
    refine ⟨⟨H, ⟨bot_le, le_rfl⟩, ?_⟩, ?_⟩
    · have hh := (abs_le.mp (hha ⟨H, H.coe_nonneg, le_rfl⟩)).1
      rw [hhiend] at hh
      change bar ≤ mindActivity ((global P G hG b v ω).state H) 0
      linarith
    · rintro ⟨t, ht, hh⟩
      have ha1 := (abs_le.mp (hla ⟨t, t.coe_nonneg, ht.2⟩)).2
      have ha2 := hlmax ⟨t, t.coe_nonneg, ht.2⟩
      change mindActivity ((global P G hG a v ω).state t) 0 - lo _ ≤ _ at ha1
      linarith
  have hs := hit_order P G hG hab.le v H bar
  have hm := (hit_measurable P G hG b v H bar).diff (hit_measurable P G hG a v H bar)
  have heq : hit P G hG a v H bar ∪ (hit P G hG b v H bar \ hit P G hG a v H bar)
      =ᵐ[G.μ] hit P G hG b v H bar := by
    filter_upwards [hs] with ω hω
    exact propext (by simp only [mem_union, mem_sdiff]; tauto)
  have hadd := measureReal_union (μ := G.μ) (disjoint_sdiff_right) hm
    (s₁ := hit P G hG a v H bar) (s₂ := hit P G hG b v H bar \ hit P G hG a v H bar)
  rw [measureReal_congr heq] at hadd
  have hdreal : 0 < G.μ.real (hit P G hG b v H bar \ hit P G hG a v H bar) := by
    exact ENNReal.toReal_pos hdiff.ne' (measure_ne_top _ _)
  linarith

end
end MindFormal.A695LearningValue.ReturnStart
