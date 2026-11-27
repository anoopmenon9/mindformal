import MindFormal.Example.A641Awareness.ZeroTargets
import MindFormal.Tools.A641Awareness.ScalarSupport
import MindFormal.Tools.BrownianTubeSupport

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness.ZeroTargets
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]

theorem ae_curve_close (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (x₀ : ℝ≥0) (v : Fin 2 → ℝ) (H : ℝ≥0)
    (x : C(HorizonTime (H:ℝ),ℝ)) (hx : ∀ s,0≤x s)
    (hstart : x ⟨0,le_rfl,H.coe_nonneg⟩=x₀) {δ : ℝ} (hδ : 0≤δ) :
    ∀ᵐ ω ∂G.μ,
      (∀ t≤H,|P.noise*G.brownian (.inr (.inl 0)) t ω-
        curveControl H.coe_nonneg P.rate x t|≤δ) →
      ∀ t : HorizonTime (H:ℝ),
        |mindActivity ((global P G hG x₀ v ω).state t) 0-x t|≤2*δ := by
  filter_upwards [ae_fields P G hG x₀ v,
    (G.isBrownian (.inr (.inl 0))).eval_zero_ae_eq_zero] with ω hω hzero hpath t
  let S := (data P G hG x₀ v).toPhysicalNoiseData
  let w := actualScalarDriver S H 0 ω
  have hw (s : HorizonTime (H:ℝ)) :
      w s=P.noise*G.brownian (.inr (.inl 0)) ⟨s,s.property.1⟩ ω := by
    change (global P G hG x₀ v ω).driver ⟨s,s.property.1⟩ (.inr (.inl 0))=_
    rw [hω.1,driver_activity]
  have hw0 : w ⟨0,le_rfl,H.coe_nonneg⟩=0 := by
    rw [hw]
    change P.noise*G.brownian (.inr (.inl 0)) 0 ω=0
    rw [hzero,mul_zero]
  have he := scalar_curve_close H.coe_nonneg ⟨P.rate,P.rate_pos.le⟩ x w hx hδ
    (fun s ↦ by
      rw [hw0,sub_zero,hw]
      exact hpath ⟨s,s.property.1⟩ s.property.2) t
  have hs := congrArg (fun f : C(HorizonTime (H:ℝ),ℝ) ↦ f t)
    (scalar_identity P G hG x₀ v ω H 0)
  rw [hstart] at he
  change |scalarOU H.coe_nonneg ⟨P.rate,P.rate_pos.le⟩ 0 (x₀:ℝ) w t-x t|≤2*δ at he
  change |actualScalarPath S H 0 ω t-x t|≤2*δ
  rw [hs]
  exact he

/-- Every nonnegative continuous curve from the actual start is uniformly
approximated with positive probability by the internally constructed native
activity. The Brownian control has positive tube mass; the native equation
and physical regulator transfer it without any supplied success event. -/
theorem curve_positive_mass (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (x₀ : ℝ≥0) (v : Fin 2 → ℝ) (H : ℝ≥0)
    (x : C(HorizonTime (H:ℝ),ℝ)) (hx : ∀ s,0≤x s)
    (hstart : x ⟨0,le_rfl,H.coe_nonneg⟩=x₀) {δ : ℝ} (hδ : 0<δ) :
    0<G.μ {ω | ∀ t : HorizonTime (H:ℝ),
      |mindActivity ((global P G hG x₀ v ω).state t) 0-x t|≤2*δ} := by
  let y : ℝ≥0 → ℝ := fun t ↦ curveControl H.coe_nonneg P.rate x t/P.noise
  have hy : Continuous y :=
    ((curveControl_continuous H.coe_nonneg P.rate x).comp continuous_subtype_val).div_const _
  have hy0 : y 0=0 := by simp [y,curveControl_zero]
  have hp := BrownianTube.brownian_translatedTube (G.isBrownian (.inr (.inl 0)))
    y hy hy0 H (div_pos hδ P.noise_pos)
  apply hp.trans_le (measure_mono_ae ?_)
  filter_upwards [ae_curve_close P G hG x₀ v H x hx hstart hδ.le] with ω hω htube
  apply hω
  intro t ht
  have hh := htube t ht
  change |G.brownian (.inr (.inl 0)) t ω-
    curveControl H.coe_nonneg P.rate x t/P.noise|<δ/P.noise at hh
  have he : P.noise*|G.brownian (.inr (.inl 0)) t ω-
      curveControl H.coe_nonneg P.rate x t/P.noise|=
      |P.noise*G.brownian (.inr (.inl 0)) t ω-curveControl H.coe_nonneg P.rate x t| := by
    calc
      _=|P.noise*(G.brownian (.inr (.inl 0)) t ω-
        curveControl H.coe_nonneg P.rate x t/P.noise)| := by
          rw [abs_mul,abs_of_pos P.noise_pos]
      _=_ := by
        congr 1
        rw [mul_sub,mul_div_cancel₀ _ P.noise_pos.ne']
  have hm := mul_lt_mul_of_pos_left hh P.noise_pos
  rw [he,mul_div_cancel₀ _ P.noise_pos.ne'] at hm
  exact hm.le

def linearCurve (H : ℝ≥0) (_hH : 0<H) (x z : ℝ≥0) : C(HorizonTime (H:ℝ),ℝ) :=
  ⟨fun t ↦ (x:ℝ)+((z:ℝ)-x)*(t:ℝ)/H,by fun_prop⟩

theorem linearCurve_nonnegative (H : ℝ≥0) (hH : 0<H) (x z : ℝ≥0)
    (t : HorizonTime (H:ℝ)) : 0≤linearCurve H hH x z t := by
  have hHr : (0:ℝ)<H := hH
  have hratio : 0≤(t:ℝ)/(H:ℝ) ∧ (t:ℝ)/(H:ℝ)≤1 :=
    ⟨div_nonneg t.property.1 H.coe_nonneg,(div_le_one hHr).mpr t.property.2⟩
  change 0≤(x:ℝ)+((z:ℝ)-x)*(t:ℝ)/H
  have hh := add_nonneg (mul_nonneg x.coe_nonneg (sub_nonneg.mpr hratio.2))
    (mul_nonneg z.coe_nonneg hratio.1)
  convert hh using 1
  ring

theorem linearCurve_start (H : ℝ≥0) (hH : 0<H) (x z : ℝ≥0) :
    linearCurve H hH x z ⟨0,le_rfl,H.coe_nonneg⟩=x := by simp [linearCurve]

theorem linearCurve_end (H : ℝ≥0) (hH : 0<H) (x z : ℝ≥0) :
    linearCurve H hH x z ⟨H,H.coe_nonneg,le_rfl⟩=z := by
  dsimp [linearCurve]
  field_simp
  ring

theorem endpoint_both_positive (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (x₀ : ℝ≥0) (v : Fin 2 → ℝ)
    (H : ℝ≥0) (hH : 0<H) {bar : ℝ} (hbar : 0<bar) :
    0<G.μ {ω | bar ≤ mindActivity ((global P G hG x₀ v ω).state H) 0} ∧
    0<G.μ {ω | mindActivity ((global P G hG x₀ v ω).state H) 0<bar} := by
  constructor
  · have hp := curve_positive_mass P G hG x₀ v H
      (linearCurve H hH x₀ ⟨2*bar,by positivity⟩)
      (linearCurve_nonnegative H hH x₀ _) (linearCurve_start H hH x₀ _)
      (δ:=bar/4) (by positivity)
    apply hp.trans_le (measure_mono ?_)
    intro ω hω
    have ht := hω ⟨H,H.coe_nonneg,le_rfl⟩
    rw [linearCurve_end] at ht
    change bar ≤ mindActivity ((global P G hG x₀ v ω).state H) 0
    have hh := (abs_le.mp ht).1
    change -(2*(bar/4)) ≤ mindActivity ((global P G hG x₀ v ω).state H) 0-2*bar at hh
    linarith
  · have hp := curve_positive_mass P G hG x₀ v H (linearCurve H hH x₀ 0)
      (linearCurve_nonnegative H hH x₀ _) (linearCurve_start H hH x₀ _)
      (δ:=bar/4) (by positivity)
    apply hp.trans_le (measure_mono ?_)
    intro ω hω
    have ht := hω ⟨H,H.coe_nonneg,le_rfl⟩
    rw [linearCurve_end] at ht
    have hh := (abs_le.mp ht).2
    change mindActivity ((global P G hG x₀ v ω).state H) 0<bar
    norm_num only [NNReal.coe_zero,sub_zero] at hh
    linarith

end
end MindFormal.A641Awareness.ZeroTargets
