import MindFormal.Tools.A695LearningValue.StartOU
import MindFormal.Tools.A641Awareness.ScalarScale
set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ReflectedOU
open scoped NNReal ENNReal
variable {Ω : Type*} {W : ℝ≥0 → Ω → ℝ}

def startEndpoint (ν : ℝ≥0) (G a : ℝ) (hc : ∀ ω, Continuous (fun t ↦ W t ω))
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  scalarOU t.coe_nonneg ν 0 a (loadedPath G hc t ω) ⟨t,t.coe_nonneg,le_rfl⟩

theorem startEndpoint_time_change {ν : ℝ≥0} (hν : 0 < ν) {G : ℝ} (hG : 0 < G)
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (t : ℝ≥0) (a : ℝ) (ha : 0 ≤ a) (ω : Ω) :
    startEndpoint ν G a hc t ω = Real.exp (-(ν : ℝ)*t) *
      brownianStartEndpoint
        (fun ω ↦ clockBrownian_continuous (show (0 : ℝ) < ν from hν) hG (hc ω))
        a (clockNN (show (0 : ℝ) < ν from hν) G t) ω := by
  let hn : (0 : ℝ) < ν := hν
  let T := clockNN hn G t
  let c : HorizonTime (t : ℝ) → HorizonTime (T : ℝ) := fun s ↦
    ⟨clockNN hn G ⟨s,s.2.1⟩,(clockNN hn G ⟨s,s.2.1⟩).coe_nonneg,
      (clockNN_strictMono hn hG).monotone s.2.2⟩
  have hc' : Function.Surjective c := by
    intro s
    let r := inverseClock hn hG ⟨s,s.2.1⟩
    have hr : r ≤ t := by
      apply (clockNN_strictMono hn hG).le_iff_le.mp
      rw [show clockNN hn G r = ⟨s,s.2.1⟩ from clock_inverse hn hG _]
      exact s.2.2
    refine ⟨⟨r,r.coe_nonneg,hr⟩,?_⟩
    apply Subtype.ext
    exact congrArg NNReal.toReal (clock_inverse hn hG ⟨s,s.2.1⟩)
  let g := ContinuousMap.const (HorizonTime (T : ℝ)) a + BrownianReversal.samplePath
    (fun ω ↦ clockBrownian_continuous hn hG (hc ω)) T ω
  have he := reflection_endpoint_comp t.coe_nonneg T.coe_nonneg
    (ContinuousMap.const (HorizonTime (t : ℝ)) a + lift t.coe_nonneg ν (loadedPath G hc t ω)) g c hc'
    (by apply Subtype.ext; rfl) (fun s ↦ by
      change a + lift t.coe_nonneg ν (loadedPath G hc t ω) s =
        a + clockBrownian hn hG W (clockNN hn G ⟨s,s.2.1⟩) ω
      rw [lift_loadedPath, integralProcess_clock])
  unfold startEndpoint
  rw [start_scalarOU_eq_reflected_lift t.coe_nonneg ν a ha _ (loadedPath_zero G hc t ω)]
  change Real.exp (-(ν : ℝ)*t) * _ = _
  rw [he]
  rfl

variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Unit → ℝ≥0 → Ω → ℝ}

theorem integralProcess_measurable (ν G : ℝ)
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (hm : ∀ t, Measurable (W t)) (t : ℝ≥0) :
    Measurable (integralProcess ν G W t) := by
  have hj := measurable_uncurry_of_continuous_of_measurable hc hm
  have hi : Measurable (fun p : ℝ × Ω ↦ ν*Real.exp (ν*p.1)*
      (G*(W p.1.toNNReal p.2-W 0 p.2))) := by
    exact ((by fun_prop : Measurable (fun p : ℝ × Ω ↦ ν*Real.exp (ν*p.1))).mul
      (((hj.comp ((measurable_fst.real_toNNReal).prodMk measurable_snd)).sub
        ((hm 0).comp measurable_snd)).const_mul G))
  have hh := hi.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc (0:ℝ) t))
  change Measurable (fun ω ↦ Real.exp (ν*t)*(G*(W t ω-W 0 ω)) - _)
  exact ((((hm t).sub (hm 0)).const_mul G).const_mul _).sub (by
    simpa only [intervalIntegral.integral_of_le t.coe_nonneg] using hh.measurable)

/-- Exact two-tail formula for the original zero-target reflected equation,
with an arbitrary nonnegative entering activity. -/
theorem startEndpoint_tail (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) {G : ℝ} (hG : 0 < G)
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (hm : ∀ t, Measurable (W t))
    (he : ∀ᵐ ω ∂μ, ∀ t, W t ω = B () t ω)
    {t : ℝ≥0} (ht : 0 < t) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    μ.real {ω | b ≤ startEndpoint ν G a hc t ω} =
      (gaussianReal 0 (chi ν G t ^2).toNNReal).real (Ici (b-a*Real.exp (-(ν : ℝ)*t))) +
      (gaussianReal 0 (chi ν G t ^2).toNNReal).real (Ici (b+a*Real.exp (-(ν : ℝ)*t))) := by
  let hn : (0:ℝ) < ν := hν
  let T := clockNN hn G t
  let d := Real.exp (-(ν : ℝ)*t)
  have hd : 0 < d := Real.exp_pos _
  have hT : T ≠ 0 := ne_of_gt (clock_pos hn hG (show (0:ℝ) < t from ht))
  have hmC (s : ℝ≥0) : Measurable (clockBrownian hn hG W s) :=
    integralProcess_measurable ν G hc hm _
  have hev : {ω | b ≤ startEndpoint ν G a hc t ω} =
      {ω | b/d ≤ brownianStartEndpoint
        (fun ω ↦ clockBrownian_continuous hn hG (hc ω)) a T ω} := by
    ext ω
    change b ≤ startEndpoint ν G a hc t ω ↔ _
    rw [startEndpoint_time_change hν hG hc t a ha ω]
    change b ≤ d*_ ↔ b/d ≤ _
    simpa only [mul_comm] using
      (div_le_iff₀ hd : b/d ≤ brownianStartEndpoint
        (fun ω ↦ clockBrownian_continuous hn hG (hc ω)) a T ω ↔ _).symm
  rw [hev,brownianStartEndpoint_tail (clockBrownian_version hB hn hG hc he) _ hmC
    ha (div_nonneg hb hd.le) hT]
  have hs (z : ℝ) :
      (gaussianReal 0 (chi ν G t ^2).toNNReal).real (Ici z) =
      (gaussianReal 0 T).real (Ici (z/d)) := by
    rw [← gaussian_clock_scale hν G t,
      map_measureReal_apply (f := fun x : ℝ ↦ d*x) (by fun_prop) measurableSet_Ici]
    congr 1
    ext x
    change z ≤ d*x ↔ z/d ≤ x
    simpa only [mul_comm] using (div_le_iff₀ hd).symm
  rw [hs,hs]
  rw [show (b-a*Real.exp (-(ν : ℝ)*t))/d = b/d-a by
    change (b-a*d)/d = _
    field_simp,
    show (b+a*Real.exp (-(ν : ℝ)*t))/d = b/d+a by
    change (b+a*d)/d = _
    field_simp]

/-- Upper standard normal tail, with the source's normalization. -/
def upperNormal (z : ℝ) : ℝ := (gaussianReal 0 1).real (Ici z)

theorem gaussian_scaled_tail {c : ℝ} (hc : 0 < c) (z : ℝ) :
    (gaussianReal 0 (c^2).toNNReal).real (Ici z) = upperNormal (z/c) := by
  have hm : (gaussianReal 0 1).map (fun x ↦ c*x) = gaussianReal 0 (c^2).toNNReal := by
    rw [gaussianReal_map_const_mul,mul_zero]
    congr 1
    apply NNReal.coe_injective
    simp only [NNReal.coe_mk,mul_one]
    rw [Real.coe_toNNReal _ (sq_nonneg c)]
  rw [← hm,map_measureReal_apply (f := fun x : ℝ ↦ c*x) (by fun_prop) measurableSet_Ici]
  congr 1
  ext x
  change z ≤ c*x ↔ z/c ≤ x
  simpa only [mul_comm] using (div_le_iff₀ hc).symm

def sw12Floor (ν G H a b : ℝ) : ℝ :=
  upperNormal ((b-a*Real.exp (-ν*H))/chi ν G H) +
    upperNormal ((b+a*Real.exp (-ν*H))/chi ν G H)

theorem startEndpoint_sw12 (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) {G : ℝ} (hG : 0 < G)
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (hm : ∀ t, Measurable (W t))
    (he : ∀ᵐ ω ∂μ, ∀ t, W t ω = B () t ω)
    {t : ℝ≥0} (ht : 0 < t) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    μ.real {ω | b ≤ startEndpoint ν G a hc t ω} = sw12Floor ν G t a b := by
  rw [startEndpoint_tail hB hν hG hc hm he ht ha hb]
  unfold sw12Floor
  exact congrArg₂ (· + ·)
    (gaussian_scaled_tail (chi_pos (show (0:ℝ)<ν from hν) hG ht) _)
    (gaussian_scaled_tail (chi_pos (show (0:ℝ)<ν from hν) hG ht) _)

/-- The floor is minimized at zero entering activity and remains strictly
positive. This follows from coupling order, without a future-path condition. -/
theorem sw12Floor_minimum (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) {G : ℝ} (hG : 0 < G)
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (hm : ∀ t, Measurable (W t))
    (he : ∀ᵐ ω ∂μ, ∀ t, W t ω = B () t ω)
    {t : ℝ≥0} (ht : 0 < t) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    0 < sw12Floor ν G t 0 b ∧ sw12Floor ν G t 0 b ≤ sw12Floor ν G t a b := by
  have hzero := startEndpoint_sw12 hB hν hG hc hm he ht (a:=0) le_rfl hb.le
  have hstart := startEndpoint_sw12 hB hν hG hc hm he ht ha hb.le
  constructor
  · rw [← hzero]
    exact (endpoint_consequences hB hν hG hc hm he ht hb).2.2.2.1
  · rw [← hzero,← hstart]
    apply measureReal_mono (μ := μ)
    intro ω hω
    exact hω.trans (A641Awareness.scalarOU_start_mono t.coe_nonneg ν le_rfl ha
      (loadedPath G hc t ω) ⟨t,t.coe_nonneg,le_rfl⟩)

end
end MindFormal.A695LearningValue
