import MindFormal.Example.A699Shared.SupportConstruction
import MindFormal.Tools.BrownianLinearTube
import MindFormal.Tools.A595Carried.SmallNoise
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.SameSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

theorem path_zero (joint : Bool) (e : Scale) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) (H : ℝ≥0) (i : Fin 2) :
    path joint e G hG H i ω ⟨0, le_rfl, H.coe_nonneg⟩ = 0 := by
  change mindActivity ((global joint e G hG ω).state 0) i = 0
  rw [global_start]
  rfl

theorem driver_zero (joint : Bool) (e : Scale) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) (H : ℝ≥0) (i : Fin 2) :
    actualScalarDriver (data joint e G hG).toPhysicalNoiseData H i ω
      ⟨0, le_rfl, H.coe_nonneg⟩ = 0 :=
  congrFun (global joint e G hG ω).driver_zero (.inr (.inl i))

theorem driver_original (joint : Bool) (e : Scale) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ H : ℝ≥0, ∀ i : Fin 2, ∀ t : HorizonTime (H : ℝ),
      actualScalarDriver (data joint e G hG).toPhysicalNoiseData H i ω t =
        e.val * G.brownian (source joint (.inr (.inl i))) ⟨t, t.property.1⟩ ω := by
  filter_upwards [ae_fields joint e G hG] with ω hω H i t
  change (global joint e G hG ω).driver ⟨t, t.property.1⟩ (.inr (.inl i)) = _
  rw [hω.1, loading_formula]

theorem path_short_bound (joint : Bool) (e : Scale) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) (H : ℝ≥0) (i : Fin 2)
    {b : ℝ} (hb : 0 ≤ b)
    (hw : ∀ t : HorizonTime (H : ℝ),
      |actualScalarDriver (data joint e G hG).toPhysicalNoiseData H i ω t| ≤ b)
    (t : HorizonTime (H : ℝ)) : path joint e G hG H i ω t ≤ (t : ℝ) + 2 * b := by
  have h := scalar_short_upper H.coe_nonneg 1 (path joint e G hG H i ω)
    (actualScalarDriver (data joint e G hG).toPhysicalNoiseData H i ω)
    (((global joint e G hG ω).toFinite H).scalarTarget
      ((global joint e G hG ω).toFinite H).coupledHistory i)
    (by simpa only [NNReal.coe_one, one_mul] using scalar_equation joint e G hG ω H i)
    (path_zero joint e G hG ω H i) hb
    (fun s ↦ (target_bounds joint e G hG ω H i s).2)
    (by intro s; rw [driver_zero, sub_zero]; exact hw s) t
  simpa only [NNReal.coe_one, one_mul] using h

theorem path_upcross (joint : Bool) (e : Scale) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) (H : ℝ≥0) (i : Fin 2)
    (hw : bar * (1 + (H : ℝ)) <
      actualScalarDriver (data joint e G hG).toPhysicalNoiseData H i ω
        ⟨H, H.coe_nonneg, le_rfl⟩) : ω ∈ arrival joint e G hG H i := by
  obtain ⟨t, _, ht⟩ := upcross_between H.coe_nonneg 1 bar
    (path joint e G hG H i ω)
    (actualScalarDriver (data joint e G hG).toPhysicalNoiseData H i ω)
    (((global joint e G hG ω).toFinite H).scalarTarget
      ((global joint e G hG ω).toFinite H).coupledHistory i)
    (by simpa only [NNReal.coe_one, one_mul] using scalar_equation joint e G hG ω H i)
    ⟨0, le_rfl, H.coe_nonneg⟩ ⟨H, H.coe_nonneg, le_rfl⟩ H.coe_nonneg
    (fun s _ ↦ (target_bounds joint e G hG ω H i s).1)
    (by simpa only [NNReal.coe_one, one_mul, sub_zero, driver_zero] using hw)
  exact ⟨t, ht.le⟩

/-- Every strictly positive loading gives positive actual arrival probability
on every positive window, despite all continuing writers and focus clocks. -/
theorem arrival_positive (joint : Bool) (e : Scale) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) {H : ℝ≥0} (hH : 0 < H) (i : Fin 2) :
    0 < G.μ.real (arrival joint e G hG H i) := by
  let := G.probability
  let j := source joint (.inr (.inl i))
  let a := bar * (1 + (H : ℝ)) / e.val
  have hm : Measurable (G.brownian j H) :=
    (G.adapted j H).measurable.mono (G.filtration.le H) le_rfl
  have hp : 0 < G.μ {ω | a < G.brownian j H ω} := by
    have h := BrownianTube.gaussian_Ioo_pos hH (show a < a + 1 by linarith)
    rw [← (G.isBrownian j).toIsPreBrownianReal.hasLaw_eval H |>.map_eq,
      Measure.map_apply hm measurableSet_Ioo] at h
    exact h.trans_le (measure_mono (fun _ hh ↦ hh.1))
  have hs : {ω | a < G.brownian j H ω} ≤ᵐ[G.μ] arrival joint e G hG H i := by
    filter_upwards [driver_original joint e G hG] with ω hw hh
    apply path_upcross joint e G hG ω H i
    rw [hw]
    exact (div_lt_iff₀ e.property).mp hh |>.trans_eq (mul_comm _ _)
  exact (ENNReal.toReal_pos (hp.trans_le (measure_mono_ae hs)).ne'
    (measure_ne_top _ _))

/-- A quantitative upper bound for short-window actual arrival. It is
uniform over the continuing full target, rather than a frozen-learning
approximation. -/
theorem arrival_upper (joint : Bool) (e : Scale) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) {H : ℝ≥0} (hH : 0 < H) (i : Fin 2)
    {b : ℝ} (hb : 0 < b) (hsmall : (H : ℝ) + 2 * b < bar) :
    G.μ.real (arrival joint e G hG H i) ≤
      2 * Real.exp (-(b ^ 2 / (2 * e.val ^ 2 * H))) := by
  let := G.probability
  let j := source joint (.inr (.inl i))
  have hs : arrival joint e G hG H i ≤ᵐ[G.μ]
      {ω | ∃ t ≤ H, b / e.val ≤ |G.brownian j t ω|} := by
    filter_upwards [driver_original joint e G hG] with ω hw harr
    by_contra hn
    have hn' : ∀ t ≤ H, |G.brownian j t ω| < b / e.val := by simpa using hn
    obtain ⟨t, ht⟩ := harr
    have hu := path_short_bound joint e G hG ω H i hb.le (fun s ↦ ?_) t
    · linarith [t.property.2]
    · rw [hw, abs_mul, abs_of_pos e.property]
      have hh := (lt_div_iff₀ e.property).mp (hn' ⟨s, s.property.1⟩ s.property.2)
      nlinarith
  have hm := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hs)
  have hu := brownian_continuous_absolute (G.isBrownian j) H hH (b / e.val)
    (div_pos hb e.property)
  apply hm.trans
  convert hu using 1
  · rfl
  · congr 2
    field_simp

/-- The first same-support counterexample: two strictly positive innovation
scales have different actual arrival chances, while all primitive drift,
prepared-state, feature/input and incoming-link data are exactly shared. -/
theorem two_scales (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (i : Fin 2) :
    ∃ e : Scale, G.μ.real (arrival false e G hG deadline i) <
      G.μ.real (arrival false unitScale G hG deadline i) := by
  have hH : 0 < deadline := by norm_num [deadline]
  have hp := arrival_positive false unitScale G hG hH i
  obtain ⟨e, he, hprice⟩ := A595Carried.exists_positive_noise
    (K := 2) (b := radius) (H := deadline) (by norm_num)
    (by norm_num [radius]) (by exact_mod_cast hH) hp
  exact ⟨⟨e, he⟩, (arrival_upper false ⟨e, he⟩ G hG hH i
    (by norm_num [radius]) (by norm_num [deadline, radius, bar])).trans_lt hprice⟩

end
end MindFormal.A699Shared.SameSupport
