import MindFormal.Example.SymmetricZeroTarget.Driver
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.SymmetricZeroTarget
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

theorem activity_zero (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (i : Fin 2) (ω : Ω) :
    activityAt P G hG i 0 ω = 0 := by
  unfold activityAt
  change mindActivity ((global P G hG ω).state 0) i = 0
  rw [global_start]
  rfl

theorem activity_nonnegative (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (i : Fin 2) (t : ℝ≥0) (ω : Ω) :
    0 ≤ activityAt P G hG i t ω := ((global P G hG ω).realPath t).property.1 i

theorem zero_level (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (i : Fin 2) (t : ℝ≥0) :
    G.μ.real {ω | 0 ≤ activityAt P G hG i t ω} = 1 := by
  let := G.probability
  have he : {ω | 0 ≤ activityAt P G hG i t ω} = univ := by
    ext ω
    simp only [mem_ofPred_eq,mem_univ,iff_true]
    exact activity_nonnegative P G hG i t ω
  rw [he,probReal_univ]

theorem zero_time_tail (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (i : Fin 2) {b : ℝ} (hb : 0 < b) :
    G.μ.real {ω | b ≤ activityAt P G hG i 0 ω} = 0 := by
  simp only [activity_zero,not_le.mpr hb,Set.ofPred_false,measureReal_empty]

theorem positive_mean (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (i : Fin 2) {t : ℝ≥0} (ht : 0 < t) :
    Integrable (activityAt P G hG i t) G.μ ∧
    (∫ ω, activityAt P G hG i t ω ∂G.μ) =
      ReflectedOU.chi P.activity.ν P.G t*Real.sqrt (2/Real.pi) ∧
    referenceActivity P.activity.ν 0 0 t = 0 ∧
    referenceActivity P.activity.ν 0 0 t < ∫ ω, activityAt P G hG i t ω ∂G.μ := by
  have hl := activity_hasLaw P G hG i ht
  have hc := ReflectedOU.chi_pos P.activity.ν_pos P.G_pos (show (0:ℝ)<t from ht)
  refine ⟨hl.integrable (ReflectedOU.halfNormal_integrable hc.le),
    hl.integral_eq.trans (ReflectedOU.halfNormal_mean hc.le),by simp [referenceActivity],?_⟩
  rw [hl.integral_eq,ReflectedOU.halfNormal_mean hc.le]
  simp only [referenceActivity,sub_self,zero_mul,add_zero]
  exact mul_pos hc (Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos))

/-- The threshold event is the hit event of the actual continuous activity;
the native scalar search attains the same event, including contact at t. -/
theorem native_hit_iff (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (i : Fin 2) (t : ℝ≥0) (b : ℝ) (ω : Ω) :
    scalarHit b (actualScalarPath (data P G hG).toPhysicalNoiseData t i ω) ↔
      (scalarNativeSearch t.coe_nonneg b
        (actualScalarPath (data P G hG).toPhysicalNoiseData t i ω)).event ≠ none := by
  let x := actualScalarPath (data P G hG).toPhysicalNoiseData t i ω
  let S := scalarNativeSearch t.coe_nonneg b x
  constructor
  · rintro ⟨s,hs⟩ hn
    have hh := S.deferred hn s s.2 0
    change x.IccExtend t.coe_nonneg s-b < 0 at hh
    have hv : x.IccExtend t.coe_nonneg s = x s := Set.IccExtend_val t.coe_nonneg x s
    rw [hv] at hh
    linarith
  · intro hn
    cases he : S.event with
    | none => exact False.elim (hn he)
    | some p =>
      have hp := S.attained p.1 p.2 he
      refine ⟨⟨p.1,hp.1,hp.2.1⟩,?_⟩
      have hv := Set.IccExtend_val t.coe_nonneg x ⟨p.1,hp.1,hp.2.1⟩
      have hq : b ≤ x.IccExtend t.coe_nonneg p.1 := sub_nonneg.mp hp.2.2
      exact hv ▸ hq

theorem endpoint_outcomes (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (i : Fin 2) {t : ℝ≥0} (ht : 0 < t)
    {b : ℝ} (hb : 0 < b) :
    G.μ.real {ω | b ≤ activityAt P G hG i t ω} =
      ReflectedOU.erfc (b/(Real.sqrt 2*ReflectedOU.chi P.activity.ν P.G t)) ∧
    0 < G.μ.real {ω | b ≤ activityAt P G hG i t ω} ∧
    0 < G.μ.real {ω | activityAt P G hG i t ω < b} ∧
    (b ≤ ReflectedOU.chi P.activity.ν P.G t →
      ReflectedOU.erfc (1/Real.sqrt 2) ≤ G.μ.real {ω | b ≤ activityAt P G hG i t ω} ∧
      ReflectedOU.erfc (1/Real.sqrt 2) ≤ G.μ.real {ω | scalarHit b
        (actualScalarPath (data P G hG).toPhysicalNoiseData t i ω)}) := by
  let := G.probability
  have hc := ReflectedOU.chi_pos P.activity.ν_pos P.G_pos (show (0:ℝ)<t from ht)
  have hl := activity_hasLaw P G hG i ht
  have hh := ReflectedOU.law_consequences hc hb hl
  refine ⟨hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2,fun hbt ↦ ?_⟩
  have hbnd : ReflectedOU.erfc (1/Real.sqrt 2) ≤
      G.μ.real {ω | b ≤ activityAt P G hG i t ω} := by
    rw [hl.measureReal_eq measurableSet_Ici]
    exact ReflectedOU.tail_lower hc hb hbt
  refine ⟨hbnd,hbnd.trans ?_⟩
  exact measureReal_mono (fun ω hω ↦ ⟨⟨t,t.coe_nonneg,le_rfl⟩,hω⟩)

/-- A fixed positive level has a uniformly positive eventual upper tail.
Thus the endpoint distributions fail to concentrate on the zero reference. -/
theorem nonconcentration (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (i : Fin 2) :
    ∃ b : ℝ, 0 < b ∧
      (∀ᶠ t : ℝ in atTop, ReflectedOU.erfc (1/Real.sqrt 2) ≤
        G.μ.real {ω | b ≤ activityAt P G hG i t.toNNReal ω}) ∧
      ¬ Tendsto (fun t : ℝ ↦ G.μ.real {ω | b ≤ activityAt P G hG i t.toNNReal ω})
        atTop (𝓝 0) := by
  let L := P.G/Real.sqrt (2*P.activity.ν)
  have hL : 0 < L := div_pos P.G_pos
    (Real.sqrt_pos.mpr (mul_pos (by norm_num) P.activity.ν_pos))
  have he : ∀ᶠ t : ℝ in atTop, L/2 < ReflectedOU.chi P.activity.ν P.G t :=
    (ReflectedOU.chi_tendsto P.activity.ν_pos).eventually
      (lt_mem_nhds (show L/2 < L by linarith))
  have hb : 0 < L/2 := by positivity
  have ht : ∀ᶠ t : ℝ in atTop, ReflectedOU.erfc (1/Real.sqrt 2) ≤
      G.μ.real {ω | L/2 ≤ activityAt P G hG i t.toNNReal ω} := by
    filter_upwards [he,eventually_gt_atTop (0:ℝ)] with t hχ ht
    have htn : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
    have hχ' : L/2 ≤ ReflectedOU.chi P.activity.ν P.G t.toNNReal := by
      rw [Real.coe_toNNReal t ht.le]
      exact hχ.le
    exact ((endpoint_outcomes P G hG i htn hb).2.2.2 hχ').1
  refine ⟨L/2,hb,ht,fun hz ↦ ?_⟩
  exact (not_le_of_gt (ReflectedOU.erfc_pos _)) (ge_of_tendsto hz ht)

end
end MindFormal.SymmetricZeroTarget
