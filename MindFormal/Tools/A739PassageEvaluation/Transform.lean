import MindFormal.Tools.A739PassageEvaluation.StartLaw
import MindFormal.Tools.A739PassageEvaluation.HeldBracket
import MindFormal.Tools.A735HeldSurvival.Canonical
import MindFormal.Tools.A735HeldSurvival.ChangePath
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! G10, SE6 for the comparison: the passage probability of the compact
comparison is the distribution function of the global hit, so its complement has
the transform `(1 - 𝒰_ϑ(x0)/𝒰_ϑ(α))/ϑ`; and `𝒰_ϑ` is positive and strictly
increasing on `[0, ∞)`, read from the same law on Wiener's ground. -/

namespace MindFormal.A739PassageEvaluation
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open MindFormal.DeterministicBrownianShift MindFormal.DeterministicBrownianShift.Joint
open MindFormal.A699Shared MindFormal.A735HeldSurvival MindFormal.ReflectedOU
open scoped NNReal ENNReal Topology

/-- SE6's entire function is positive and strictly increasing on `[0, ∞)`, for
every rate `ν ≥ 0`, real target `T`, nonzero loading `ς` and positive Laplace
parameter `ϑ`: from `0 ≤ x < y`, `E[e^{-ϑτ}] = 𝒰_ϑ(x)/𝒰_ϑ(y)` lies strictly between
zero and one. -/
theorem passageU_pos_strictMonoOn (ν : ℝ≥0) (T : ℝ) {ς ϑ : ℝ} (hς : ς ≠ 0) (hϑ : 0 < ϑ) :
    (∀ x, 0 ≤ x → 0 < passageU ν T ς ϑ x) ∧ StrictMonoOn (passageU ν T ς ϑ) (Ici 0) := by
  have key : ∀ x y : ℝ, 0 ≤ x → x < y →
      0 < passageU ν T ς ϑ x ∧ passageU ν T ς ϑ x < passageU ν T ς ϑ y := by
    intro x y hx hxy
    have hy : 0 < y := lt_of_le_of_lt hx hxy
    let μ := (gaussianLimit : Measure (ℝ≥0 → ℝ))
    have hB := canon_ground
    have hc := canonSource_continuous
    have hU1 : 1 ≤ passageU ν T ς ϑ y := ((held_passage_law hB hc ν T hς hy).2 ϑ hϑ).1
    obtain ⟨hnull, hlaw⟩ := start_passage_law hB hc ν T hx hxy.le hς hy
    have hE := hlaw ϑ hϑ
    set E := ∫ w, Real.exp (-ϑ * startTime ν T x ς canonSource hc y w) ∂μ
    have hint := start_exp_integrable hB hc ν T hx ς y hϑ.le (μ := μ)
    have hEpos : 0 < E := integral_exp_pos hint
    have hElt : E < 1 := by
      have hX0 (w : ℝ≥0 → ℝ) : startGlobal ν T x ς canonSource hc 0 w = x :=
        globalScalar_zero ν T hx _ ((hc w).const_mul ς)
      have hlt : ∀ᵐ w ∂μ, Real.exp (-ϑ * startTime ν T x ς canonSource hc y w) < 1 := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with w hw
        obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (show
          startHit ν T x ς canonSource hc y w ≠ ⊤ from hw)
        have hτ : startTime ν T x ς canonSource hc y w = t := by
          unfold startTime
          rw [← ht]
          rfl
        have hcon := levelHit_contact (startGlobal_continuous hc ν T x hx ς w)
          ((hX0 w).trans_le hxy.le) ht.symm
        have htpos : 0 < (t : ℝ) := by
          rcases (t.coe_nonneg).lt_or_eq with h | h
          · exact h
          · exfalso
            have ht0 : t = 0 := NNReal.coe_eq_zero.mp h.symm
            rw [ht0, hX0] at hcon
            linarith
        rw [hτ]
        calc Real.exp (-ϑ * t) < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith)
          _ = 1 := Real.exp_zero
      have hpos : 0 < ∫ w, (1 - Real.exp (-ϑ * startTime ν T x ς canonSource hc y w)) ∂μ := by
        have hi : Integrable (fun w ↦ 1 - Real.exp (-ϑ * startTime ν T x ς canonSource hc y w))
            μ := (integrable_const 1).sub hint
        refine (integral_pos_iff_support_of_nonneg_ae
          (by filter_upwards [hlt] with w hw; simp only [Pi.zero_apply]; linarith) hi).mpr ?_
        have hsub : {w | startHit ν T x ς canonSource hc y w ≠ ⊤} ⊆
            Function.support fun w ↦ 1 - Real.exp (-ϑ * startTime ν T x ς canonSource hc y w) := by
          intro w hw
          have : Real.exp (-ϑ * startTime ν T x ς canonSource hc y w) < 1 := by
            obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hw
            have hτ : startTime ν T x ς canonSource hc y w = t := by
              unfold startTime
              rw [← ht]
              rfl
            have hcon := levelHit_contact (startGlobal_continuous hc ν T x hx ς w)
              ((hX0 w).trans_le hxy.le) ht.symm
            have htpos : 0 < (t : ℝ) := by
              rcases (t.coe_nonneg).lt_or_eq with h | h
              · exact h
              · exfalso
                have ht0 : t = 0 := NNReal.coe_eq_zero.mp h.symm
                rw [ht0, hX0] at hcon
                linarith
            rw [hτ]
            calc Real.exp (-ϑ * t) < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith)
              _ = 1 := Real.exp_zero
          simp only [Function.mem_support]
          linarith
        have hone : μ {w | startHit ν T x ς canonSource hc y w ≠ ⊤} = 1 := by
          have hm : MeasurableSet {w | startHit ν T x ς canonSource hc y w = ⊤} :=
            startHit_measurable hB hc ν T x hx ς y (measurableSet_singleton ⊤)
          have he : {w | startHit ν T x ς canonSource hc y w ≠ ⊤} =
              {w | startHit ν T x ς canonSource hc y w = ⊤}ᶜ := rfl
          rw [he, measure_compl hm (measure_ne_top _ _), hnull, measure_univ, tsub_zero]
        exact lt_of_lt_of_le (by rw [hone]; exact one_pos) (measure_mono hsub)
      rw [integral_sub (integrable_const 1) hint, integral_const, probReal_univ, one_smul] at hpos
      linarith
    have hUy : 0 < passageU ν T ς ϑ y := by linarith
    rw [hE] at hEpos hElt
    refine ⟨?_, ?_⟩
    · exact (div_pos_iff_of_pos_right hUy).mp hEpos
    · rwa [div_lt_one hUy] at hElt
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ (key x y hx hxy).2⟩
  have h := key x (x + 1) hx (by linarith)
  exact h.1

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Unit → ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- The compact comparison with a held target is the global held path from the
same start and the same source, on every horizon and every sample. -/
theorem sourceComparison_global (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0) (T : ℝ)
    {x0 : ℝ} (hx0 : 0 ≤ x0) (χ : ℝ) (H : ℝ≥0) (ω : Ω) (t : HorizonTime (H : ℝ)) :
    sourceComparison hB H ν (fun _ ↦ T) intervalIntegrable_const x0 χ ω t =
      startGlobal ν T x0 χ (fun _ ↦ continuousSource hB ())
        (fun ω ↦ continuousSource_continuous hB () ω) t.val.toNNReal ω := by
  let w := loadedCompactPath χ H (sourcePaths hB H ω ())
  let X := startGlobal ν T x0 χ (fun _ ↦ continuousSource hB ())
    (fun ω ↦ continuousSource_continuous hB () ω)
  have hXc : Continuous fun s ↦ X s ω :=
    startGlobal_continuous (fun ω ↦ continuousSource_continuous hB () ω) ν T x0 hx0 χ ω
  have h1 : sourceComparison hB H ν (fun _ ↦ T) intervalIntegrable_const x0 χ ω =
      scalarOU H.coe_nonneg ν T x0 w := by
    apply held_scalar_eq H.coe_nonneg ν T hx0 _ w
    · exact movingScalar_dynamics H.coe_nonneg ν (fun _ ↦ T) intervalIntegrable_const hx0 w
    · exact movingScalar_initial H.coe_nonneg ν _ _ hx0 w
  have hx := globalScalar_dynamics ν T hx0 _
    ((continuousSource_continuous hB () ω).const_mul χ) H
  have hshift : ScalarDynamics H.coe_nonneg (restrictScalar H (fun s ↦ X s ω) hXc) w
      (fun r ↦ ν * (T - X r.toNNReal ω)) := by
    apply scalarDynamics_driver_shift hx hx.integrable
    intro t
    simp only [sub_self, intervalIntegral.integral_zero, add_zero]
    change χ * (continuousSource hB () ⟨t, t.property.1⟩ ω - continuousSource hB () 0 ω) -
      χ * (continuousSource hB () 0 ω - continuousSource hB () 0 ω) =
        χ * continuousSource hB () t.val.toNNReal ω -
          χ * continuousSource hB () (0 : ℝ).toNNReal ω
    have ht : (⟨t, t.property.1⟩ : ℝ≥0) = t.val.toNNReal :=
      (Subtype.ext (Real.coe_toNNReal _ t.property.1)).symm
    rw [ht, Real.toNNReal_zero]
    ring
  have h2 : restrictScalar H (fun s ↦ X s ω) hXc = scalarOU H.coe_nonneg ν T x0 w := by
    apply held_scalar_eq H.coe_nonneg ν T hx0 _ w
    · apply hshift.congr_forcing
      intro r hr
      simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem H.coe_nonneg _
        ⟨hr.1.le, hr.2.le⟩]
      rfl
    · change X (0 : ℝ).toNNReal ω = x0
      rw [Real.toNNReal_zero]
      exact globalScalar_zero ν T hx0 _ _
  have h := congrArg (fun f : C(HorizonTime (H : ℝ), ℝ) ↦ f t) (h1.trans h2.symm)
  exact h

omit [IsProbabilityMeasure μ] in
/-- The comparison's passage probability by `H` is the distribution function of
the global first hit at `H`. -/
theorem sourcePassage_eq_hit (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0) (T : ℝ)
    {x0 : ℝ} (hx0 : 0 ≤ x0) (χ : ℝ) (H : ℝ≥0) (α : ℝ) :
    sourcePassage hB H ν (fun _ ↦ T) intervalIntegrable_const x0 χ α =
      μ.real {ω | startHit ν T x0 χ (fun _ ↦ continuousSource hB ())
        (fun ω ↦ continuousSource_continuous hB () ω) α ω ≤ H} := by
  unfold sourcePassage
  congr 1
  ext ω
  simp only [mem_ofPred_eq, sourceComparison_global hB ν T hx0 χ H ω]
  rw [startHit, levelHit_le_iff
    (startGlobal_continuous (fun ω ↦ continuousSource_continuous hB () ω) ν T x0 hx0 χ ω)]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t.val.toNNReal, Real.toNNReal_le_iff_le_coe.mpr t.property.2, ht⟩
  · rintro ⟨t, htH, ht⟩
    refine ⟨⟨t, t.coe_nonneg, by exact_mod_cast htH⟩, ?_⟩
    simpa only [Real.toNNReal_coe] using ht

/-- SE6 for the comparison with held target `T`, rate `ν`, constant positive loading
`χ`, start `x0 ∈ [0, α)`: for every `ϑ > 0`,
`∫₀^∞ e^{-ϑt}[1 - 𝔉_t[T]] dt = (1 - 𝒰_ϑ(x0)/𝒰_ϑ(α))/ϑ`, `𝔉_t` the passage probability
of the comparison on `[0, t]`. -/
theorem source_transform (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0) (T : ℝ) {x0 α χ ϑ : ℝ}
    (hx0 : 0 ≤ x0) (hxα : x0 < α) (hχ : 0 < χ) (hϑ : 0 < ϑ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-ϑ * t) *
      (1 - sourcePassage hB t.toNNReal ν (fun _ ↦ T) intervalIntegrable_const x0 χ α) =
        (1 - passageU ν T χ ϑ x0 / passageU ν T χ ϑ α) / ϑ := by
  have hC := continuousSource_ground hB
  have hc : ∀ ω, Continuous fun t ↦ continuousSource hB () t ω :=
    fun ω ↦ continuousSource_continuous hB () ω
  have hα : 0 < α := lt_of_le_of_lt hx0 hxα
  rw [← start_survival_laplace hC hc ν T hx0 hxα.le hχ.ne' hϑ hα]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  congr 1
  obtain ⟨hnull, _⟩ := start_passage_law hC hc ν T hx0 hxα.le hχ.ne' hα
  have hm : MeasurableSet {ω | startHit ν T x0 χ (fun _ ↦ continuousSource hB ()) hc α ω ≤
      (t.toNNReal : WithTop ℝ≥0)} :=
    measurableSet_le (startHit_measurable hC hc ν T x0 hx0 χ α) measurable_const
  rw [sourcePassage_eq_hit hB ν T hx0 χ t.toNNReal α, ← probReal_compl_eq_one_sub hm]
  apply measureReal_congr
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with ω hω
  apply propext
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (show
    startHit ν T x0 χ (fun _ ↦ continuousSource hB ()) hc α ω ≠ ⊤ from hω)
  have hτ : startTime ν T x0 χ (fun _ ↦ continuousSource hB ()) hc α ω = s := by
    unfold startTime
    rw [← hs]
    rfl
  simp only [mem_compl_iff, mem_ofPred_eq, ← hs, WithTop.coe_le_coe, not_le, hτ]
  exact Real.toNNReal_lt_iff_lt_coe (le_of_lt ht)

end
end MindFormal.A739PassageEvaluation
