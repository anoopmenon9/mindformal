import MindFormal.Tools.ReflectedOU.ExpIntegral
set_option linter.style.header false

namespace MindFormal.ReflectedOU
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open ItoFiltration MathFin.WienerIntegralL2
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ}

theorem pred_time_mem (T : ℝ≥0) :
    letI : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    ∀ᵐ z ∂predMeasure ℱ μ T, (z.1 : ℝ) ∈ Ioc (0 : ℝ) (T : ℝ) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact (time_projection_preserving (μ := μ) (ℱ := ℱ) T).quasiMeasurePreserving.ae
    (ae_restrict_mem measurableSet_Ioc)

theorem unitClass_coe (T : ℝ≥0) :
    ⇑(ScalarExit.unitClass (ℱ := ℱ) (μ := μ) T) =ᵐ[predMeasure ℱ μ T]
      fun _ ↦ (1 : ℝ) := by
  filter_upwards [coeFn_emb (μ := μ) T (rect (a := 0) (b := T) bot_le le_rfl
    (F := univ) MeasurableSet.univ),pred_time_mem (ℱ := ℱ) (μ := μ) T] with z hz ht
  rw [ScalarExit.unitClass,hz,uncurry_rect]
  simp only [Set.indicator_apply]
  have ht' : z.1 ∈ Ioc 0 T := by exact_mod_cast ht
  simp [ht']

theorem expPredictable (ν G : ℝ) :
    IsStronglyPredictable ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ G*Real.exp (ν*s)) := by
  apply StronglyMeasurable.comp_measurable
    (show StronglyMeasurable (fun s : ℝ≥0 ↦ G*Real.exp (ν*s)) from
      (by fun_prop : Continuous (fun s : ℝ≥0 ↦ G*Real.exp (ν*s))).stronglyMeasurable)
  exact predictable_fst

omit mΩ in
theorem expBound {ν : ℝ} (hν : 0 ≤ ν) (G : ℝ) (T : ℝ≥0) :
    ∀ s ∈ Icc (0 : ℝ≥0) T, ∀ _ω : Ω, |G*Real.exp (ν*s)| ≤ |G| * Real.exp (ν*T) := by
  intro s hs _
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hs.2 hν)) (abs_nonneg G)

def weightedUnit {ν : ℝ} (hν : 0 ≤ ν) (G : ℝ) (T : ℝ≥0) :
    Lp ℝ 2 (predMeasure ℱ μ T) :=
  mulWeightOn T (fun s (_ : Ω) ↦ G*Real.exp (ν*s)) (expPredictable ν G)
    (expBound hν G T) (ScalarExit.unitClass T)

theorem weightedUnit_coe {ν : ℝ} (hν : 0 ≤ ν) (G : ℝ) (T : ℝ≥0) :
    ⇑(weightedUnit (ℱ := ℱ) (μ := μ) hν G T) =ᵐ[predMeasure ℱ μ T]
      fun z ↦ G*Real.exp (ν*z.1) := by
  filter_upwards [coeFn_mulWeightOn T (fun s (_ : Ω) ↦ G*Real.exp (ν*s))
    (expPredictable ν G) (expBound hν G T) (ScalarExit.unitClass T),
    unitClass_coe (ℱ := ℱ) (μ := μ) T] with z hz hu
  change weightedUnit (ℱ := ℱ) (μ := μ) hν G T z = _ at hz
  rw [hz,hu,mul_one]

theorem cut_eq_weighted {ν : ℝ} (hν : 0 ≤ ν) (G : ℝ) (T t : ℝ≥0) :
    deterministicLp (ℱ := ℱ) (μ := μ) T (expCutLp hν G T t) =
      restrictPred (Ioc 0 t ×ˢ (univ : Set Ω))
        (measurableSet_predictable_Ioc_prod 0 t MeasurableSet.univ)
        (weightedUnit hν G T) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  apply Lp.ext
  filter_upwards [coeFn_deterministicLp (ℱ := ℱ) (μ := μ) T (expCutLp hν G T t),
    (time_projection_preserving (μ := μ) (ℱ := ℱ) T).quasiMeasurePreserving.ae
      (memLp_expCut hν G T t).coeFn_toLp,
    coeFn_indicatorCLM (Ioc 0 t ×ˢ (univ : Set Ω))
      (measurableSet_predictable_Ioc_prod 0 t MeasurableSet.univ) (weightedUnit hν G T),
    weightedUnit_coe (ℱ := ℱ) (μ := μ) hν G T] with z hd hf hr hw
  change expCutLp hν G T t (z.1 : ℝ) = expCut ν G t (z.1 : ℝ) at hf
  change restrictPred (Ioc 0 t ×ˢ (univ : Set Ω)) _ (weightedUnit hν G T) z = _ at hr
  rw [hd,hf,hr]
  simp only [expCut,Set.indicator_apply,Set.mem_prod,Set.mem_Ioc,Set.mem_univ,and_true,
    NNReal.coe_pos,NNReal.coe_le_coe]
  split_ifs <;> simp_all

theorem unit_integral_all (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ s ≤ T,
      itoVecCont B T (fun _ ↦ ScalarExit.unitClass (ℱ := ℱ) (μ := μ) T) s ω =
        B () s ω-B () 0 ω := by
  have hc : ∀ᵐ ω ∂μ, Continuous (fun s ↦
      B () (min s T) ω-B () 0 ω) := (hB.brownian ()).cont.mono fun ω hω ↦
    (hω.comp (continuous_id.min continuous_const)).sub continuous_const
  have hi := ae_forall_eq_of_continuous
    ((itoVecCont_spec hB T (fun _ ↦ ScalarExit.unitClass T)).1.mono fun ω hω ↦
      hω.comp (continuous_id.min continuous_const)) hc (fun s ↦ by
    filter_upwards [itoCont_version hB () T (ScalarExit.unitClass T) (min s T),
      ScalarExit.unitClass_integral hB () T (min s T) (min_le_right _ _)] with ω hv hu
    rw [min_eq_left (min_le_right s T)] at hv
    simpa only [itoVecCont,Fintype.sum_unique,Function.comp_apply,id_eq] using hv.trans hu)
  filter_upwards [hi] with ω hω s hs
  simpa only [Function.comp_apply,id_eq,min_eq_left hs] using hω s

/-- The ordinary-integral representative is the actual deterministic Wiener integral at
every deterministic time, represented in any larger finite working horizon. -/
theorem integralProcess_eq_wiener (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ} (hν : 0 ≤ ν) (G : ℝ) {T t : ℝ≥0} (ht : t ≤ T) :
    integralProcess ν G (B ()) t =ᵐ[μ]
      wienerIntegralLp (B ()) (hB.brownian ()).toIsPreBrownianReal T (expCutLp hν G T t) := by
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ ↦ G*Real.exp (ν*r))
      (G*ν*Real.exp (ν*s)) s := by
    have hd := (((hasDerivAt_id s).const_mul ν).exp).const_mul G
    change HasDerivAt (fun r : ℝ ↦ G*Real.exp (ν*r)) _ s at hd
    apply hd.congr_deriv
    dsimp
    ring
  have hp := itoVecCont_mulWeightOn_parts_at hB T t ht
    (fun s _ ↦ G*Real.exp (ν*s)) (fun s _ ↦ G*ν*Real.exp (ν*s))
    (expPredictable ν G) (expBound hν G T)
    (ae_of_all _ fun _ ↦ by fun_prop)
    (ae_of_all _ fun _ s _ ↦ hd s) (fun _ ↦ ScalarExit.unitClass T)
  have hi : itoAt hB () T t (weightedUnit hν G T) =
      wienerIntegralLp (B ()) (hB.brownian ()).toIsPreBrownianReal T (expCutLp hν G T t) := by
    rw [← ito_deterministic_eq_wiener hB () T,cut_eq_weighted]
    exact (ScalarExit.integral_prefix hB () ht (weightedUnit hν G T)).symm
  have hv := itoCont_version hB () T (weightedUnit hν G T) t
  rw [min_eq_left ht,hi] at hv
  filter_upwards [hp,unit_integral_all hB T,hv] with ω hp hu hv
  change itoVecCont B T (fun _ ↦ weightedUnit hν G T) t ω = _ at hp
  have hv' : itoVecCont B T (fun _ ↦ weightedUnit (ℱ := ℱ) (μ := μ) hν G T) t ω =
      wienerIntegralLp (B ()) (hB.brownian ()).toIsPreBrownianReal T
        (expCutLp hν G T t) ω := by simpa only [itoVecCont,Fintype.sum_unique] using hv
  rw [hv'] at hp
  rw [hu t ht] at hp
  rw [hp]
  unfold integralProcess
  congr 1
  · ring
  · apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [uIcc_of_le t.coe_nonneg] at hs
    have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans ht)
    rw [hu s.toNNReal hsT]
    ring

end
end MindFormal.ReflectedOU
