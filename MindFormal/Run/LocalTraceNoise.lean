import MindFormal.Run.OwnTraceIntegral
import MindFormal.Run.OwnLinearNoise
import MindFormal.Tools.BoxNoise
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.StateExperiment
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal BigOperators
open ItoFiltration
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J)

/-- L08 with the actual D4 factor, localized on an existing own-noise
level. No global bound on the mind's amplitude is imposed. -/
theorem ownTraceParts_level (c : CoordinateIndex (Fin N) n T Λ)
    {η : ℝ} (hη : 0 ≤ η) (i : Fin N) (l : Λ) (k : ℕ) :
    have := E.ground.probability
    ∀ᵐ ω ∂E.ground.μ, (E.horizon : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω →
      ∀ t ≤ E.horizon,
      E.ownParts c (E.ownTraceWeight η i l) (E.ownTraceWeightRate η i l) t ω =
        itoVecCont E.ground.brownian E.horizon (fun j ↦
          mulWeightOn E.horizon (fun s ↦ E.ownTraceWeight η i l s)
            (E.ownTraceWeight_predictable η i l) (E.ownTraceWeight_bound hη i l)
            (E.levelRow k c j)) t ω := by
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian := E.bridge.brownian
  have := (E.level k).toNoise.ground.probability
  filter_upwards [E.ownPath_eq,(E.level k).toNoise.noise.toStateNoise.driverPath_ae,
    itoVecCont_mulWeightOn_parts_within_all hB E.horizon
      (E.ownTraceWeight η i l) (E.ownTraceWeightRate η i l)
      (E.ownTraceWeight_predictable η i l) (E.ownTraceWeight_bound hη i l)
      (Eventually.of_forall fun ω ↦ (E.ownTraceWeightRate_continuous η i l ω).continuousOn)
      (Eventually.of_forall fun ω s hs ↦ E.ownTraceWeight_derivative η i l ω hs.1)
      (E.levelRow k c)] with ω ho hi hp hk t ht
  have he (s) : E.ownPath s ω c=itoVecCont E.ground.brownian E.horizon (E.levelRow k c) s ω :=
    (ho k hk s c).trans (hi s c)
  rw [hp t ht,ownParts]
  simp_rw [he]

/-- Maximal price of the actual trace-weighted innovation on a local
loading event. The row identification is proved at levels; nonexplosion
removes their exits. Zero loadings have zero price. -/
theorem ownTraceParts_tail (c : CoordinateIndex (Fin N) n T Λ)
    {η : ℝ} (hη : 0 ≤ η) (i : Fin N) (l : Λ)
    {H : ℝ≥0} (hH : H ≤ E.horizon) {a G : ℝ} (ha : 0 < a) :
    E.ground.μ.real {ω | (∃ t ≤ H,
      a ≤ |E.ownParts c (E.ownTraceWeight η i l) (E.ownTraceWeightRate η i l) t ω|) ∧
      ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T H,
        ∑ j, (E.ownLoading ω s c j)^2 ≤ G^2} ≤ projectedNoisePrice a G H := by
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian := E.bridge.brownian
  apply E.probability_le_of_levels
  intro k
  let f := fun j ↦ mulWeightOn E.horizon (fun s ↦ E.ownTraceWeight η i l s)
    (E.ownTraceWeight_predictable η i l) (E.ownTraceWeight_bound hη i l) (E.levelRow k c j)
  have hcoe (j : J) : ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
        f j (s,ω)=E.ownTraceWeight η i l s ω*E.levelRow k c j (s,ω) := by
    apply ae_ae_of_ae_predMeasure (ℱ := E.ground.filtration)
      (T := E.horizon) (P := fun z ↦ f j z=E.ownTraceWeight η i l z.1 z.2*E.levelRow k c j z)
    · let : MeasurableSpace (ℝ≥0 × Ω) := E.ground.filtration.predictable
      have hw : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ E.ownTraceWeight η i l z.1 z.2) :=
        E.ownTraceWeight_predictable η i l
      exact (Lp.stronglyMeasurable (f j)).measurableSet_eq_fun
        (hw.mul (Lp.stronglyMeasurable (E.levelRow k c j)))
    · exact coeFn_mulWeightOn E.horizon _ _ _ _
  let bad : Set Ω := {ω | (∃ t ≤ H, a ≤ |itoVecCont E.ground.brownian E.horizon f t ω|) ∧
    sqIntegral H (fun z j ↦ f j z) ω ≤ ENNReal.ofReal (G^2*H)}
  have hsub : {ω | (∃ t ≤ H,
      a ≤ |E.ownParts c (E.ownTraceWeight η i l) (E.ownTraceWeightRate η i l) t ω|) ∧
      ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T H,
        ∑ j, (E.ownLoading ω s c j)^2 ≤ G^2} ≤ᵐ[E.ground.μ]
      bad ∪ {ω | (E.bridge.level k).ownExit ω < E.horizon} := by
    filter_upwards [E.ownTraceParts_level c hη i l k,
      ae_all_iff.mpr hcoe,ae_all_iff.mpr fun j ↦ E.levelRow_own_ae c j]
      with ω hi hc hl hω
    by_cases hk : (E.horizon : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω
    · left
      refine ⟨?_,sqIntegral_le_of_path _ ω ?_⟩
      · obtain ⟨t,ht,ha⟩ := hω.1
        exact ⟨t,ht,by rw [← hi hk t (ht.trans hH)]; exact ha⟩
      · have hcl := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hH)
          (ae_all_iff.mpr hc)
        have hll := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hH)
          (ae_all_iff.mpr fun j ↦ hl j k hk)
        filter_upwards [hcl,hll,hω.2,ae_restrict_mem measurableSet_Ioc] with s hs hl hb ht
        calc
          _ = ∑ j, (E.ownTraceWeight η i l s ω*E.ownLoading ω s c j)^2 := by simp only [hs,hl]
          _ ≤ ∑ j, (E.ownLoading ω s c j)^2 := by
            apply Finset.sum_le_sum
            intro j _
            rw [mul_pow]
            exact mul_le_of_le_one_left (sq_nonneg _)
              (by nlinarith [E.ownTraceWeight_bound hη i l s ⟨ht.1.le,ht.2.trans hH⟩ ω,
                sq_abs (E.ownTraceWeight η i l s ω),abs_nonneg (E.ownTraceWeight η i l s ω)])
          _ ≤ _ := hb
    · exact Or.inr (not_le.mp hk)
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
    ((measureReal_union_le _ _).trans (add_le_add
      (itoVecCont_bracket_tail hB hH f ha) le_rfl))

end
end MindFormal.StateExperiment
