import MindFormal.Chapters.Ch04.SingleTraceDiscount
import MindFormal.Run.OwnBox
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.StateExperiment
noncomputable section
attribute [local instance] Classical.propDecidable
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J)

/-- The entry's N is exactly the actual trace-weighted own innovation. -/
theorem valueInnovation_eq_ownTraceParts {ω : Ω}
    (hgood : E.own.data.toPhysicalNoiseData.Good ω)
    (c : CoordinateIndex (Fin N) n T Λ) (η : ℝ) (i : Fin N) (l : Λ) (t : ℝ≥0) :
    valueInnovation η (fun s ↦ mindTrace ((E.supportHistory ω).state s) i l)
      (fun s ↦ E.mind.drift.rate l*(mindActivity ((E.supportHistory ω).state s) i-
        mindTrace ((E.supportHistory ω).state s) i l))
      (fun s ↦ (E.supportHistory ω).driver s.toNNReal c) t=
    E.ownParts c (E.ownTraceWeight η i l) (E.ownTraceWeightRate η i l) t ω := by
  unfold valueInnovation ownParts ownTraceWeight ownTraceWeightRate
  simp_rw [← E.own_driver_eq hgood]
  rw [Real.toNNReal_coe]
  have hw (s : ℝ) : -η*mindTrace ((E.supportHistory ω).state s) i l^2/2=
      -(η*mindTrace ((E.supportHistory ω).state s) i l^2/2) := by ring
  simp_rw [hw]
  rw [sub_eq_add_neg,← intervalIntegral.integral_neg]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  have hr : (E.own.data.toPhysicalNoiseData.globalData ω).data.rate l=E.mind.drift.rate l := rfl
  rw [hr]
  simp only [ownTraceWeight]
  simp_rw [hw]
  ring

/-- One common own-noise event for the complete box and the weighted
value innovation. The extra price is derived from its locally bounded
weighted row, with zero row free; no event for N is supplied. -/
theorem trace_innovation_event {H : ℝ≥0} (B : OwnBox E H) (hH : H ≤ E.horizon)
    (c : CoordinateIndex (Fin N) n T Λ) {η bN : ℝ} (hη : 0 ≤ η) (hbN : 0 < bN)
    (i : Fin N) (l : Λ) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1-min 1 (B.errorProbability+ItoFiltration.projectedNoisePrice bN (B.loading c) H) ≤
        E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        (∀ t ∈ Icc (0 : ℝ) H,
          InCorridorBox (E.start.state ω).val B.X B.Xr B.ρW B.ρv ((E.supportHistory ω).state t)) ∧
        ∀ t ∈ Icc (0 : ℝ) H,
          |valueInnovation η (fun s ↦ mindTrace ((E.supportHistory ω).state s) i l)
            (fun s ↦ E.mind.drift.rate l*(mindActivity ((E.supportHistory ω).state s) i-
              mindTrace ((E.supportHistory ω).state s) i l))
            (fun s ↦ (E.supportHistory ω).driver s.toNNReal c) t| < bN := by
  have := E.ground.probability
  obtain ⟨enclosure,hem,hes,hemass,hepath⟩ := B.event hH
  let bad : Unit → Set Ω := fun _ ↦ {ω | (∃ t ≤ H,
    bN ≤ |E.ownParts c (E.ownTraceWeight η i l) (E.ownTraceWeightRate η i l) t ω|) ∧
    ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T H,
      ∑ j, (E.ownLoading ω s c j)^2 ≤ (B.loading c)^2}
  obtain ⟨good,hgm,hsub,hno,hmass⟩ := finite_certificate_event E.ground.μ enclosure hem hemass bad
    (fun _ ↦ ItoFiltration.projectedNoisePrice bN (B.loading c) H)
    (fun _ ↦ E.ownTraceParts_tail c hη i l hH hbN)
    (Eventually.of_forall fun _ ↦ True.intro)
  refine ⟨good,hgm,hsub.trans hes,by simpa only [Fintype.sum_unique] using hmass,?_⟩
  intro ω hω
  have hp := hepath ω (hsub hω)
  have hload : ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T H,
      ∑ j, (E.ownLoading ω s c j)^2 ≤ (B.loading c)^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact B.loading_cap _ (B.start_mem ω (hes (hsub hω))) _
      ((E.supportHistory ω).realPath s).property
      ((hp.2 s ⟨s.coe_nonneg,by exact_mod_cast hs.2⟩).1)
      _ _ ((E.supportHistory ω).input_nonneg s)
      (B.input_mem hp.1 (hes (hsub hω)) ⟨s.coe_nonneg,by exact_mod_cast hs.2⟩)
      ((E.supportHistory ω).pulse_mem s) c
  refine ⟨hp.1,fun t ht ↦ (hp.2 t ht).1,?_⟩
  intro t ht
  have hident := E.valueInnovation_eq_ownTraceParts hp.1 c η i l t.toNNReal
  rw [Real.coe_toNNReal t ht.1] at hident
  rw [hident]
  apply lt_of_not_ge
  intro hn
  exact (hno ω hω).2 () ⟨⟨t.toNNReal,Real.toNNReal_le_iff_le_coe.mpr ht.2,hn⟩,hload⟩

end
end MindFormal.StateExperiment
