import MindFormal.Tools.A617Market.Transport
import MindFormal.Tools.A617Market.Information

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.A617Market
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal symmDiff
attribute [local instance] Classical.decEq Classical.propDecidable

variable {X A : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]

omit [Finite A] [MeasurableSingletonClass A] in
theorem pair_law_tv (ν : Measure (A × A)) [IsProbabilityMeasure ν] :
    Page.totalVariation (ν.map Prod.fst) (ν.map Prod.snd) ≤ ν.real {z | z.1 ≠ z.2} := by
  let C := Page.densityDecision (ν.map Prod.fst) (ν.map Prod.snd)
  have hC := Page.densityDecision_measurable (ν.map Prod.fst) (ν.map Prod.snd)
  rw [(Page.totalVariation_attained (ν.map Prod.fst) (ν.map Prod.snd)).1]
  apply (le_abs_self _).trans
  rw [abs_sub_comm]
  rw [map_measureReal_apply measurable_fst hC,map_measureReal_apply measurable_snd hC]
  apply (abs_measureReal_sub_le_measureReal_symmDiff
    (measurable_fst hC).nullMeasurableSet (measurable_snd hC).nullMeasurableSet).trans
  apply measureReal_mono _ (measure_ne_top ν _)
  intro z hz he
  simp [Set.mem_symmDiff,Set.mem_preimage,he] at hz

/-- Price marks include the no-trade symbol. Their two marginal kernels
are the complete marks produced by the corresponding whole-state step. -/
structure CoupledMarks (M R : Kernel X A) where
  joint : Kernel (X × X) (A × A)
  markov : IsMarkovKernel joint
  left : ∀ z,(joint z).map Prod.fst=M z.1
  right : ∀ z,(joint z).map Prod.snd=R z.2

instance {M R : Kernel X A} (c : CoupledMarks M R) : IsMarkovKernel c.joint := c.markov

omit [PseudoMetricSpace X] [BorelSpace X] [Finite A] [MeasurableSingletonClass A] in
theorem CoupledMarks.left_law {P Q : Measure X} {M R : Kernel X A}
    (c : CoupledMarks M R) (p : TransportPlan P Q) :
    (c.joint ∘ₘ p.law).map Prod.fst=M ∘ₘ P := by
  rw [Measure.map_comp _ _ measurable_fst]
  have he : c.joint.map Prod.fst=M.comap Prod.fst measurable_fst := by
    ext z C hC
    simpa only [Kernel.map_apply _ measurable_fst,Kernel.comap_apply] using
      congrArg (fun ν : Measure A ↦ ν C) (c.left z)
  rw [he]
  conv_rhs => rw [← p.left]
  ext C hC
  rw [Measure.bind_apply hC (by fun_prop),Measure.bind_apply hC (by fun_prop),
    lintegral_map (M.measurable_coe hC) measurable_fst]
  rfl

omit [PseudoMetricSpace X] [BorelSpace X] [Finite A] [MeasurableSingletonClass A] in
theorem CoupledMarks.right_law {P Q : Measure X} {M R : Kernel X A}
    (c : CoupledMarks M R) (p : TransportPlan P Q) :
    (c.joint ∘ₘ p.law).map Prod.snd=R ∘ₘ Q := by
  rw [Measure.map_comp _ _ measurable_snd]
  have he : c.joint.map Prod.snd=R.comap Prod.snd measurable_snd := by
    ext z C hC
    simpa only [Kernel.map_apply _ measurable_snd,Kernel.comap_apply] using
      congrArg (fun ν : Measure A ↦ ν C) (c.right z)
  rw [he]
  conv_rhs => rw [← p.right]
  ext C hC
  rw [Measure.bind_apply hC (by fun_prop),Measure.bind_apply hC (by fun_prop),
    lintegral_map (R.measurable_coe hC) measurable_snd]
  rfl

theorem stationary_mark_bound (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (M R : Kernel X A) [IsMarkovKernel M] [IsMarkovKernel R]
    (c : CoupledMarks M R) (hd : Measurable (fun z : X × X ↦ dist z.1 z.2))
    (o : X) (hP : Integrable (fun x ↦ dist x o) P)
    (hQ : Integrable (fun x ↦ dist x o) Q)
    {ε L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ z,(c.joint z).real {y | y.1≠y.2} ≤ ε+L*dist z.1 z.2) :
    Page.totalVariation (M ∘ₘ P) (R ∘ₘ Q) ≤ ε+L*wassersteinOne P Q := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨p,hp⟩ := near_optimal_plan P Q (div_pos hδ (by positivity : 0<L+1))
  have hC : MeasurableSet {y : A × A | y.1≠y.2} := (Set.toFinite _).measurableSet
  have htest : Integrable (fun z ↦ (c.joint z).real {y | y.1≠y.2}) p.law :=
    Integrable.of_bound (c.joint.measurable_coe hC).ennreal_toReal.aestronglyMeasurable 1
      (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)
  have hb := (integrable_const ε).add ((p.distance_integrable hd o hP hQ).const_mul L)
  change Integrable (fun z : X × X ↦ ε+L*dist z.1 z.2) p.law at hb
  have ht := pair_law_tv (c.joint ∘ₘ p.law)
  rw [c.left_law p,c.right_law p,channel_event p.law c.joint hC] at ht
  have hh := integral_mono htest hb hbound
  rw [integral_add (integrable_const ε) ((p.distance_integrable hd o hP hQ).const_mul L),
    integral_const,integral_const_mul] at hh
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,smul_eq_mul,one_mul] at hh
  change (∫ z,(c.joint z).real {y | y.1≠y.2} ∂p.law) ≤ ε+L*p.cost at hh
  have htotal := ht.trans hh
  have hp' : (p.cost-wassersteinOne P Q)*(L+1)<δ :=
    (lt_div_iff₀ (by positivity : 0<L+1)).mp (by linarith)
  have hn := wassersteinOne_le_cost p
  dsimp only [TransportPlan.cost] at hp hp' htotal hn ⊢
  nlinarith only [htotal,hp',hn]

end
end MindFormal.A617Market
