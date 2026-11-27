import MindFormal.Example.ReceptionExtension.Joint
import MindFormal.Example.ReceptionExtension.OldMaximal
import MindFormal.Tools.BinaryInformation

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceptionExtension
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The two source members: the base and the scale-two, strength-twenty
extension, with their original positive loadings transported in every row. -/
def newMember (m : Bool) (ε h : ℝ) (hε : 0 < ε) (hh : 0 < h)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    StateExperiment Ω 2 2 Unit Unit Coord :=
  if m then UnitTransport.experiment
    (newExperiment 20 ε h (by norm_num) hε hh G hG) 2 (by norm_num)
  else newExperiment 0 ε h (by norm_num) hε hh G hG

/-- The source transport preserves both complete native records on
the same innovation coupling, including the exact release endpoints. -/
theorem newMember_records (ε h : ℝ) (hε : 0 < ε) (hh : 0 < h)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ m c k,
      (newMember m ε h hε hh G hG).supportRecord ⟨2*h,by positivity⟩ c k ω=
      (newExperiment (strength m) ε h (strength_nonnegative m) hε hh G hG).supportRecord
        ⟨2*h,by positivity⟩ c k ω := by
  filter_upwards [UnitTransport.own_records
    (newExperiment 20 ε h (by norm_num) hε hh G hG) 2 (by norm_num)] with ω hω m c k
  cases m
  · rfl
  · exact hω _ le_rfl c k

/-- Full actual score margins in common coordinates and actual events
of the specified transported pair. This is a single joint noise event. -/
theorem member_pathwise (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ε h r e : ℝ) (hε : 0 < ε) (hh : 0 < h) (hr : 0 < r) (hr24 : r < 1/24) (he : 0 < e)
    (hsmall : h < r/(4*commonB)) (hgap : h < margin/(24*commonL*commonB))
    (hclose : e*Real.exp (2*commonL*h) < r/4)
    (hnoise : e*Real.exp (2*commonL*h) < margin*h/24) :
    ∀ᵐ ω ∂G.μ, ω∈noiseEvent G ε e ⟨2*h,by positivity⟩ → ∀ m : Bool,
      let D := (newExperiment (strength m) ε h (strength_nonnegative m) hε hh G hG).supportHistory ω
      let R := reference (strength m) ε h (strength_nonnegative m) hε hh
      (∀ t : HorizonTime (2*h), ‖D.state t-R.path t‖≤e*Real.exp (2*commonL*h)) ∧
      (∀ i, 1/2 < score (D.state (2*h)) i) ∧
      (if m then margin*h/4 < contrast (D.state (2*h))
        else contrast (D.state (2*h)) < -margin*h/4) ∧
      (∀ c, (newMember m ε h hε hh G hG).supportRecord
        ⟨2*h,by positivity⟩ c 1 ω=(2*h,Sum.inl (winner m))) := by
  filter_upwards [joint_pathwise G hG ε h r e hε hh hr hr24 he hsmall hgap hclose hnoise,
    newMember_records ε h hε hh G hG] with ω hω hr hn m
  exact ⟨(hω hn m).1,(hω hn m).2.1,(hω hn m).2.2.1,
    fun c ↦ (hr m c 1).trans ((hω hn m).2.2.2 c)⟩

/-- The probability charge is paid once for both minds and both clocks. -/
theorem member_probability (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ε h r e : ℝ) (hε : 0 < ε) (hh : 0 < h) (hr : 0 < r) (hr24 : r < 1/24) (he : 0 < e)
    (hsmall : h < r/(4*commonB)) (hgap : h < margin/(24*commonL*commonB))
    (hclose : e*Real.exp (2*commonL*h) < r/4)
    (hnoise : e*Real.exp (2*commonL*h) < margin*h/24) :
    1-min 1 (20*ε^2*h/e^2) ≤ G.μ.real {ω | ∀ m c,
      (newMember m ε h hε hh G hG).supportRecord ⟨2*h,by positivity⟩ c 1 ω=
        (2*h,Sum.inl (winner m))} := by
  let := G.probability
  apply (noiseEvent_probability G hG ε e h he hh).trans
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [member_pathwise G hG ε h r e hε hh hr hr24 he hsmall hgap hclose hnoise]
    with ω hω hn m c
  exact (hω hn m).2.2.2 c

private theorem slot_law_separation (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f g : Ω → ActionSlot (Fin 2)) (hf : Measurable f) (hg : Measurable g)
    (a b : ActionSlot (Fin 2)) (hab : a≠b) (q : ℝ)
    (hfa : 1-q ≤ μ.real {ω | f ω=a}) (hgb : 1-q ≤ μ.real {ω | g ω=b}) :
    1-2*q ≤ Page.totalVariation (μ.map f) (μ.map g) := by
  have hmeas : MeasurableSet {ω | g ω=b} := hg (measurableSet_singleton b)
  have hga : μ.real {ω | g ω=a} ≤ q := by
    have hsub : {ω | g ω=a} ⊆ {ω | g ω=b}ᶜ := by
      intro ω ha hb
      exact hab (ha.symm.trans hb)
    have hm := measureReal_mono (μ := μ) hsub
    rw [measureReal_compl hmeas,probReal_univ] at hm
    linarith
  have hfmap : (μ.map f).real {a}=μ.real {ω | f ω=a} := by
    rw [measureReal_def,Measure.map_apply hf (measurableSet_singleton a)]
    rfl
  have hgmap : (μ.map g).real {a}=μ.real {ω | g ω=a} := by
    rw [measureReal_def,Measure.map_apply hg (measurableSet_singleton a)]
    rfl
  have ht := (Page.totalVariation_attained (μ.map f) (μ.map g)).2 {a}
    (measurableSet_singleton a)
  rw [hfmap,hgmap] at ht
  have hs := le_abs_self (μ.real {ω | f ω=a}-μ.real {ω | g ω=a})
  linarith

/-- RV1.9's post-change action-law distance, in the no-factor-two TV
convention. The old maximal-law equality is exact by old_maximal_law. -/
theorem member_law_separation (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ε h r e : ℝ) (hε : 0 < ε) (hh : 0 < h) (hr : 0 < r) (hr24 : r < 1/24) (he : 0 < e)
    (hsmall : h < r/(4*commonB)) (hgap : h < margin/(24*commonL*commonB))
    (hclose : e*Real.exp (2*commonL*h) < r/4)
    (hnoise : e*Real.exp (2*commonL*h) < margin*h/24) :
    1-2*min 1 (20*ε^2*h/e^2) ≤ Page.totalVariation
      (G.μ.map ((newMember false ε h hε hh G hG).supportRecord ⟨2*h,by positivity⟩ false 1))
      (G.μ.map ((newMember true ε h hε hh G hG).supportRecord ⟨2*h,by positivity⟩ false 1)) := by
  let := G.probability
  have hb := member_probability G hG ε h r e hε hh hr hr24 he hsmall hgap hclose hnoise
  apply slot_law_separation G.μ _ _
    ((newMember false ε h hε hh G hG).support_record_measurable _ _ _)
    ((newMember true ε h hε hh G hG).support_record_measurable _ _ _)
    (2*h,Sum.inl 0) (2*h,Sum.inl 1) (by simp) _
  · exact hb.trans (measureReal_mono (fun ω hω ↦ hω false false))
  · exact hb.trans (measureReal_mono (fun ω hω ↦ hω true false))

/-- Any two equal old record laws have exactly zero record distance. -/
theorem old_distance_zero {Y : Type*} [MeasurableSpace Y] (μ ν : Measure Y)
    [IsProbabilityMeasure μ] (heq : μ=ν) : Page.totalVariation μ ν=0 := by
  subst ν
  rw [(Page.totalVariation_attained μ μ).1]
  exact sub_self _

end
end MindFormal.ReceptionExtension
