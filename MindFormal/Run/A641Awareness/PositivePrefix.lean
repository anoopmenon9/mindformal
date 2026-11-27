import MindFormal.Run.PhysicalGlobalEquations
import MindFormal.Equations.AssembledRegularity
import MindFormal.Equations.PhysicalCoefficientRegularity

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- A positive entering activity makes its actual minimal floor push zero
on a nontrivial initial interval. This is derived from native continuity
and the regulator support property. -/
theorem native_push_flat_near_zero (R : PhysicalGlobalData N n T Λ)
    (i : Fin N) (hp : 0 < mindActivity (R.state 0) i) :
    ∀ᶠ t in 𝓝[Ici 0] (0:ℝ),R.realPush t i=0 := by
  have hc : Continuous (fun t ↦ mindActivity (R.state t) i) := by
    exact (continuous_apply (.inr (.inl i))).comp R.state.continuous
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp
    (hc.continuousAt.eventually (eventually_gt_nhds hp))
  filter_upwards [Ico_mem_nhdsGE (lt_min hr (by norm_num : (0:ℝ) < 1))] with t ht
  let D := R.toFinite 1
  let a : HorizonTime (1:ℝ) := ⟨0,by norm_num,by norm_num⟩
  let b : HorizonTime (1:ℝ) := ⟨t,ht.1,ht.2.le.trans (min_le_right _ _)⟩
  have hf := physical_regulator_properties D D.coupledHistory i
  have hflat : D.regulator D.coupledHistory a i=D.regulator D.coupledHistory b i := by
    apply hf.2.2.2 a b ht.1
    intro s hs
    have he : R.state s=D.response D.coupledHistory s := by
      rw [physicalGlobal_state_eq R 1 s s.property]
      exact Set.IccExtend_val (by norm_num) _ s
    rw [← he]
    apply hball
    simp only [Metric.mem_ball,Real.dist_eq,sub_zero]
    rw [abs_of_nonneg s.property.1]
    exact lt_of_le_of_lt hs.2 (ht.2.trans_le (min_le_left _ _))
  have hp' := congrFun (physicalGlobal_push_eq R 1 t.toNNReal
    (Real.toNNReal_le_iff_le_coe.mpr b.property.2)) i
  have hb : (⟨(t.toNNReal:ℝ),t.toNNReal.coe_nonneg,
      (by rw [Real.coe_toNNReal t ht.1];exact b.property.2)⟩ : HorizonTime (1:ℝ))=b := by
    apply Subtype.ext
    exact Real.coe_toNNReal t ht.1
  change R.realPush t i=_ at hp'
  rw [hb] at hp'
  exact hp'.trans (hflat.symm.trans hf.1)

/-- Matched original additive innovations cancel in every coordinate.
Positive entering activities pay the only possible boundary correction;
all complete I--III/D4 writers are retained in the resulting derivative. -/
theorem native_coordinate_difference_derivative (R S : PhysicalGlobalData N n T Λ)
    (c : CoordinateIndex (Fin N) n T Λ) (u q : Fin N → ℝ)
    (hu : 0 ≤ u) (hq : ∀ i,q i ∈ ({0,1}:Set ℝ))
    {H : ℝ} (hH : 0 < H)
    (inputR : ∀ t ∈ Ioo 0 H,R.input t=u)
    (inputS : ∀ t ∈ Ioo 0 H,S.input t=u)
    (pulseR : ∀ t ∈ Ioo 0 H,R.pulse t=q)
    (pulseS : ∀ t ∈ Ioo 0 H,S.pulse t=q)
    (entering : R.state 0 c=S.state 0 c)
    (positiveR : ∀ i,0 < mindActivity (R.state 0) i)
    (positiveS : ∀ i,0 < mindActivity (S.state 0) i)
    (driver : ∀ t,R.driver t c=S.driver t c) :
    HasDerivWithinAt (fun t ↦ R.state t c-S.state t c)
      (assembledDrift R.data u q (R.state 0) c-
        assembledDrift S.data u q (S.state 0) c) (Ici 0) 0 := by
  let f (D : PhysicalGlobalData N n T Λ) (t : ℝ) :=
    assembledDrift (extendMindData D.data) u q (D.state t) c
  have fc (D : PhysicalGlobalData N n T Λ) : Continuous (f D) := by
    have hc := (assembledDrift_localLipschitz (extendMindData D.data)
      (extendMindData_regular D.data D.regular)).continuous
    exact (continuous_apply c).comp
      (hc.comp (continuous_const.prodMk (continuous_const.prodMk D.state.continuous)))
  have f_original (D : PhysicalGlobalData N n T Λ) (t : ℝ) :
      f D t=assembledDrift D.data u q (D.state t) c := by
    exact congrFun (extendMindData_drift_eq D.data u q (D.state t) hu hq
      (fun j ↦ (D.realPath t).property.2 j)) c
  have eqn (D : PhysicalGlobalData N n T Λ)
      (input : ∀ s ∈ Ioo 0 H,D.input s=u)
      (pulse : ∀ s ∈ Ioo 0 H,D.pulse s=q)
      (positive : ∀ i,0 < mindActivity (D.state 0) i) :
      ∀ᶠ t in 𝓝[Ici 0] (0:ℝ),
        D.state t c=D.state 0 c+(∫ s in (0:ℝ)..t,f D s)+D.driver t.toNNReal c := by
    have hp : ∀ᶠ t in 𝓝[Ici 0] (0:ℝ),
        (match c with | .inr (.inl i) => D.realPush t i | _ => 0)=0 := by
      rcases c with ⟨i,j⟩ | (i | (v | r))
      · exact Eventually.of_forall fun _ ↦ rfl
      · exact native_push_flat_near_zero D i (positive i)
      · exact Eventually.of_forall fun _ ↦ rfl
      · exact Eventually.of_forall fun _ ↦ rfl
    filter_upwards [Ico_mem_nhdsGE hH,hp] with t ht hpt
    have hd := physicalGlobal_coordinate_equation D t ht.1 c
    have hi : (∫ s in (0:ℝ)..t,
        assembledDrift D.data (D.input s) (D.pulse s) (D.state s) c)=
        ∫ s in (0:ℝ)..t,f D s := by
      apply intervalIntegral.integral_congr_Ioo_of_le ht.1
      intro s hs
      change assembledDrift D.data (D.input s) (D.pulse s) (D.state s) c=f D s
      rw [f_original,input s ⟨hs.1,hs.2.trans ht.2⟩,
        pulse s ⟨hs.1,hs.2.trans ht.2⟩]
    rw [hi] at hd
    rcases c with ij | (i | (v | r))
    · simpa only [add_zero] using hd
    · change D.realPush t i=0 at hpt
      simpa only [hpt,add_zero] using hd
    · simpa only [add_zero] using hd
    · simpa only [add_zero] using hd
  have feq : (fun t ↦ R.state t c-S.state t c)=ᶠ[𝓝[Ici 0] 0]
      (fun t ↦ ∫ s in (0:ℝ)..t,f R s-f S s) := by
    filter_upwards [eqn R inputR pulseR positiveR,eqn S inputS pulseS positiveS]
      with t hr hs
    rw [intervalIntegral.integral_sub ((fc R).intervalIntegrable _ _)
      ((fc S).intervalIntegrable _ _)]
    rw [driver] at hr
    linarith only [hr,hs,entering]
  have hd : HasDerivAt (fun t ↦ ∫ s in (0:ℝ)..t,f R s-f S s) (f R 0-f S 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (((fc R).sub (fc S)).intervalIntegrable _ _)
      (((fc R).sub (fc S)).stronglyMeasurableAtFilter _ _) ((fc R).sub (fc S)).continuousAt
  rw [f_original,f_original] at hd
  exact hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem feq (by simp)

end
end MindFormal.A641Awareness
