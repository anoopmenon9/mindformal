import Mathlib

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market
noncomputable section
open Set MeasureTheory ProbabilityTheory

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A transport plan, retaining its two complete state marginals. -/
structure TransportPlan (P Q : Measure X) where
  law : Measure (X × X)
  probability : IsProbabilityMeasure law
  left : law.map Prod.fst=P
  right : law.map Prod.snd=Q

instance {P Q : Measure X} (c : TransportPlan P Q) : IsProbabilityMeasure c.law := c.probability

def TransportPlan.cost {P Q : Measure X} (c : TransportPlan P Q) : ℝ :=
  ∫ z,dist z.1 z.2 ∂c.law

def wassersteinOne (P Q : Measure X) : ℝ :=
  sInf (Set.range (TransportPlan.cost (P:=P) (Q:=Q)))

def independentPlan (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    TransportPlan P Q where
  law := P.prod Q
  probability := inferInstance
  left := by simp
  right := by simp

theorem TransportPlan.distance_integrable {P Q : Measure X} (c : TransportPlan P Q)
    (hd : Measurable (fun z : X × X ↦ dist z.1 z.2))
    (o : X) (hP : Integrable (fun x ↦ dist x o) P)
    (hQ : Integrable (fun x ↦ dist x o) Q) :
    Integrable (fun z : X × X ↦ dist z.1 z.2) c.law := by
  have hl : Integrable (fun z : X × X ↦ dist z.1 o) c.law := by
    have h := hP
    rw [← c.left] at h
    exact (integrable_map_measure (by fun_prop) measurable_fst.aemeasurable).mp h
  have hr : Integrable (fun z : X × X ↦ dist z.2 o) c.law := by
    have h := hQ
    rw [← c.right] at h
    exact (integrable_map_measure (by fun_prop) measurable_snd.aemeasurable).mp h
  apply (hl.add hr).mono' hd.aestronglyMeasurable
  filter_upwards [] with z
  rw [Real.norm_eq_abs,abs_of_nonneg dist_nonneg]
  simpa only [Pi.add_apply,dist_comm o z.2] using dist_triangle z.1 o z.2

omit [BorelSpace X] in
theorem wassersteinOne_nonnegative (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : 0 ≤ wassersteinOne P Q := by
  apply le_csInf
  · exact ⟨_,Set.mem_range_self (independentPlan P Q)⟩
  · rintro v ⟨c,rfl⟩
    exact integral_nonneg fun _ ↦ dist_nonneg

omit [BorelSpace X] in
theorem wassersteinOne_le_cost {P Q : Measure X} (c : TransportPlan P Q) :
    wassersteinOne P Q ≤ c.cost := by
  apply csInf_le
  · exact ⟨0,by rintro v ⟨c,rfl⟩; exact integral_nonneg fun _ ↦ dist_nonneg⟩
  · exact Set.mem_range_self c

omit [BorelSpace X] in
theorem near_optimal_plan (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {δ : ℝ} (hδ : 0 < δ) : ∃ c : TransportPlan P Q,c.cost < wassersteinOne P Q+δ := by
  have hb : BddBelow (Set.range (TransportPlan.cost (P:=P) (Q:=Q))) :=
    ⟨0,by rintro v ⟨c,rfl⟩; exact integral_nonneg fun _ ↦ dist_nonneg⟩
  obtain ⟨v,⟨c,rfl⟩,hc⟩ := (csInf_lt_iff hb (by
    exact ⟨_,Set.mem_range_self (independentPlan P Q)⟩)).mp
      (lt_add_of_pos_right (wassersteinOne P Q) hδ)
  exact ⟨c,hc⟩

/-- A measurable coupling of the two WHOLE state kernels. -/
structure CoupledStep (K L : Kernel X X) where
  joint : Kernel (X × X) (X × X)
  markov : IsMarkovKernel joint
  left : ∀ z,(joint z).map Prod.fst=K z.1
  right : ∀ z,(joint z).map Prod.snd=L z.2

instance {K L : Kernel X X} (c : CoupledStep K L) : IsMarkovKernel c.joint := c.markov

omit [PseudoMetricSpace X] [BorelSpace X] in
theorem CoupledStep.advance_left {P Q : Measure X} {K L : Kernel X X}
    (c : CoupledStep K L) (p : TransportPlan P Q) :
    (c.joint ∘ₘ p.law).map Prod.fst=K ∘ₘ P := by
  rw [Measure.map_comp _ _ measurable_fst]
  have he : c.joint.map Prod.fst=K.comap Prod.fst measurable_fst := by
    ext z A hA
    simpa only [Kernel.map_apply _ measurable_fst,Kernel.comap_apply] using
      congrArg (fun ν : Measure X ↦ ν A) (c.left z)
  rw [he]
  conv_rhs => rw [← p.left]
  ext A hA
  rw [Measure.bind_apply hA (by fun_prop),Measure.bind_apply hA (by fun_prop),
    lintegral_map (K.measurable_coe hA) measurable_fst]
  rfl

omit [PseudoMetricSpace X] [BorelSpace X] in
theorem CoupledStep.advance_right {P Q : Measure X} {K L : Kernel X X}
    (c : CoupledStep K L) (p : TransportPlan P Q) :
    (c.joint ∘ₘ p.law).map Prod.snd=L ∘ₘ Q := by
  rw [Measure.map_comp _ _ measurable_snd]
  have he : c.joint.map Prod.snd=L.comap Prod.snd measurable_snd := by
    ext z A hA
    simpa only [Kernel.map_apply _ measurable_snd,Kernel.comap_apply] using
      congrArg (fun ν : Measure X ↦ ν A) (c.right z)
  rw [he]
  conv_rhs => rw [← p.right]
  ext A hA
  rw [Measure.bind_apply hA (by fun_prop),Measure.bind_apply hA (by fun_prop),
    lintegral_map (L.measurable_coe hA) measurable_snd]
  rfl

def CoupledStep.advance {P Q : Measure X} {K L : Kernel X X}
    (c : CoupledStep K L) (p : TransportPlan P Q)
    (hP : K ∘ₘ P=P) (hQ : L ∘ₘ Q=Q) : TransportPlan P Q where
  law := c.joint ∘ₘ p.law
  probability := inferInstance
  left := (c.advance_left p).trans hP
  right := (c.advance_right p).trans hQ

theorem CoupledStep.advance_cost {P Q : Measure X} {K L : Kernel X X}
    (c : CoupledStep K L) (p : TransportPlan P Q)
    (hP : K ∘ₘ P=P) (hQ : L ∘ₘ Q=Q)
    (hd : Measurable (fun z : X × X ↦ dist z.1 z.2)) (o : X)
    (hPm : Integrable (fun x ↦ dist x o) P) (hQm : Integrable (fun x ↦ dist x o) Q)
    (r e : ℝ) (hbound : ∀ z, (∫ y,dist y.1 y.2 ∂c.joint z) ≤ r*dist z.1 z.2+e) :
    (c.advance p hP hQ).cost ≤ r*p.cost+e := by
  have hi := (c.advance p hP hQ).distance_integrable hd o hPm hQm
  have hi' : Integrable (fun y : X × X ↦ dist y.1 y.2)
      ((c.joint ∘ₖ Kernel.const Unit p.law) ()) := hi
  have he := Kernel.integral_comp hi'
  change (∫ y,dist y.1 y.2 ∂(c.joint ∘ₘ p.law)) ≤ _
  change (∫ y,dist y.1 y.2 ∂(c.joint ∘ₘ p.law)) = _ at he
  simp only [Kernel.const_apply] at he
  rw [he]
  have hb := ((p.distance_integrable hd o hPm hQm).const_mul r).add (integrable_const e)
  calc
    _ ≤ ∫ z,r*dist z.1 z.2+e ∂p.law := integral_mono hi'.integral_comp hb hbound
    _ = r*p.cost+e := by
      rw [integral_add ((p.distance_integrable hd o hPm hQm).const_mul r)
        (integrable_const e), integral_const_mul, integral_const]
      simp [TransportPlan.cost]

/-- PM1.12 uses a single uniform complete-state coupling. Near-optimal
invariant starts and one step suffice; finite tubes are not iterated. -/
theorem stationary_wasserstein_bound (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (K L : Kernel X X)
    (c : CoupledStep K L) (hP : K ∘ₘ P=P) (hQ : L ∘ₘ Q=Q)
    (hd : Measurable (fun z : X × X ↦ dist z.1 z.2)) (o : X)
    (hPm : Integrable (fun x ↦ dist x o) P) (hQm : Integrable (fun x ↦ dist x o) Q)
    {r e : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hbound : ∀ z,(∫ y,dist y.1 y.2 ∂c.joint z) ≤ r*dist z.1 z.2+e) :
    wassersteinOne P Q ≤ e/(1-r) := by
  apply (le_div_iff₀ (by linarith : (0:ℝ) < 1-r)).mpr
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨p,hp⟩ := near_optimal_plan P Q hδ
  have hc := (wassersteinOne_le_cost (c.advance p hP hQ)).trans
    (c.advance_cost p hP hQ hd o hPm hQm r e hbound)
  have hm := mul_le_mul_of_nonneg_left hp.le hr
  nlinarith

end
end MindFormal.A617Market
