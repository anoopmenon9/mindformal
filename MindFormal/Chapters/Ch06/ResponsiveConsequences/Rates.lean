import MindFormal.Chapters.Ch06.ReferenceRates
import MindFormal.Chapters.Ch06.ResponsiveConsequences.Balance
set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.ResponsiveConsequences
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- SR2 on one open native-mode piece. `w` is the returned input, not a
constant input surrogate. The joint drive differential in the imported raw
identity acts on the whole value vector. Both II writers remain in `drift`.
The AC branch requires no classical differential of drive or transform. -/
theorem continuous_rates (E : StateExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference E.mind.drift H) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H)
    (w : ℝ → Fin N → ℝ) (q : Fin N → ℝ)
    (hw : ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w s j) a b)
    (hwnn : ∀ s ∈ Icc a b, 0 ≤ w s)
    (hq : ∀ j, q j ∈ ({0,1} : Set ℝ))
    (fixed : ∀ s ∈ Ioo a b, R.input s = w s ∧ R.mode s = q) :
    (∀ i, type_of% (result_11_12_clause_2_ac_general E.own R ha hab hb w q hw hwnn fixed i)) ∧
    (∀ i, AbsolutelyContinuousOnInterval (R.pathUseful w q i) a b ∧
      AbsolutelyContinuousOnInterval (R.pathRest w q i) a b) ∧
    (∀ i, ∀ᵐ t, t ∈ Ioo a b →
      HasDerivAt (R.useful i) (deriv (R.pathUseful w q i) t) t ∧
      HasDerivAt (R.rest i) (deriv (R.pathRest w q i) t) t) ∧
    (∀ i need t dJ dL (hJ : HasDerivAt (R.useful i) dJ t)
      (hL : HasDerivAt (R.rest i) dL t) (hp : 0 < R.useful i t),
      type_of% (result_11_10_clause_2_general E.own R i need hJ hL hp)) ∧
    (∀ i θ, 0 < θ → θ < 1 →
      (∀ t ∈ Icc a b, 0 < R.pathUseful w q i t) →
      let lf := fun t ↦ Real.log ((1-θ)*R.pathUseful w q i t / (θ*R.pathRest w q i t))
      AbsolutelyContinuousOnInterval lf a b ∧
      ∀ t ∈ Icc a b, lf t = lf a + ∫ s in a..t,
        (deriv (R.pathUseful w q i) s / R.pathUseful w q i s -
          deriv (R.pathRest w q i) s / R.pathRest w q i s)) := by
  have hac := R.path_ac E.own.data.toPhysicalNoiseData.regular
    E.admission.transform_bounded_lipschitz hw
    (fun s hs ↦ hwnn s (by rwa [uIcc_of_le hab] at hs)) hq ha hab hb
  have heq (i) (t) (ht : t ∈ Ioo a b) :
      R.useful i =ᶠ[𝓝 t] R.pathUseful w q i ∧
      R.rest i =ᶠ[𝓝 t] R.pathRest w q i := by
    constructor <;> filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    · exact R.useful_eq_path (fixed s hs) i
    · exact R.rest_eq_path (fixed s hs) i
  refine ⟨fun i ↦ result_11_12_clause_2_ac_general E.own R ha hab hb w q hw hwnn fixed i,
    fun i ↦ ⟨hac.1 i,hac.2 i⟩,?_,?_,?_⟩
  · intro i
    filter_upwards [(hac.1 i).ae_differentiableAt,(hac.2 i).ae_differentiableAt] with t hj hh ht
    have hti : t ∈ uIcc a b := by rw [uIcc_of_le hab]; exact ⟨ht.1.le,ht.2.le⟩
    have hJ := (hj hti).hasDerivAt.congr_of_eventuallyEq (heq i t ht).1
    have hH := (hh hti).hasDerivAt.congr_of_eventuallyEq (heq i t ht).2
    exact ⟨hJ,hH⟩
  · exact fun i need _ _ _ hJ hL hp ↦ result_11_10_clause_2_general E.own R i need hJ hL hp
  · intro i θ hθ hθ1 hp
    have hl := log_reserve_ac hab E.mind.activity.σ_pos hθ hθ1 (hac.1 i) (hac.2 i) hp
      (fun _ _ ↦ le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ E.mind.transform.nonneg _))
    exact ⟨hl.1,hl.2.2⟩

/-- The classical transform chain rule, when it exists; no smoothness is
silently added to the almost-everywhere assertion above. -/
theorem transform_chain {ψ I : ℝ → ℝ} {t r p : ℝ}
    (hI : HasDerivAt I r t) (hψ : HasDerivAt ψ p (I t)) :
    HasDerivAt (fun z ↦ ψ (I z)) (p*r) t := hψ.comp t hI

/-- Primitive physical regularity and a continuous returned-input branch
make the complete reference forcing continuous at an interior point. The
binary mode is held only locally; no global input differentiability is used. -/
theorem reference_forcing_continuous {d : MindDriftData (Fin N) n T Λ}
    {H : ℝ≥0} (R : LearningReference d H) (regular : PhysicalCoefficientRegularity d)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) H) (w : ℝ → Fin N → ℝ) (q : Fin N → ℝ)
    (hw : ContinuousAt w t)
    (fixed : ∀ᶠ z in 𝓝 t, R.input z=w z ∧ R.mode z=q) :
    ContinuousAt (learningForcing d H.property R.input R.mode R.path) t := by
  have at_mode := fixed.self_of_nhds
  have hq : ∀ i, q i ∈ ({0,1} : Set ℝ) := by
    rw [← at_mode.2]
    exact R.mode_binary t ⟨ht.1.le,ht.2.le⟩
  have harg : ContinuousAt (fun z ↦ (w z,q,R.path.IccExtend H.property z)) t :=
    hw.prodMk (continuousAt_const.prodMk (R.path.IccExtend H.property).continuous.continuousAt)
  have hc := (assembledDrift_localLipschitz (extendMindData d)
    (extendMindData_regular d regular)).continuous.continuousAt.comp harg
  apply hc.congr_of_eventuallyEq
  filter_upwards [fixed,Ioo_mem_nhds ht.1 ht.2] with z hz hmem
  change assembledDrift d (R.input z) (R.mode z)
    (R.path.IccExtend H.property z)=_
  rw [hz.1,hz.2]
  symm
  apply extendMindData_drift_eq
  · change 0 ≤ w z
    rw [← hz.1]; exact R.input_nonnegative z ⟨hmem.1.le,hmem.2.le⟩
  · exact hq
  · have hp := R.physical ⟨z,hmem.1.le,hmem.2.le⟩
    change ∀ i, 0 ≤ mindTrace (R.path.IccExtend H.property z) i
    rw [show R.path.IccExtend H.property z=R.path ⟨z,hmem.1.le,hmem.2.le⟩ from
      Set.IccExtend_val H.property R.path ⟨z,hmem.1.le,hmem.2.le⟩]
    exact hp.2

/-- SR2's classical branch at a point of continuity of the complete
forcing. The reference equation supplies every state derivative. The joint
drive differential contracts with returned-input velocity and the entire
value-array velocity; the relation term uses full II and trace term D4. -/
theorem classical_rates {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) H)
    (regular : PhysicalCoefficientRegularity d)
    (w : ℝ → Fin N → ℝ) (q : Fin N → ℝ)
    (input_continuous : ContinuousAt w t)
    (fixed : ∀ᶠ z in 𝓝 t, R.input z=w z ∧ R.mode z=q)
    (at_mode : R.input t=w t ∧ R.mode t=q) :
    let st := fun z ↦ R.path.IccExtend H.property z
    let F := assembledDrift d (w t) q (st t)
    (∀ c, HasDerivAt (fun z ↦ st z c) (F c) t) ∧
    (∀ i (D : ℝ × (Fin n → T → ℝ) →L[ℝ] ℝ)
      (Dr : (Λ → ℝ) →L[ℝ] ℝ) du,
      HasFDerivAt (fun z : ℝ × (Fin n → T → ℝ) ↦ d.drive z.1 (q i) z.2)
        D (w t i,mindValue (st t) i) →
      HasFDerivAt d.residue Dr (mindTrace (st t) i) →
      HasDerivAt (fun z ↦ w z i) du t →
      HasDerivAt (R.pathInput w q i)
        (D (du,fun b a ↦ F (.inr (.inr (.inl (i,b,a)))))+
          Dr (fun l ↦ F (.inr (.inr (.inr (i,l)))))+
          ∑ j, (F (.inl (i,j))*mindActivity (st t) j+
            mindRelation (st t) i j*F (.inr (.inl j)))) t) ∧
    (∀ r p : Fin N → ℝ,
      (∀ i, HasDerivAt (R.pathInput w q i) (r i) t) →
      (∀ i, HasDerivAt d.transform.ψ (p i) (R.pathInput w q i t)) →
      (∀ i, HasDerivAt (R.useful i) (p i*r i) t) ∧
      (∀ i, HasDerivAt (R.rest i) (∑ j ∈ Finset.univ.erase i, p j*r j) t)) := by
  intro st F
  have continuous := reference_forcing_continuous R regular t ht w q input_continuous fixed
  have state (c : CoordinateIndex (Fin N) n T Λ) :
      HasDerivAt (fun z ↦ st z c) (F c) t := by
    let f := fun z ↦ learningForcing d H.property R.input R.mode R.path z c
    let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj c
    have hf : IntervalIntegrable f volume 0 H :=
      ⟨proj.integrable_comp R.integrable.1,proj.integrable_comp R.integrable.2⟩
    have hft : IntervalIntegrable f volume 0 t := hf.mono_set (by
      simpa only [uIcc_of_le ht.1.le,
        uIcc_of_le (show (0:ℝ) ≤ (H:ℝ) from H.property)] using
        (Icc_subset_Icc le_rfl ht.2.le : Icc (0:ℝ) t ⊆ Icc 0 (H:ℝ)))
    have hm : StronglyMeasurableAtFilter f (𝓝 t) :=
      AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        hf.1.aestronglyMeasurable (Ioc_mem_nhds ht.1 ht.2)
    have hc : ContinuousAt f t := (continuous_apply c).continuousAt.comp continuous
    have hd := (intervalIntegral.integral_hasDerivAt_right hft hm hc).const_add (R.start.val c)
    have he : f t=F c := by simp only [f,learningForcing,at_mode.1,at_mode.2,F,st]
    rw [he] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with z hz
    exact learningReference_integral R c ⟨hz.1.le,hz.2.le⟩
  refine ⟨state,?_,?_⟩
  · intro i D Dr du hD hDr hdu
    have hv : HasDerivAt (fun z ↦ mindValue (st z) i)
        (fun b a ↦ F (.inr (.inr (.inl (i,b,a))))) t :=
      hasDerivAt_pi.mpr fun b ↦ hasDerivAt_pi.mpr fun a ↦ state _
    have hr : HasDerivAt (fun z ↦ mindTrace (st z) i)
        (fun l ↦ F (.inr (.inr (.inr (i,l))))) t :=
      hasDerivAt_pi.mpr fun l ↦ state _
    have drive := hD.comp_hasDerivAt t (hdu.prodMk hv)
    have sum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (state (.inl (i,j))).mul (state (.inr (.inl j)))
    exact (drive.add (hDr.comp_hasDerivAt t hr)).add sum
  · intro r p raw transform
    constructor
    · intro i
      apply ((transform i).comp t (raw i)).congr_of_eventuallyEq
      filter_upwards [fixed] with z hz
      exact R.useful_eq_path hz i
    · intro i
      apply ((HasDerivAt.fun_sum (u := Finset.univ.erase i)
        (fun j _ ↦ (transform j).comp t (raw j))).const_add d.activity.σ).congr_of_eventuallyEq
      filter_upwards [fixed] with z hz
      exact R.rest_eq_path hz i

end
end MindFormal.ResponsiveConsequences
