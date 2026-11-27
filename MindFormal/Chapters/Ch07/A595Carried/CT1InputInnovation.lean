import MindFormal.Chapters.Ch07.A595Carried.CT1FeaturePulse
import MindFormal.Chapters.Ch07.A595Carried.CT1ProbeInnovation

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set MeasureTheory CoholdingExample ConceptPreparation AccessibleOutcome Filter
open scoped NNReal BigOperators

variable {N : ℕ}
namespace ControlledBank
variable {P : Parameters} {H : ℝ≥0} {S : PhysicalState N 1 Unit Unit}
    {x u : ℝ → Fin N → ℝ} (B : ControlledBank P H S x u)

def fullPath : C(HorizonTime H,State N) :=
  ⟨fun t ↦ B.state t,B.continuous.comp continuous_subtype_val⟩

theorem input_innovation_coordinate (e : ℝ) (E : PhysicalCouplingData H N 1 Unit Unit)
    (hE : E.data=coefficients N P e) (hS : E.start=S)
    (hu : ∀ t ∈ Icc (0 : ℝ) H,E.world.input (emptyHistory (Fin N)) t=u t)
    (t : HorizonTime H) (c : CoordinateIndex (Fin N) 1 Unit Unit) :
    referenceInnovation E B.fullPath (fun t ↦ B.physical t t.property) t c=
      B.state t c-S.val c-
        ∫ s in (0 : ℝ)..(t : ℝ),assembledDrift (coefficients N P e) (u s) 0 (B.state s) c := by
  have hq := quietForcing_integrable E B.fullPath (fun t ↦ B.physical t t.property)
  have hsub : uIcc (0 : ℝ) (t : ℝ) ⊆ uIcc 0 (H : ℝ) := by
    rw [uIcc_of_le t.property.1,uIcc_of_le H.coe_nonneg]
    exact Icc_subset_Icc le_rfl t.property.2
  have hi := (ContinuousLinearMap.proj c : State N →L[ℝ] ℝ).intervalIntegral_comp_comm
    (μ := volume) (hq.mono_set hsub)
  change (∫ s in (0 : ℝ)..(t : ℝ),quietForcing E B.fullPath s c)=
    (∫ s in (0 : ℝ)..(t : ℝ),quietForcing E B.fullPath s) c at hi
  change (B.state t-E.start.val-(∫ s in (0 : ℝ)..(t : ℝ),quietForcing E B.fullPath s)) c=_
  simp only [Pi.sub_apply,hS]
  rw [← hi]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le t.property.1] at hs
  have hsH : s ∈ Icc (0 : ℝ) H := ⟨hs.1,hs.2.trans t.property.2⟩
  dsimp only [quietForcing]
  rw [show B.fullPath.IccExtend H.coe_nonneg s=B.fullPath ⟨s,hsH⟩ from
    Set.IccExtend_val H.coe_nonneg B.fullPath ⟨s,hsH⟩,hE,hu s hsH]
  rfl

def inputForcing (t : ℝ) : State N :=
  assembledDrift (extendMindData (coefficients N P 1)) (u t) 0 (B.state t)

theorem inputForcing_continuous (hu : Continuous u) : Continuous B.inputForcing :=
  (assembledDrift_localLipschitz (extendMindData (coefficients N P 1))
    (extendMindData_regular _ (coefficientRegular N P))).continuous.comp
      (hu.prodMk (continuous_const.prodMk B.continuous))

theorem inputForcing_eq (e : ℝ) (hu : ∀ t ∈ Icc (0 : ℝ) H,∀ i,0 ≤ u t i)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) :
    B.inputForcing t=assembledDrift (coefficients N P e) (u t) 0 (B.state t) := by
  exact extendMindData_drift_eq (coefficients N P e) (u t) 0 (B.state t)
    (hu t ht) (fun _ ↦ by simp) (B.physical t ht).2

def inputActivityControl (i : Fin N) (t : ℝ) : ℝ :=
  x t i-x 0 i-∫ s in (0 : ℝ)..t,B.inputForcing s (.inr (.inl i))

def inputRawControl : Sources N → ℝ → ℝ
  | .inl _ => fun _ ↦ 0
  | .inr (.inl i) => B.inputActivityControl i
  | .inr (.inr _) => fun _ ↦ 0

theorem inputRawControl_zero (j : Sources N) : B.inputRawControl j 0=0 := by
  rcases j with ij | (i | iba) <;> simp [inputRawControl,inputActivityControl]

theorem inputActivityControl_ac (hu : Continuous u) {L : ℝ≥0}
    (hx : ∀ i,LipschitzWith L (fun t ↦ x t i)) (i : Fin N) :
    AbsolutelyContinuousOnInterval (B.inputActivityControl i) 0 (H : ℝ) := by
  have hf := (continuous_apply (.inr (.inl i))).comp (B.inputForcing_continuous hu)
  have hs : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ x 0 i) 0 (H : ℝ) := ac_const_of _
  exact ((hx i).lipschitzOnWith.absolutelyContinuousOnInterval.sub hs).sub
    ((hf.intervalIntegrable 0 (H : ℝ)).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)

theorem inputActivityControl_memLp (hu : Continuous u) {L : ℝ≥0}
    (hx : ∀ i,LipschitzWith L (fun t ↦ x t i)) (i : Fin N) :
    MemLp (deriv (B.inputActivityControl i)) 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ))) := by
  let μ := volume.restrict (Ioc (0 : ℝ) (H : ℝ))
  have hf := (continuous_apply (.inr (.inl i))).comp (B.inputForcing_continuous hu)
  have hd : deriv (B.inputActivityControl i)=ᵐ[μ]
      fun t ↦ deriv (fun t ↦ x t i) t-B.inputForcing t (.inr (.inl i)) := by
    have ha := (hx i).lipschitzOnWith.absolutelyContinuousOnInterval (a := 0) (b := (H : ℝ))
    have hdiff : ∀ᵐ t ∂μ,DifferentiableAt ℝ (fun t ↦ x t i) t := by
      apply (ae_restrict_iff' measurableSet_Ioc).mpr
      filter_upwards [ha.ae_differentiableAt] with t ht hI
      exact ht (by rw [uIcc_of_le H.coe_nonneg]; exact ⟨hI.1.le,hI.2⟩)
    filter_upwards [hdiff] with t ht
    exact (((ht.hasDerivAt.sub_const (x 0 i)).sub (hf.integral_hasStrictDerivAt 0 t).hasDerivAt).deriv)
  have hdx : MemLp (deriv (fun t ↦ x t i)) 2 μ := by
    apply memLp_of_bounded (a := -(L : ℝ)) (b := (L : ℝ)) _
      (measurable_deriv _).aestronglyMeasurable 2
    exact Eventually.of_forall fun t ↦ abs_le.mp
      (by simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (x₀ := t) (hx i))
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  have hflp : MemLp (fun t ↦ B.inputForcing t (.inr (.inl i))) 2 μ := by
    apply memLp_of_bounded (a := -M) (b := M) _ hf.aestronglyMeasurable 2
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards [] with t ht
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hM t ⟨ht.1.le,ht.2⟩)
  exact (memLp_congr_ae hd).mpr (hdx.sub hflp)

theorem inputRawControl_ac (hu : Continuous u) {L : ℝ≥0}
    (hx : ∀ i,LipschitzWith L (fun t ↦ x t i)) (j : Sources N) :
    AbsolutelyContinuousOnInterval (B.inputRawControl j) 0 (H : ℝ) := by
  rcases j with ij | (i | iba)
  · exact ac_const_of _
  · exact B.inputActivityControl_ac hu hx i
  · exact ac_const_of _

theorem inputRawControl_memLp (hu : Continuous u) {L : ℝ≥0}
    (hx : ∀ i,LipschitzWith L (fun t ↦ x t i)) (j : Sources N) :
    MemLp (deriv (B.inputRawControl j)) 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ))) := by
  have hz : deriv (fun _ : ℝ ↦ (0 : ℝ))=fun _ ↦ 0 := funext fun t ↦ deriv_const t 0
  rcases j with ij | (i | iba)
  · simpa only [inputRawControl,hz] using
      (memLp_const (0 : ℝ) (p := 2) (μ := volume.restrict (Ioc (0 : ℝ) (H : ℝ))))
  · exact B.inputActivityControl_memLp hu hx i
  · simpa only [inputRawControl,hz] using
      (memLp_const (0 : ℝ) (p := 2) (μ := volume.restrict (Ioc (0 : ℝ) (H : ℝ))))

theorem inputRawControl_nonactivity (j : Sources N) (hj : j ∉ activityCoordinates N) :
    B.inputRawControl j=fun _ ↦ 0 := by
  rcases j with ij | (i | iba)
  · rfl
  · exact (hj (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)).elim
  · rfl

theorem input_innovation (e : ℝ) (E : PhysicalCouplingData H N 1 Unit Unit)
    (hE : E.data=coefficients N P e) (hS : E.start=S)
    (hu : ∀ t ∈ Icc (0 : ℝ) H,E.world.input (emptyHistory (Fin N)) t=u t)
    (hU : ∀ t ∈ Icc (0 : ℝ) H,∀ i,0 ≤ u t i) (t : HorizonTime H) :
    referenceInnovation E B.fullPath (fun t ↦ B.physical t t.property) t=
      noisyInclusion (fun j ↦ B.inputRawControl j t) := by
  funext c
  rw [B.input_innovation_coordinate e E hE hS hu]
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩))
  · change mindRelation (B.state t) i j-mindRelation S.val i j-(_)=0
    rw [B.native_relation_equation e t i j]
    ring
  · change mindActivity (B.state t) i-mindActivity S.val i-(_)=B.inputActivityControl i t
    have hs : mindActivity S.val i=x 0 i := by rw [← B.initial,B.activity]
    rw [B.activity,hs,inputActivityControl]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.property.1] at hs
    dsimp only
    rw [B.inputForcing_eq e hU ⟨hs.1,hs.2.trans t.property.2⟩]
  · change mindValue (B.state t) i b a-mindValue S.val i b a-(_)=0
    rw [B.native_value_equation e t i b a]
    ring
  · cases l
    change mindTrace (B.state t) i ()-mindTrace S.val i ()-(_)=0
    rw [B.native_trace_equation e t i]
    ring

end ControlledBank
end
end MindFormal.A595Carried.CT1
