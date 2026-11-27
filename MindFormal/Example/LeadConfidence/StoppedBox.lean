import MindFormal.Example.LeadConfidence.AbsoluteBox
import MindFormal.Tools.NativeTimes
import MindFormal.Run.ReadinessEvents
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The source writer-box exit, expressed by the existing continuous native
hitting construction. It introduces no experiment or certificate interface. -/
def writerExit {Ω D : Type*} [Fintype D] (G : Ω → PhysicalGlobalData N n T Λ)
    (coord : D → CoordinateIndex (Fin N) n T Λ) (cap : D → ℝ) : Ω → WithTop ℝ≥0 :=
  nativeTime (fun t ω c ↦ |(G ω).state t (coord c)|-cap c) (fun _ ↦ 0)

/-- A strict coefficient enclosure excludes the stopped box boundary. Noise
is required only through that boundary, so this does not assume closure. -/
theorem stopped_writer_closure {Ω D : Type*} [Fintype D]
    (G : Ω → PhysicalGlobalData N n T Λ) (ω : Ω)
    (coord : D → CoordinateIndex (Fin N) n T Λ) (hfloor : ∀ c, mindFloor (coord c)=false)
    {H U : ℝ≥0} (hUH : U ≤ H) (F b cap : D → ℝ)
    (hF : ∀ c, 0 ≤ F c) (hb : ∀ c, 0 ≤ b c)
    (coeff : ∀ t ≤ U, (t:WithTop ℝ≥0) ≤ writerExit G coord cap ω →
      (∀ c, |(G ω).state t (coord c)| ≤ cap c) →
      ∀ c, |assembledDrift (G ω).data ((G ω).input t) ((G ω).pulse t)
        ((G ω).state t) (coord c)| ≤ F c)
    (noise : ∀ t ≤ U, (t:WithTop ℝ≥0) ≤ writerExit G coord cap ω →
      ∀ c, |(G ω).driver t (coord c)| ≤ b c)
    (close : ∀ c, |(G ω).state 0 (coord c)|+F c*H+b c < cap c) :
    (U:WithTop ℝ≥0) < writerExit G coord cap ω ∧
      ∀ t ≤ U, ∀ c, |(G ω).state t (coord c)| < cap c ∧
        |(G ω).state t (coord c)-(G ω).state 0 (coord c)| ≤ F c*t+b c := by
  have hc (c : D) : Continuous (fun t : ℝ≥0 ↦ |(G ω).state t (coord c)|-cap c) := by
    apply Continuous.sub _ continuous_const
    exact ((((continuous_apply (coord c)).comp (G ω).state.continuous).comp continuous_subtype_val).abs)
  have hno : (U:WithTop ℝ≥0) < writerExit G coord cap ω := by
    apply lt_of_not_ge
    intro hexit
    have hfin : writerExit G coord cap ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hexit
    obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hrU : r ≤ U := WithTop.coe_le_coe.mp (hr.symm ▸ hexit)
    obtain ⟨c,hc'⟩ := nativeTime_attained hc hr.symm
    have hb' := absolute_writer_closure (G ω) coord hfloor (hrU.trans hUH) F b cap hF hb
      (fun t ht ↦ coeff t (ht.trans hrU) (by rw [← hr]; exact WithTop.coe_le_coe.mpr ht))
      (fun t ht ↦ noise t (ht.trans hrU) (by rw [← hr]; exact WithTop.coe_le_coe.mpr ht)) close r le_rfl c
    exact (not_le_of_gt hb'.1) (sub_nonneg.mp hc')
  refine ⟨hno,absolute_writer_closure (G ω) coord hfloor hUH F b cap hF hb
    (fun t ht ↦ coeff t ht ((WithTop.coe_le_coe.mpr ht).trans hno.le)) ?_ close⟩
  intro t ht
  exact noise t ht ((WithTop.coe_le_coe.mpr ht).trans hno.le)

/-- Adaptation of every original state coordinate makes the writer-box exit
a stopping time on the original completed Brownian filtration. -/
theorem writerExit_stopping {Ω D J : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype D] [Fintype J] (E : StateExperiment Ω N n T Λ J)
    (coord : D → CoordinateIndex (Fin N) n T Λ) (cap : D → ℝ) :
    IsStoppingTime E.ground.filtration (writerExit E.supportHistory coord cap) := by
  apply isStoppingTime_nativeTime
  · intro c t
    have hm := (physicalBrownian_adapted_stopping E.own.data.toPhysicalNoiseData).1 t
    have hcoord : StronglyMeasurable[E.ground.filtration t]
        (fun ω ↦ ((E.supportHistory ω).path t).val (coord c)) :=
      ((measurable_pi_apply (coord c)).comp (measurable_subtype_coe.comp hm)).stronglyMeasurable
    convert (continuous_abs.comp_stronglyMeasurable hcoord).sub (stronglyMeasurable_const (b := cap c)) using 1
    funext ω
    simp [PhysicalGlobalData.state,PhysicalGlobalData.realPath]
  · intro ω c
    exact ((((continuous_apply (coord c)).comp (E.supportHistory ω).state.continuous).comp
      continuous_subtype_val).abs).sub continuous_const
  · exact isStoppingTime_const _ 0

end
end MindFormal.LeadConfidence
