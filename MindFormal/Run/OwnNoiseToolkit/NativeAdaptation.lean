import MindFormal.Run.WorldProcess
import MindFormal.Run.NativeWriterKernel
set_option linter.style.header false

/-! Progressiveness of the actual history-dependent input, state and common
gain. The record inserted into the world is restricted to the same information
horizon before composition. No adapted endogenous input is assumed. -/
namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

theorem constructed_input_progressive (S : PhysicalNoiseData Ω N n T Λ J 𝒩) :
    Progressive S.filtration (fun t ω ↦ (S.globalData ω).input t) := by
  intro H
  have hh := (measurable_pi_apply false).comp
    ((physicalBrownian_adapted_stopping S).2.1 H)
  have hm := causalWorld_compact_input_measurable S.μ S.filtration S.world S.causal H
  have hg := S.filtration.mono (show (0 : ℝ≥0) ≤ H from bot_le) _
    (physicalBrownian_good_measurable S)
  have hread : Measurable[((S.filtration H).prod (inferInstance : MeasurableSpace
      {h : FiniteActionHistory (Fin N) // ChronologicalHistory h})).prod
      (inferInstance : MeasurableSpace (HorizonTime (H : ℝ)))] (fun p :
      (Ω × {h : FiniteActionHistory (Fin N) // ChronologicalHistory h}) ×
        HorizonTime (H : ℝ) ↦
      (S.globalData p.1.1).read p.2 (actionPast p.2 p.1.2.val)) := by
    let : MeasurableSpace Ω := S.filtration H
    exact Measurable.ite (hg.preimage measurable_fst.fst) hm measurable_const
  let embed : Iic H → HorizonTime (H : ℝ) := fun t ↦ ⟨t.val, t.val.property, t.property⟩
  have he : Measurable embed :=
    (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
  have hf := by
    let : MeasurableSpace Ω := S.filtration H
    exact hread.comp ((measurable_snd.prodMk (hh.comp measurable_snd)).prodMk
      (he.comp measurable_fst))
  apply Measurable.stronglyMeasurable
  convert hf using 1
  funext p
  change (S.globalData p.2).input (p.1.val : ℝ) =
    (S.globalData p.2).read (p.1.val : ℝ)
      (actionPast (p.1.val : ℝ) (((S.globalData p.2).toFinite H).coupledHistory false).val)
  rw [physicalGlobal_input_eq _ H p.1.val ⟨p.1.val.coe_nonneg, p.1.property⟩]
  simp only [PhysicalWorld.input, PhysicalGlobalData.toFinite,
    max_eq_left p.1.val.coe_nonneg]

theorem constructed_state_progressive (S : PhysicalNoiseData Ω N n T Λ J 𝒩) :
    Progressive S.filtration (fun t ω ↦ (S.globalData ω).state t) := by
  intro H
  have hm := (physicalBrownian_adapted_stopping S).2.2.1 H
  have hs := by
    let : MeasurableSpace Ω := S.filtration H
    exact (measurable_subtype_coe.comp hm).stronglyMeasurable
  convert hs using 1
  funext p
  change ((S.globalData p.2).path (p.1.val : ℝ).toNNReal).val = _
  rw [Real.toNNReal_coe]
  rfl

theorem constructed_gain_progressive (S : PhysicalNoiseData Ω N n T Λ J 𝒩) :
    Progressive S.filtration (fun t ω ↦ (S.globalData ω).gain t) := by
  intro H
  have hu := (constructed_input_progressive S H).measurable
  have hs := (constructed_state_progressive S H).measurable
  have hc := (extended_gain_continuous S.data S.regular).measurable
  have hi := (constructed_input_physical S).1
  have hg := by
    let : MeasurableSpace Ω := S.filtration H
    exact (hc.comp (hu.prodMk hs)).stronglyMeasurable
  convert hg using 1
  funext p
  symm
  exact extendMindData_gain_eq S.data _ _
    (hi p.1.val p.2)
    (fun i ↦ ((S.globalData p.2).realPath p.1.val).property.2 i)

theorem constructed_activity_progressive (S : PhysicalNoiseData Ω N n T Λ J 𝒩)
    (i : Fin N) : Progressive S.filtration (fun t ω ↦ (S.globalData ω).x t i) := by
  intro H
  have hs := (constructed_state_progressive S H).measurable
  have hm := by
    let : MeasurableSpace Ω := S.filtration H
    exact ((measurable_pi_apply (.inr (.inl i))).comp hs).stronglyMeasurable
  exact hm

theorem constructed_presence_progressive (S : PhysicalNoiseData Ω N n T Λ J 𝒩)
    (i : Fin N) : Progressive S.filtration (fun t ω ↦ (S.globalData ω).p t i) := by
  intro H
  have hs := (constructed_state_progressive S H).measurable
  have hp := (extendMindData_regular S.data S.regular).presence.continuous.measurable
  have htr : Measurable (fun s : MindState (Fin N) n T Λ ↦ mindTrace s i) := by
    exact measurable_pi_iff.mpr fun l ↦ measurable_pi_apply
      (.inr (.inr (.inr (i,l))) : CoordinateIndex (Fin N) n T Λ)
  have hm := by
    let : MeasurableSpace Ω := S.filtration H
    exact (hp.comp (htr.comp hs)).stronglyMeasurable
  convert hm using 1
  funext p
  change S.data.presence (mindTrace ((S.globalData p.2).state p.1.val) i) =
    S.data.presence (positiveVector (mindTrace ((S.globalData p.2).state p.1.val) i))
  apply congrArg S.data.presence
  symm
  apply positiveVector_properties.2.2.2
  exact ((S.globalData p.2).realPath p.1.val).property.2 i


end
end MindFormal
