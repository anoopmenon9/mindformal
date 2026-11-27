import MindFormal.Run.NativeHeldFocus
import MindFormal.Run.PhysicalGlobalEquations

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness
noncomputable section
open Set Filter Topology
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Change the native awareness instrument and solve both native clocks
again. The entering state, complete drift, causal world and original driver
are literally preserved. -/
def withReadBar (R : PhysicalGlobalData N n T Λ) (α : ℝ) : PhysicalGlobalData N n T Λ :=
  {R with reads := {R.reads with awarenessBar := α}}

theorem initial_attention_quiet (R : PhysicalGlobalData N n T Λ)
    (hq : ∀ i,R.reads.attention (physicalReadState i (R.realPath 0)) < R.reads.attentionBar) :
    ∃ H : ℝ≥0,0 < H ∧ H < 1 ∧
      ∀ t ∈ Icc (0:ℝ) H,∀ i,
        R.reads.attention (physicalReadState i (R.realPath t)) < R.reads.attentionBar := by
  have he : ∀ᶠ t in 𝓝 (0:ℝ),∀ i,
      R.reads.attention (physicalReadState i (R.realPath t)) < R.reads.attentionBar := by
    apply eventually_all.mpr
    intro i
    exact (R.reads.attention.continuous.comp
      ((physicalReadState i).continuous.comp R.realPath.continuous)).continuousAt.eventually
        (eventually_lt_nhds (hq i))
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp he
  let H : ℝ := min (r/2) (1/2)
  have hH : 0 < H := lt_min (half_pos hr) (by norm_num)
  refine ⟨⟨H,hH.le⟩,hH,?_,?_⟩
  · change H < 1
    exact (min_le_right _ _).trans_lt (by norm_num)
  · intro t ht
    apply hball
    simp only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr))

theorem pulse_zero_of_attention_quiet (R : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (hq : ∀ t ∈ Icc (0:ℝ) H,∀ i,
      R.reads.attention (physicalReadState i (R.realPath t)) < R.reads.attentionBar) :
    ∀ t ∈ Icc (0:ℝ) H,R.pulse t=0 := by
  have hn := native_schedule_quiet (R.native H true) (fun t ht _ i ↦ by
    change min (_-_) (_-_) < 0
    exact lt_of_le_of_lt (min_le_right _ _) (sub_neg.mpr (hq t ht i)))
  intro t ht
  funext i
  rw [physicalGlobal_native_focus_field R H t ht i]
  have hp := congrFun (native_schedule_quiet_pulse (R.native H true) hn t) i
  exact hp

/-- On a genuinely quiet initial focus interval, changing the native bar
cannot change the physical continuation. Native output acts, their strict
past returns, and all writers are retained; coupled uniqueness establishes
the equality. No equality of different runs is assumed. -/
theorem withReadBar_state_eq_on_quiet (R : PhysicalGlobalData N n T Λ)
    (α : ℝ) (H : ℝ≥0)
    (hq : ∀ t ∈ Icc (0:ℝ) H,∀ i,
      R.reads.attention (physicalReadState i (R.realPath t)) < R.reads.attentionBar) :
    ∀ t ∈ Icc (0:ℝ) H,(withReadBar R α).state t=R.state t := by
  let D := R.toFinite H
  let E := (withReadBar R α).toFinite H
  let x := D.coupledPath
  have hd := physical_coupled_solution D
  have quietD : ∀ m,((D.observe x true).search m).event=none := by
    apply native_schedule_quiet
    intro t ht _ i
    change min (_-_) (_-_) < 0
    apply lt_of_le_of_lt (min_le_right _ _) (sub_neg.mpr ?_)
    change R.reads.attention (physicalReadState i (x.IccExtend H.coe_nonneg t)) < _
    rw [← physicalGlobal_realPath_eq R H t ht]
    exact hq t ht i
  have quietE : ∀ m,((E.observe x true).search m).event=none := by
    apply native_schedule_quiet
    intro t ht _ i
    change min (_-α) (R.reads.attention
      (physicalReadState i (x.IccExtend H.coe_nonneg t))-R.reads.attentionBar) < 0
    apply lt_of_le_of_lt (min_le_right _ _) (sub_neg.mpr ?_)
    rw [← physicalGlobal_realPath_eq R H t ht]
    exact hq t ht i
  have hx : PhysicalCoupledSolution E x D.coupledHistory := by
    refine ⟨hd.1,?_⟩
    intro c
    cases c with
    | false => exact hd.2 false
    | true =>
      rw [hd.2 true]
      apply Subtype.ext
      funext m
      change (match ((D.observe x true).search m).event with
        | none => emptyActionSlot (Fin N)
        | some p => (p.1,Sum.inl p.2))=
        (match ((E.observe x true).search m).event with
        | none => emptyActionSlot (Fin N)
        | some p => (p.1,Sum.inl p.2))
      rw [quietD m,quietE m]
  have hp := (physical_coupled_unique E x D.coupledHistory hx).2.symm
  intro t ht
  let a : HorizonTime (H:ℝ) := ⟨t,ht⟩
  have he := congrArg (fun p : C(HorizonTime (H:ℝ),PhysicalState N n T Λ) ↦ (p a).val) hp
  change E.response E.coupledHistory a=D.response D.coupledHistory a at he
  rw [physicalGlobal_state_eq (withReadBar R α) H t ht,
    physicalGlobal_state_eq R H t ht]
  change (E.response E.coupledHistory).IccExtend H.coe_nonneg t=
    (D.response D.coupledHistory).IccExtend H.coe_nonneg t
  exact (Set.IccExtend_val H.coe_nonneg _ a).trans
    (he.trans (Set.IccExtend_val H.coe_nonneg _ a).symm)

end
end MindFormal.A641Awareness
