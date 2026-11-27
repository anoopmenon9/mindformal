import MindFormal.Example.CompanionExchange.MeanSupportGlobal
import MindFormal.Example.CompanionExchange.MeanSupportProjection
import MindFormal.Tools.CompanionExchange.IndependentPresence

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionExchange.MeanSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal Topology

def closedX (w : SubsystemBank) : C(ℝ, ℝ) :=
  ⟨fun t ↦ mindActivity ((closedGlobal w).state t) 0,
    (continuous_apply _).comp (closedGlobal w).state.continuous⟩

def closedR (w : SubsystemBank) : C(ℝ, ℝ) :=
  ⟨fun t ↦ mindTrace ((closedGlobal w).state t) 0 (),
    (continuous_apply _).comp (closedGlobal w).state.continuous⟩

theorem closedR_nonneg (w : SubsystemBank) (t : ℝ) : 0 ≤ closedR w t :=
  ((closedGlobal w).realPath t).property.2 0 ()

theorem closed_state_nonpos (w : SubsystemBank) {t : ℝ} (ht : t ≤ 0) :
    (closedGlobal w).state t = 0 := by
  have he : (closedGlobal w).state t = (closedGlobal w).state 0 := by
    change ((closedGlobal w).path t.toNNReal).val =
      ((closedGlobal w).path (0 : ℝ).toNNReal).val
    rw [Real.toNNReal_of_nonpos ht, Real.toNNReal_zero]
  exact he.trans (physicalGlobal_state_zero (closedGlobal w))

theorem closedR_derivative (w : SubsystemBank) (t : ℝ) :
    HasDerivAt (closedR w) (closedX w t - closedR w t) t := by
  have hneg (ht : t ≤ 0) : closedX w t - closedR w t = 0 := by
    simp [closedX, closedR, closed_state_nonpos w ht, mindActivity, mindTrace]
  have hl (ht : t ≤ 0) : HasDerivWithinAt (closedR w)
      (closedX w t - closedR w t) (Iic 0) t := by
    rw [hneg ht]
    apply (hasDerivWithinAt_const t (Iic 0) (0 : ℝ)).congr_of_mem _ ht
    intro s hs
    simp [closedR, closed_state_nonpos w hs, mindTrace]
  have hr (ht : 0 ≤ t) : HasDerivWithinAt (closedR w)
      (closedX w t - closedR w t) (Ici 0) t := by
    have hd := physicalGlobal_trace_derivative (closedGlobal w) t ht 0 ()
    change HasDerivWithinAt (closedR w)
      (1 * (closedX w t - closedR w t)) (Ici 0) t at hd
    simpa only [one_mul] using hd
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact (hl ht.le).hasDerivAt (Iic_mem_nhds ht)
  · have hu := (hl le_rfl).union (hr le_rfl)
    rw [Iic_union_Ici] at hu
    exact hu.hasDerivAt (by simp)
  · exact (hr ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem closed_denom_ne (w : SubsystemBank) (t : ℝ) : 1 + closedR w t ≠ 0 := by
  have := closedR_nonneg w t
  positivity

def closedP (w : SubsystemBank) : C(ℝ, ℝ) :=
  ⟨fun t ↦ closedR w t / (1 + closedR w t),
    closedR w |>.continuous.div (continuous_const.add (closedR w).continuous)
      (closed_denom_ne w)⟩

def closedDP (w : SubsystemBank) : C(ℝ, ℝ) :=
  ⟨fun t ↦ (closedX w t - closedR w t) / (1 + closedR w t) ^ 2,
    ((closedX w).continuous.sub (closedR w).continuous).div
      ((continuous_const.add (closedR w).continuous).pow 2)
      (fun t ↦ pow_ne_zero _ (closed_denom_ne w t))⟩

theorem closedP_derivative (w : SubsystemBank) (t : ℝ) :
    HasDerivAt (closedP w) (closedDP w t) t := by
  have hd := (closedR_derivative w t).div
    ((closedR_derivative w t).const_add 1) (closed_denom_ne w t)
  have he : (((closedX w t - closedR w t) * (1 + closedR w t) -
      closedR w t * (closedX w t - closedR w t)) / (1 + closedR w t) ^ 2) =
      closedDP w t := by
    dsimp only [closedDP, ContinuousMap.coe_mk]
    congr 1
    ring
  rw [he] at hd
  exact hd

theorem closedP_bounds (w : SubsystemBank) (t : ℝ) : closedP w t ∈ Icc (0 : ℝ) 1 := by
  have hr := closedR_nonneg w t
  change 0 ≤ closedR w t / (1 + closedR w t) ∧
    closedR w t / (1 + closedR w t) ≤ 1
  exact ⟨div_nonneg hr (by positivity), (div_le_one (by positivity)).mpr (by linarith)⟩

def closedPresence (H : ℝ≥0) (w : SubsystemBank) : C1Presence H :=
  ⟨(closedP w, closedDP w), closedP_derivative w, fun t _ ↦ closedP_bounds w t⟩

theorem closedPresence_measurable (H : ℝ≥0) : Measurable (closedPresence H) := by
  have hx (t : ℝ) : Measurable (fun w ↦ closedX w t) :=
    (measurable_pi_apply (.inr (.inl (0 : Fin 1)) : Coord)).comp
      (f := fun w ↦ (closedGlobal w).state t)
      ((ContinuousMap.measurable_eval t).comp (closedGlobal_state_measurable))
  have hr (t : ℝ) : Measurable (fun w ↦ closedR w t) :=
    (measurable_pi_apply (.inr (.inr (.inr (0,()))) : Coord)).comp
      (f := fun w ↦ (closedGlobal w).state t)
      ((ContinuousMap.measurable_eval t).comp (closedGlobal_state_measurable))
  apply Measurable.subtype_mk
  apply Measurable.prodMk
  · apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (hr t).div (measurable_const.add (hr t))
  · apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact ((hx t).sub (hr t)).div ((measurable_const.add (hr t)).pow_const 2)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {singular : Bool} {B : Coord → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {r : PrimitiveGroup.NativeContinuation (group singular) hB}

/-- Identification on the entire horizon, including both endpoints. -/
theorem native_subsystem_global (L : r.Regulator) (H : ℝ≥0) : ∀ᵐ ω ∂μ,
    ∀ t : ℝ, ∀ _ht : t ∈ Icc 0 (H : ℝ),
      eraseValues (r.path () t.toNNReal ω) =
        (closedGlobal (originalSubsystem hB ω)).state t := by
  filter_upwards [native_projection L H] with ω he t ht
  have hp := congrArg (fun x ↦ x ⟨t, ht⟩) he
  have hg := physicalGlobal_path_eq (closedGlobal (originalSubsystem hB ω)) H
    ⟨t, ht.1⟩ ht.2
  rw [closedGlobal_finite] at hg
  have ht' : t.toNNReal = (⟨t, ht.1⟩ : ℝ≥0) := by
    ext
    exact Real.coe_toNNReal t ht.1
  change eraseValues (r.path () (⟨t, ht.1⟩ : ℝ≥0) ω) = _ at hp
  change eraseValues (r.path () t.toNNReal ω) =
    ((closedGlobal (originalSubsystem hB ω)).path t.toNNReal).val
  rw [ht']
  exact hp.trans (congrArg Subtype.val hg).symm

end
end MindFormal.CompanionExchange.MeanSupport
