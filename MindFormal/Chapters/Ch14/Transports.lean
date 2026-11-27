import MindFormal.Chapters.Ch14.Identification
import MindFormal.Chapters.Ch13.Requirement
import MindFormal.Run.UnitTransport
import MindFormal.Run.ValueUnits
import MindFormal.Run.ReadRecalibration
set_option linter.style.header false

/-! 07.2 and RP1.4–RP1.5: the preserved and changed quantities of the
actual own runs. No coefficient, run, or observation identity is assumed. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

namespace RevealedChoice
/-- Equal threshold tests have equal requirements, including infinity for
an empty qualifying set. No continuity or attained-infimum premise is needed. -/
theorem requirement_congr {f g : ℝ → ℝ} {a b : ℝ}
    (h : ∀ x, 0 ≤ x → (a ≤ f x ↔ b ≤ g x)) : requirementTop f a = requirementTop g b := by
  have he : {x | 0 ≤ x ∧ a ≤ f x} = {x | 0 ≤ x ∧ b ≤ g x} := by
    ext x
    exact and_congr_right (h x)
  unfold requirementTop scoreRequirement
  rw [he]
/-- The actual support equals its extended expression, since the run's
input and traces are nonnegative and its native focus is binary. -/
theorem inputs_extended (G : PhysicalGlobalData N n T Λ) (t : ℝ) :
    G.J t = assembledInputs (extendMindData G.data) (G.input t) (G.pulse t) (G.state t) :=
  (extendMindData_inputs_eq G.data (G.input t) (G.pulse t) (G.state t)
    (G.input_nonneg t) (G.pulse_mem t) (G.realPath t).property.2).symm

/-- The actual residual equals its extended expression on the physical run. -/
theorem residual_extended (G : PhysicalGlobalData N n T Λ) (t : ℝ) (z : T) :
    assembledResidual G.data (G.input t) (G.state t) z =
      assembledResidual (extendMindData G.data) (G.input t) (G.state t) z :=
  (extendMindData_residual_eq G.data (G.input t) (G.state t)
    (G.input_nonneg t) (G.realPath t).property.2 z).symm

end RevealedChoice

namespace UnitTransport
/-- The requirement is unchanged at every current full value bank. -/
theorem requirement (E : StateExperiment Ω N n T Λ J) (a : ℝ) (ha : 0 < a)
    (v : Fin n → T → ℝ) : Choice.requirement (experiment E a ha) (a⁻¹ • v) =
      Choice.requirement E v := by
  unfold Choice.requirement
  congr 1
  funext x
  simp [physicalReadReal, experiment, DiagonalOwn.experiment, rescale, readArgument,
    smul_smul, ha.ne']

/-- The independently constructed scalar-unit run has the stated fields
at every horizon time: x and r fixed, W multiplied by a, v divided by a. -/
theorem own_fields (E : StateExperiment Ω N n T Λ J) (a : ℝ) (ha : 0 < a) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ≥0, t ≤ E.horizon →
      let G := E.supportHistory ω
      let G' := (experiment E a ha).supportHistory ω
      (∀ i, G'.x t i = G.x t i) ∧ (∀ i, G'.r t i = G.r t i) ∧
      (∀ i j, G'.W t i j = a * G.W t i j) ∧
      (∀ i, G'.v t i = a⁻¹ • G.v t i) := by
  filter_upwards [own_state E a ha] with ω hs t ht
  have h : ((experiment E a ha).supportHistory ω).state t =
      state a ((E.supportHistory ω).state t) := by
    simpa only [PhysicalGlobalData.state, PhysicalGlobalData.realPath,
      ContinuousMap.coe_mk, Real.toNNReal_coe] using hs t ht
  simp only [PhysicalGlobalData.x, PhysicalGlobalData.r, PhysicalGlobalData.W,
    PhysicalGlobalData.v, h, activity_state, trace_state, relation_state, value_state,
    implies_true, and_self]

/-- Raw and transformed support, pool and presence scale together, while
the target, requirement, forecast and whole residual are unchanged. These
are the actual own-history inputs and traces, throughout the horizon. -/
theorem own_quantities (E : StateExperiment Ω N n T Λ J) (a : ℝ) (ha : 0 < a) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ≥0, t ≤ E.horizon →
      let G := E.supportHistory ω
      let G' := (experiment E a ha).supportHistory ω
      (∀ i, rawInput (G'.e t) (G'.residue t) (G'.W t) (G'.x t) i =
        a * rawInput (G.e t) (G.residue t) (G.W t) (G.x t) i) ∧
      (∀ i, G'.J t i = a * G.J t i) ∧
      (experiment E a ha).supportPool ω t = a * E.supportPool ω t ∧
      (∀ i, G'.p t i = a * G.p t i) ∧
      (∀ i, G'.target i t = G.target i t) ∧
      (∀ i, Choice.requirement (experiment E a ha) (G'.v t i) = Choice.requirement E (G.v t i)) ∧
      (∀ b z, (∑ i, G'.p t i * G'.v t i b z) = ∑ i, G.p t i * G.v t i b z) ∧
      (∀ z b, assembledResidual G'.data (G'.input t) (G'.state t) z b =
        assembledResidual G.data (G.input t) (G.state t) z b) := by
  filter_upwards [own_state E a ha, own_fields E a ha, own_input_focus E a ha] with
    ω hs hf hu t ht
  let G := E.supportHistory ω
  let G' := (experiment E a ha).supportHistory ω
  have hS : G'.state t = state a (G.state t) := by
    simpa only [PhysicalGlobalData.state, PhysicalGlobalData.realPath,
      ContinuousMap.coe_mk, Real.toNNReal_coe] using hs t ht
  obtain ⟨hx, hr, hW, hv⟩ := hf t ht
  obtain ⟨hin, hq⟩ := hu t ht
  have hp (i) : G'.p t i = a * G.p t i := by
    change a * E.mind.presence (G'.r t i) = a * E.mind.presence (G.r t i)
    rw [hr i]
  have hraw (i) : rawInput (G'.e t) (G'.residue t) (G'.W t) (G'.x t) i =
      a * rawInput (G.e t) (G.residue t) (G.W t) (G.x t) i := by
    have he (j) : G'.e t j = a * G.e t j := by
      change a * E.mind.drive (G'.input t j) (G'.pulse t j) (a • G'.v t j) = _
      rw [hin, hq, hv, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
      rfl
    have hR (j) : G'.residue t j = a * G.residue t j := by
      change a * E.mind.residue (G'.r t j) = a * E.mind.residue (G.r t j)
      rw [hr j]
    simp only [rawInput, he, hR]
    simp only [G, G', hW, hx, Finset.mul_sum, mul_add, mul_assoc]
  have hJ (i) : G'.J t i = a * G.J t i := by
    change a * E.mind.transform.ψ
      (rawInput (G'.e t) (G'.residue t) (G'.W t) (G'.x t) i / a) =
        a * E.mind.transform.ψ (rawInput (G.e t) (G.residue t) (G.W t) (G.x t) i)
    rw [hraw, mul_div_cancel_left₀ _ ha.ne']
  have htarg (i) : G'.target i t = G.target i t := by
    change normalizedTarget (a * E.mind.activity.σ) E.mind.activity.g (G'.J t) i = _
    rw [funext hJ, SupportRead.scale_target ha.ne']
    rfl
  dsimp only [G, G'] at hp
  refine ⟨hraw, hJ, ?_, hp, htarg, ?_, ?_, ?_⟩
  · change pool (a * E.mind.activity.σ) (G'.J t) = a * pool E.mind.activity.σ (G.J t)
    simp only [pool, hJ, Finset.mul_sum, mul_add]
  · intro i
    rw [hv, requirement]
  · intro b z
    apply Finset.sum_congr rfl
    intro i _
    simp only [hp, hv, Pi.smul_apply, smul_eq_mul]
    field_simp [ha.ne']
  · intro z b
    rw [← extendMindData_residual_eq G'.data (G'.input t) (G'.state t)
      (G'.input_nonneg t) (G'.realPath t).property.2 z,
      ← extendMindData_residual_eq G.data (G.input t) (G.state t)
      (G.input_nonneg t) (G.realPath t).property.2 z, hin, hS]
    exact residual E.admission a ha (G.input t) (G.state t) z b

/-- A scalar multiple agrees with its original relation read exactly at
unit scale or at zero. The same statement for value reads uses the inverse. -/
theorem read_unchanged_iff (a z : ℝ) : a * z = z ↔ a = 1 ∨ z = 0 := by
  constructor
  · intro h
    have : (a - 1) * z = 0 := by nlinarith
    simpa [sub_eq_zero] using mul_eq_zero.mp this
  · rintro (rfl | rfl) <;> simp

/-- Positive hidden units agree on a value coordinate only at unit scale
or a zero value. -/
theorem value_unchanged_iff (a z : ℝ) : a⁻¹ * z = z ↔ a = 1 ∨ z = 0 := by
  rw [read_unchanged_iff, inv_eq_one]

/-- On the actual two runs, a relation or value coordinate agrees exactly
at unit scale or where that original coordinate vanishes. -/
theorem own_hidden_reads (E : StateExperiment Ω N n T Λ J) (a : ℝ) (ha : 0 < a) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ≥0, t ≤ E.horizon →
      let G := E.supportHistory ω
      let G' := (experiment E a ha).supportHistory ω
      (∀ i j, G'.W t i j = G.W t i j ↔ a = 1 ∨ G.W t i j = 0) ∧
      (∀ i b z, G'.v t i b z = G.v t i b z ↔ a = 1 ∨ G.v t i b z = 0) := by
  filter_upwards [own_fields E a ha] with ω hf t ht
  obtain ⟨_, _, hW, hv⟩ := hf t ht
  constructor
  · intro i j
    rw [hW, read_unchanged_iff]
  · intro i b z
    rw [hv]
    exact value_unchanged_iff a _

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- Positive pool floor makes a nonunit RP1.4 instance different. -/
theorem instance_ne {I : EquationInstance N n T Λ J} (a : ℝ) (ha : 0 < a)
    (hne : a ≠ 1) : rescale I a ha ≠ I := by
  intro h
  have he := congrArg (fun K : EquationInstance N n T Λ J ↦ K.activity.σ) h
  exact hne ((read_unchanged_iff a I.activity.σ).mp he |>.resolve_right I.activity.σ_pos.ne')

/-- Every complete timed record law is preserved at every experiment. -/
theorem complete_record_law (E : StateExperiment Ω N n T Λ J) (a : ℝ) (ha : 0 < a) :
    RevealedChoice.completeRecordLaw (experiment E a ha) = RevealedChoice.completeRecordLaw E := by
  apply Measure.map_congr
  filter_upwards [own_records E a ha] with ω h
  funext c k
  exact h E.horizon le_rfl c k

/-- Even the joint law including every activity time is preserved. -/
theorem activity_record_law (E : StateExperiment Ω N n T Λ J) (a : ℝ) (ha : 0 < a) :
    RevealedChoice.activityRecordLaw (experiment E a ha) = RevealedChoice.activityRecordLaw E := by
  apply Measure.map_congr
  filter_upwards [own_records E a ha, own_fields E a ha] with ω hr hs
  apply Prod.ext
  · funext t i
    exact (hs ⟨t, t.property.1⟩ t.property.2).1 i
  · funext c k
    exact hr E.horizon le_rfl c k
end UnitTransport

namespace ValueUnits
/-- Every kind can have its own units; the current requirement is fixed. -/
theorem requirement (E : StateExperiment Ω N n T Λ J) (h : Fin n → ℝ)
    (hh : ∀ b, 0 < h b) (v : Fin n → T → ℝ) :
    Choice.requirement (experiment E h hh) (values h v) = Choice.requirement E v := by
  unfold Choice.requirement
  congr 1
  funext x
  simp only [physicalReadReal, experiment, DiagonalOwn.experiment, rescale,
    ContinuousMap.comp_apply, readArgument, ContinuousMap.coe_mk, values_inv (fun b ↦ (hh b).ne')]

/-- RP1.5 fixes x, r and W and scales each actual value kind separately. -/
theorem own_fields (E : StateExperiment Ω N n T Λ J) (h : Fin n → ℝ) (hh : ∀ b, 0 < h b) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ≥0, t ≤ E.horizon →
      let G := E.supportHistory ω
      let G' := (experiment E h hh).supportHistory ω
      (∀ i, G'.x t i = G.x t i) ∧ (∀ i, G'.r t i = G.r t i) ∧
      G'.W t = G.W t ∧ (∀ i, G'.v t i = values h (G.v t i)) := by
  filter_upwards [own_state E h hh] with ω hs t ht
  have hS : ((experiment E h hh).supportHistory ω).state t =
      state h ((E.supportHistory ω).state t) := by
    simpa only [PhysicalGlobalData.state, PhysicalGlobalData.realPath,
      ContinuousMap.coe_mk, Real.toNNReal_coe] using hs t ht
  simp only [PhysicalGlobalData.x, PhysicalGlobalData.r, PhysicalGlobalData.W,
    PhysicalGlobalData.v, hS, activity_state, trace_state, relation_state, value_state,
    implies_true, and_self]

/-- The own forecast and residual carry the kind diagonal, and the actual
nonconstant gain, target, support and requirement are preserved. -/
theorem own_quantities (E : StateExperiment Ω N n T Λ J) (h : Fin n → ℝ) (hh : ∀ b, 0 < h b) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ≥0, t ≤ E.horizon →
      let G := E.supportHistory ω
      let G' := (experiment E h hh).supportHistory ω
      G'.J t = G.J t ∧ (∀ i, G'.p t i = G.p t i) ∧
      (∀ i, G'.target i t = G.target i t) ∧
      (∀ i, Choice.requirement (experiment E h hh) (G'.v t i) = Choice.requirement E (G.v t i)) ∧
      (∀ b z, (∑ i, G'.p t i * G'.v t i b z) = h b * ∑ i, G.p t i * G.v t i b z) ∧
      (∀ z b, assembledResidual G'.data (G'.input t) (G'.state t) z b =
        h b * assembledResidual G.data (G.input t) (G.state t) z b) ∧ G'.gain t = G.gain t := by
  filter_upwards [own_state E h hh, own_fields E h hh, own_input_focus E h hh] with
    ω hs hf hu t ht
  let G := E.supportHistory ω
  let G' := (experiment E h hh).supportHistory ω
  have hS : G'.state t = state h (G.state t) := by
    simpa only [PhysicalGlobalData.state, PhysicalGlobalData.realPath,
      ContinuousMap.coe_mk, Real.toNNReal_coe] using hs t ht
  obtain ⟨hx, hr, hW, hv⟩ := hf t ht
  obtain ⟨hin, hq⟩ := hu t ht
  have hp (i) : G'.p t i = G.p t i := by
    change E.mind.presence (G'.r t i) = E.mind.presence (G.r t i)
    rw [hr i]
  have hJ : G'.J t = G.J t := by
    rw [RevealedChoice.inputs_extended G', RevealedChoice.inputs_extended G]
    rw [hin, hq, hS]
    exact inputs E.mind h (fun b ↦ (hh b).ne') _ _ _
  have hδ (z b) : assembledResidual G'.data (G'.input t) (G'.state t) z b =
      h b * assembledResidual G.data (G.input t) (G.state t) z b := by
    rw [RevealedChoice.residual_extended G', RevealedChoice.residual_extended G]
    rw [hin, hS]
    exact residual E.mind h _ _ _ _
  dsimp only [G, G'] at hp
  refine ⟨hJ, hp, ?_, ?_, ?_, hδ, ?_⟩
  · intro i
    change normalizedTarget E.mind.activity.σ E.mind.activity.g (G'.J t) i = _
    rw [hJ]
    rfl
  · intro i
    rw [hv, requirement]
  · intro b z
    simp only [hp, hv, values, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · change E.mind.gain (fun z b ↦ (h b)⁻¹ * |assembledResidual G'.data _ _ z b|) = _
    congr 1
    funext z b
    rw [hδ, abs_mul, abs_of_pos (hh b)]
    field_simp [(hh b).ne']
    rfl

/-- A changed value-kind unit is visible in that value read precisely
when its actual coordinate is nonzero. -/
theorem own_hidden_reads (E : StateExperiment Ω N n T Λ J) (h : Fin n → ℝ)
    (hh : ∀ b, 0 < h b) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ≥0, t ≤ E.horizon → ∀ i b z,
      ((experiment E h hh).supportHistory ω).v t i b z = (E.supportHistory ω).v t i b z ↔
        h b = 1 ∨ (E.supportHistory ω).v t i b z = 0 := by
  filter_upwards [own_fields E h hh] with ω hf t ht i b z
  rw [(hf t ht).2.2.2 i]
  exact UnitTransport.read_unchanged_iff (h b) _

/-- RP1.5 preserves the complete timed record law of both clocks. -/
theorem complete_record_law (E : StateExperiment Ω N n T Λ J) (h : Fin n → ℝ)
    (hh : ∀ b, 0 < h b) :
    RevealedChoice.completeRecordLaw (experiment E h hh) = RevealedChoice.completeRecordLaw E := by
  apply Measure.map_congr
  filter_upwards [own_records E h hh] with ω hr
  funext c k
  exact hr E.horizon le_rfl c k

/-- RP1.5 preserves the joint activity-path and complete two-clock law. -/
theorem activity_record_law (E : StateExperiment Ω N n T Λ J) (h : Fin n → ℝ)
    (hh : ∀ b, 0 < h b) :
    RevealedChoice.activityRecordLaw (experiment E h hh) = RevealedChoice.activityRecordLaw E := by
  apply Measure.map_congr
  filter_upwards [own_records E h hh, own_fields E h hh] with ω hr hs
  apply Prod.ext
  · funext t i
    exact (hs ⟨t, t.property.1⟩ t.property.2).1 i
  · funext c k
    exact hr E.horizon le_rfl c k
end ValueUnits
end
end MindFormal
