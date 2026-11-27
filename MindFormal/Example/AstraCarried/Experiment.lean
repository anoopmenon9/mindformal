import MindFormal.Example.AstraCarried.Primitives

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! A single own-noise run receives the entire acquisition/blank/practice/
query calendar. A presentation may depend on the strict past native record;
the source's fixed-view consumer uses the action-independent specialization.
Physical arrays and both clocks are never restarted at episode boundaries. -/

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ}

/-- Primitive physical presentation. The time coordinate includes all
acquisition, blank, ramp and read intervals; there is no state reset field. -/
structure Calendar (N : ℕ) where
  input : ℝ → Fin N → ℝ
  measurable : Measurable input
  bound : ℝ≥0
  bounded : ∀ t, ‖input t‖ ≤ bound
  nonnegative : ∀ t i, 0 ≤ input t i

def Calendar.world (C : Calendar N) (hn : 1 ≤ n) (P : Parameters) (e : ℝ)
    (G : EquationGround Ω (Sources N n)) : ConstructedWorld (mind N n hn P e) G where
  world := fun t _ _ ↦ C.input t
  causal := {
    joint := C.measurable.comp (measurable_coe_nnreal_real.comp measurable_fst.fst)
    history_progressive := fun _ ↦ C.measurable.comp
      (measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst.fst))
    common_bound := Filter.Eventually.of_forall fun _ _ _ _ _ ↦
      ⟨C.bound, C.bound.coe_nonneg, fun t _ ↦ C.bounded t⟩ }
  nonnegative := fun _ _ _ t _ i ↦ C.nonnegative t i
  off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i))

/-- The homogeneous F2 engine. The only data supplied by a consumer are
primitive parameters, a causal reception world and a completed original
Brownian ground. The initial bank, activities, traces and vector values are
all zero. A finite solver radius is not a physical boundary. -/
def experiment (hn : 1 ≤ n) (P : Parameters) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω (Sources N n)) (hG : CompletedEquationGround G)
    (W : ConstructedWorld (mind N n hn P e) G) (H : ℝ≥0) :
    StateExperiment Ω N n Unit Unit (Sources N n) where
  mind := mind N n hn P e
  admission := admission N n hn P he
  ground := G
  completed := hG
  world := W
  start := ⟨fun _ ↦ plain N n, measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := H
  radius := 1
  radius_pos := by norm_num
  inputBound := 1
  allow := fun _ _ ↦ 1
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ e
  bound_pos := fun _ ↦ he
  amp_bound := by
    intro c z _ _ _
    change (∑ j, (e * (loading c j : ℝ)) ^ 2) ≤ e ^ 2
    rcases c with ij | (i | (iba | il)) <;>
      simp [loading, apply_ite, ite_pow, sq_nonneg]

def Calendar.experiment (C : Calendar N) (hn : 1 ≤ n) (P : Parameters)
    (e : ℝ) (he : 0 < e) (G : EquationGround Ω (Sources N n))
    (hG : CompletedEquationGround G) (H : ℝ≥0) :
    StateExperiment Ω N n Unit Unit (Sources N n) :=
  AstraCarried.experiment hn P e he G hG (C.world hn P e G) H

theorem starts_plain (hn : 1 ≤ n) (P : Parameters) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω (Sources N n)) (hG : CompletedEquationGround G)
    (W : ConstructedWorld (mind N n hn P e) G) (H : ℝ≥0) (ω : Ω) :
    ((experiment hn P e he G hG W H).supportHistory ω).state 0 = 0 := by
  rw [physicalGlobal_state_zero]
  rfl

theorem own_innovations (hn : 1 ≤ n) (P : Parameters) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω (Sources N n)) (hG : CompletedEquationGround G)
    (W : ConstructedWorld (mind N n hn P e) G) (H : ℝ≥0) :
    ∀ᵐ ω ∂G.μ, ∀ t ≤ H, ∀ c,
      (experiment hn P e he G hG W H).ownPath t ω c =
        match c with
        | .inl ij => e * G.brownian (.inl ij) t ω
        | .inr (.inl i) => e * G.brownian (.inr (.inl i)) t ω
        | .inr (.inr (.inl iba)) => e * G.brownian (.inr (.inr iba)) t ω
        | .inr (.inr (.inr _)) => 0 := by
  filter_upwards [(experiment hn P e he G hG W H).ownPath_constant
    (constantNoise N n hn P e)] with ω hω t ht c
  rw [hω t ht]
  rcases c with c | (c | (c | c)) <;>
    simp [loadedSum, constantNoise, loading, experiment, apply_ite, ite_mul]

theorem received_calendar (C : Calendar N) (hn : 1 ≤ n) (P : Parameters)
    (e : ℝ) (he : 0 < e) (G : EquationGround Ω (Sources N n))
    (hG : CompletedEquationGround G) (H : ℝ≥0) (ω : Ω)
    (hω : (C.experiment hn P e he G hG H).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : 0 ≤ t) :
    ((C.experiment hn P e he G hG H).supportHistory ω).input t = C.input t := by
  simp only [PhysicalGlobalData.input, PhysicalNoiseData.globalData, hω, ite_true,
    max_eq_left ht]
  rfl

end
end MindFormal.AstraCarried
