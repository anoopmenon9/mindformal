import MindFormal.Example.PageFamily
import MindFormal.Run.SupportHistory
import MindFormal.Run.HomogeneousActWorld
set_option linter.style.header false

/-! The page family uses the existing causal world and own-noise experiment.
A finite menu of nonnegative inputs gives a bound for every received history;
the selector sees only the strict past. No path or world bound is held. -/
namespace MindFormal.PageFamily
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {N K : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- A bounded input read obtained by selecting from a finite menu. -/
def inputRead (menu : Fin K → Fin N → ℝ)
    (select : ℝ → FiniteActionHistory (Fin N) → Fin K)
    (t : ℝ) (h : FiniteActionHistory (Fin N)) : Fin N → ℝ :=
  menu (select t h)

/-- The bound is computed from the menu and covers all times and histories. -/
theorem inputRead_bound (menu : Fin K → Fin N → ℝ)
    (select : ℝ → FiniteActionHistory (Fin N) → Fin K)
    (t : ℝ) (h : FiniteActionHistory (Fin N)) :
    ‖inputRead menu select t h‖ ≤ ∑ k, ‖menu k‖ :=
  Finset.single_le_sum (fun k _ ↦ norm_nonneg (menu k)) (Finset.mem_univ _)

/-- Joint measurability includes the strict-past history restriction. -/
theorem inputRead_measurable (menu : Fin K → Fin N → ℝ)
    (select : ℝ → FiniteActionHistory (Fin N) → Fin K)
    (hs : Measurable (Function.uncurry select)) :
    Measurable (fun p : ℝ × FiniteActionHistory (Fin N) ↦
      inputRead menu select p.1 (actionPast p.1 p.2)) :=
  (measurable_of_finite menu).comp
    (hs.comp (measurable_fst.prodMk actionPast_measurable))

/-- The original constructed world, from a strict-past measurable selector.
Only the primitive menu's nonnegativity and the selector's measurability are
held; the causal, progressive and common-bound laws are derived here. -/
def world (P : Parameters N) (G : EquationGround Ω (Coord N))
    (menu : Fin K → Fin N → ℝ) (hm : ∀ k, 0 ≤ menu k)
    (select : ℝ → FiniteActionHistory (Fin N) → Fin K)
    (hs : Measurable (Function.uncurry select)) : ConstructedWorld (mind P) G where
  world := fun t h _ ↦ inputRead menu select t h
  causal := {
    joint := (inputRead_measurable menu select hs).comp
      ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
        (measurable_subtype_coe.comp measurable_fst.snd))
    history_progressive := fun _ ↦ (inputRead_measurable menu select hs).comp
      ((measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
          (measurable_subtype_coe.comp measurable_fst.snd))
    common_bound := Filter.Eventually.of_forall fun _ h _ _ _ ↦
      ⟨∑ k, ‖menu k‖, Finset.sum_nonneg (fun k _ ↦ norm_nonneg (menu k)),
        fun t _ ↦ inputRead_bound menu select t (actionPast t h)⟩ }
  nonnegative := fun _ h _ t _ ↦ hm (select t (actionPast t h))
  off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i))

/-- The page's zero physical start. -/
def zeroState : PhysicalState N 2 Unit Unit := ⟨0, by
  constructor <;> intros <;> simp [mindActivity, mindTrace]⟩

/-- The original own-noise experiment for any world of the class.
Full admission and the zero start are constructed.
Truncation fields are solver data; they impose no cap on the global run. -/
def experimentWorld (P : Parameters N) (G : EquationGround Ω (Coord N))
    (hG : CompletedEquationGround G) (H : ℝ≥0)
    (W : ConstructedWorld (mind P) G) :
    StateExperiment Ω N 2 Unit Unit (Coord N) where
  mind := mind P
  admission := admission P
  ground := G
  completed := hG
  world := W
  start := ⟨fun _ ↦ zeroState, measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := H
  radius := 1
  radius_pos := by norm_num
  inputBound := 1
  allow := fun _ _ ↦ 1
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ P.s
  bound_pos := fun _ ↦ P.s_pos
  amp_bound := by
    intro c z _ _ _
    rcases c with c | (c | (c | c)) <;>
      simp [mind, matrix, sq_nonneg]

/-- The finite-menu experiment is the arbitrary-world constructor at its
original strict-past menu world. -/
def experiment (P : Parameters N) (G : EquationGround Ω (Coord N))
    (hG : CompletedEquationGround G) (H : ℝ≥0)
    (menu : Fin K → Fin N → ℝ) (hm : ∀ k, 0 ≤ menu k)
    (select : ℝ → FiniteActionHistory (Fin N) → Fin K)
    (hs : Measurable (Function.uncurry select)) :
    StateExperiment Ω N 2 Unit Unit (Coord N) :=
  experimentWorld P G hG H (world P G menu hm select hs)

/-- On the solver's full-measure set, every larger finite native history
gives the original received input by the world's strict-past read. This is
the common argument used by the bank and learned-role constructions. -/
theorem input_from_native_history (P : Parameters N) (B : EquationGround Ω (Coord N))
    (hB : CompletedEquationGround B) (H : ℝ≥0) (W : ConstructedWorld (mind P) B) (ω : Ω)
    (hω : (experimentWorld P B hB H W).own.data.toPhysicalNoiseData.Good ω)
    (R : ℝ≥0) (t : ℝ) (ht : t ∈ Icc 0 (R : ℝ)) :
    ((experimentWorld P B hB H W).supportHistory ω).input t =
      strictPastInput W.world t
        ((((experimentWorld P B hB H W).supportHistory ω).toFinite R).coupledHistory false).val
          ω := by
  let G := (experimentWorld P B hB H W).supportHistory ω
  rw [physicalGlobal_input_eq G R t ht]
  unfold PhysicalWorld.input
  rw [max_eq_left ht.1]
  change (if (experimentWorld P B hB H W).own.data.toPhysicalNoiseData.Good ω then
    W.world t (actionPast t ((G.toFinite R).coupledHistory false).val) ω else 0) = _
  rw [ite_eq_left hω]
  rfl

/-- The own path starts at zero on every realization, from the original solver. -/
theorem own_start (P : Parameters N) (G : EquationGround Ω (Coord N))
    (hG : CompletedEquationGround G) (H : ℝ≥0)
    (menu : Fin K → Fin N → ℝ) (hm : ∀ k, 0 ≤ menu k)
    (select : ℝ → FiniteActionHistory (Fin N) → Fin K)
    (hs : Measurable (Function.uncurry select)) (ω : Ω) :
    ((experiment P G hG H menu hm select hs).supportHistory ω).state 0 = 0 := by
  rw [physicalGlobal_state_zero]
  rfl

end
end MindFormal.PageFamily
