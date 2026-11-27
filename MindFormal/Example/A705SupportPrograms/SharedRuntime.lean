import MindFormal.Example.A705SupportPrograms.SharedMind
import MindFormal.Tools.A705SupportPrograms.RuntimeProgram
import MindFormal.Run.HomogeneousActWorld
import MindFormal.Run.SupportHistory
import MindFormal.Run.PhysicalGlobalEquations

set_option linter.style.header false
set_option linter.style.longLine false

/-! 06.16's passive store on the shared completion: gate `k` occupies `[k/4, (k+1)/4)` and
presents `(10A_k a, 10A_k b, A_k)` to `(A, B, C)`, all other ports zero, with
`A_k = 100(1 + 5(1.04)^k)` and `a`, `b` the two registers the fixed program names; a stored bit is
the last recorded act in its gate's aperture `[k/4 + .04, (k+1)/4)` decoded `C ↦ 1`, `A, B ↦ 0`, an
empty aperture `0`. The runtime setting enters only through the nine input registers. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The relation envelope `R_k = 5(1.04)^k` and the gate scale `A_k = 100(1 + R_k)`. -/
def runEnvelope (k : ℕ) : ℝ := 5 * (104 / 100) ^ k
def runScale (k : ℕ) : ℝ := 100 * (1 + runEnvelope k)

theorem runScale_pos (k : ℕ) : 0 < runScale k := by unfold runScale runEnvelope; positivity

/-- The index of the first window containing `τ` among `windows`, or `d`. -/
def firstWindow {β : Type*} (windows : List (β × Set ℝ)) (d : β) (τ : ℝ) : β :=
  windows.foldr (fun w acc ↦ if τ ∈ w.2 then w.1 else acc) d

theorem firstWindow_measurable {β : Type*} [MeasurableSpace β] (windows : List (β × Set ℝ))
    (hw : ∀ w ∈ windows, MeasurableSet w.2) (d : β) : Measurable (firstWindow windows d) := by
  induction windows with
  | nil => exact measurable_const
  | cons w ws ih =>
    have h := ih (fun v hv ↦ hw v (List.mem_cons_of_mem _ hv))
    exact Measurable.ite (hw w List.mem_cons_self) measurable_const h

/-- The slots the store reads. -/
abbrev slotCount : ℕ := 300

/-- The gate of a time (`197` after the last gate). -/
def gateOf (t : ℝ) : Fin 198 :=
  firstWindow ((List.finRange 197).map fun k : Fin 197 ↦
    (k.castSucc, Ico ((k.val : ℝ) / 4) ((k.val + 1 : ℝ) / 4))) 197 t

/-- The aperture of an act time (`197` outside every aperture). -/
def apertureOf (τ : ℝ) : Fin 198 :=
  firstWindow ((List.finRange 197).map fun k : Fin 197 ↦
    (k.castSucc, Ico ((k.val : ℝ) / 4 + 1 / 25) ((k.val + 1 : ℝ) / 4))) 197 τ

theorem gateOf_measurable : Measurable gateOf :=
  firstWindow_measurable _ (by simp only [List.mem_map]; rintro _ ⟨k, -, rfl⟩; exact measurableSet_Ico) _

theorem apertureOf_measurable : Measurable apertureOf :=
  firstWindow_measurable _ (by simp only [List.mem_map]; rintro _ ⟨k, -, rfl⟩; exact measurableSet_Ico) _

/-- The store's view of a record: each read slot's aperture and label. -/
abbrev View := Fin slotCount → Fin 198 × (Fin 6 ⊕ Unit)

def view (h : FiniteActionHistory (Fin 6)) : View := fun s ↦ (apertureOf (h.val s).1, (h.val s).2)

theorem view_measurable : Measurable view := by
  apply measurable_pi_iff.mpr
  intro s
  have hm : Measurable fun h : FiniteActionHistory (Fin 6) ↦ h.val s :=
    (measurable_pi_apply s.val).comp measurable_subtype_coe
  exact (apertureOf_measurable.comp hm.fst).prodMk hm.snd

/-- The stored bit of gate `j`: the last recorded act in its aperture, `C ↦ 1`, `A, B ↦ 0`; an
empty aperture decodes to `0`. -/
def decodeGate (v : View) (j : Fin 197) : Bool :=
  match ((List.finRange slotCount).filterMap fun s ↦
      if (v s).1 = j.castSucc then (v s).2.getLeft? else none).getLast? with
  | some c => c == 2
  | none => false

/-- The register file the store reads: constants `0, 1`, the nine runtime input bits of `x` in
registers `2–10`, stored bits from register 11. -/
def storeReg (x : ℕ) (bits : Fin 197 → Bool) (r : ℕ) : Bool :=
  if r = 0 then false else if r = 1 then true else if r < 11 then x.testBit (r - 2)
  else if h : r - 11 < 197 then bits ⟨r - 11, h⟩ else false

/-- The two operand bits gate `k` reads from the register file. -/
def storeOperands (x : ℕ) (k : ℕ) (v : View) : Bool × Bool :=
  (storeReg x (decodeGate v) (runtimeGates.getD k (0, 0)).1,
    storeReg x (decodeGate v) (runtimeGates.getD k (0, 0)).2)

/-- The store's presentation for runtime inputs `x` at gate `k` and view `v`. -/
def storeMenu (x : ℕ) (k : Fin 198) (v : View) (i : Fin 6) : ℝ :=
  if k.val < 197 then
    (if i = 0 then (if (storeOperands x k.val v).1 then 10 * runScale k.val else 0)
    else if i = 1 then (if (storeOperands x k.val v).2 then 10 * runScale k.val else 0)
    else if i = 2 then runScale k.val else 0)
  else 0

theorem storeMenu_nonneg (x : ℕ) (k : Fin 198) (v : View) (i : Fin 6) : 0 ≤ storeMenu x k v i := by
  have := runScale_pos k.val
  unfold storeMenu; split_ifs <;> positivity

theorem storeMenu_le (x : ℕ) (k : Fin 198) (v : View) (i : Fin 6) :
    storeMenu x k v i ≤ 10 * runScale 196 := by
  have hmono : ∀ j ≤ 196, runScale j ≤ runScale 196 := fun j hj ↦ by
    unfold runScale runEnvelope
    have : (104 / 100 : ℝ) ^ j ≤ (104 / 100) ^ 196 := pow_le_pow_right₀ (by norm_num) hj
    nlinarith
  have h196 := runScale_pos 196
  unfold storeMenu
  by_cases hk : k.val < 197
  · have := hmono k.val (by omega)
    have h0 := runScale_pos k.val
    rw [ite_eq_left hk]
    split_ifs <;> linarith
  · rw [ite_eq_right hk]; linarith

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The world of runtime inputs `x`. -/
def storeWorld (B : EquationGround Ω Coord) (x : ℕ) : ConstructedWorld (mind amplitude) B where
  world := fun t h _ ↦ storeMenu x (gateOf t) (view h)
  causal := {
    joint := by
      have hf : Measurable fun p : Fin 198 × View ↦ storeMenu x p.1 p.2 := measurable_of_finite _
      exact hf.comp ((gateOf_measurable.comp (measurable_coe_nnreal_real.comp measurable_fst.fst)).prodMk
        (view_measurable.comp (actionPast_measurable.comp
          ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
            (measurable_subtype_coe.comp measurable_fst.snd)))))
    history_progressive := fun _ ↦ by
      have hf : Measurable fun p : Fin 198 × View ↦ storeMenu x p.1 p.2 := measurable_of_finite _
      exact hf.comp ((gateOf_measurable.comp (measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst.fst))).prodMk
        (view_measurable.comp (actionPast_measurable.comp
          ((measurable_coe_nnreal_real.comp
            (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
              (measurable_subtype_coe.comp measurable_fst.snd)))))
    common_bound := Filter.Eventually.of_forall fun _ h _ _ _ ↦
      ⟨10 * runScale 196, by have := runScale_pos 196; positivity, fun t _ ↦
        (pi_norm_le_iff_of_nonneg (by have := runScale_pos 196; positivity)).mpr fun i ↦ by
          change ‖storeMenu x (gateOf t) (view (actionPast t h)) i‖ ≤ _
          rw [Real.norm_eq_abs, abs_of_nonneg (storeMenu_nonneg _ _ _ _)]
          exact storeMenu_le _ _ _ _⟩ }
  nonnegative := fun _ h _ t _ i ↦ storeMenu_nonneg _ _ _ i
  off_sensed := by
    intro _ h _ t _ i hi
    change storeMenu x (gateOf t) (view (actionPast t h)) i = 0
    have hi5 : i = 5 := by
      fin_cases i <;> simp_all [mind, RationalMind.toInstance, base, A617PaperConsumers.Formation.base]
    subst hi5
    unfold storeMenu
    split_ifs <;> simp_all

/-- The schedule's end: 197 gates of a quarter each. -/
def runHorizon : ℝ≥0 := 197 / 4

/-- 06.16's experiment for runtime inputs `x`: the shared completion at 02.1's amplitude from the
common start, in the store world of `x`. -/
def runtimeExperiment (B : EquationGround Ω Coord) (hB : CompletedEquationGround B) (x : ℕ) :
    StateExperiment Ω 6 2 Unit Unit Coord :=
  experimentWorld amplitude amplitude_pos B hB runHorizon (storeWorld B x)

/-- On the solver's full-measure set the input is the store's presentation at the strict-past
record. -/
theorem runtime_input (B : EquationGround Ω Coord) (hB : CompletedEquationGround B) (x : ℕ) (ω : Ω)
    (hω : (runtimeExperiment B hB x).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) runHorizon) :
    ((runtimeExperiment B hB x).supportHistory ω).input t =
      storeMenu x (gateOf t) (view (actionPast t
        ((((runtimeExperiment B hB x).supportHistory ω).toFinite runHorizon).coupledHistory false).val)) := by
  let E := runtimeExperiment B hB x
  let G := E.supportHistory ω
  change G.input t = _
  rw [physicalGlobal_input_eq G runHorizon t ht]
  unfold PhysicalWorld.input
  rw [max_eq_left ht.1]
  change (if E.own.data.toPhysicalNoiseData.Good ω then
    E.world.world t (actionPast t ((G.toFinite runHorizon).coupledHistory false).val) ω
    else 0) = _
  rw [ite_eq_left hω]
  rfl

/-- The store depends on the runtime setting only through the nine input registers. -/
theorem storeMenu_inputs {x x' : ℕ} (h : ∀ i < 9, x.testBit i = x'.testBit i) :
    storeMenu x = storeMenu x' := by
  have hr : storeReg x = storeReg x' := by
    funext bits r
    unfold storeReg
    split_ifs with h0 h1 h2
    · rfl
    · rfl
    · exact h (r - 2) (by omega)
    · rfl
    · rfl
  unfold storeMenu storeOperands
  rw [hr]

end
end MindFormal.A705SupportPrograms.Shared
