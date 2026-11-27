import MindFormal.Example.A595Continuing.Template
import MindFormal.Tools.A617Settling.Conjugation
set_option linter.style.header false

/-! ST8 and ST9 for the installed settling arm. The coefficients below
are projections of its complete assembled drift. No forecast, value bank,
surprise gain, normalization pool or writer is replaced by held data. -/
namespace MindFormal.A617Settling
noncomputable section
open Set
open scoped BigOperators

abbrev Physical := PhysicalState 1 2 Unit Unit
abbrev PhysicalArray := MindState (Fin 1) 2 Unit Unit

def coefficients (ε : ℝ) := (A595Continuing.mind .settling ε).drift
def activity (s : PhysicalArray) := mindActivity s 0
def trace (s : PhysicalArray) := mindTrace s 0 ()
def relation (s : PhysicalArray) := mindRelation s 0 0
def value (s : PhysicalArray) (b : Fin 2) := mindValue s 0 b ()
def presence (s : PhysicalArray) := trace s / (1 + trace s)
def presenceRate (s : PhysicalArray) := (activity s - trace s) / (1 + trace s) ^ 2
def driveAt (u q : Fin 1 → ℝ) (s : PhysicalArray) :=
  UnconfinedLearning.drive (u 0) (q 0) (mindValue s 0)
def gainAt (ε : ℝ) (u : Fin 1 → ℝ) (s : PhysicalArray) :=
  (coefficients ε).gain (fun a b ↦ |assembledResidual (coefficients ε) u s a b|)
def relationDamping (ε : ℝ) (u : Fin 1 → ℝ) (s : PhysicalArray) :=
  gainAt ε u s * activity s * (1 + presence s) / 2
def relationSource (ε : ℝ) (u q : Fin 1 → ℝ) (s : PhysicalArray) :=
  gainAt ε u s * presence s * (driveAt u q s + activity s) / 2

theorem presence_bounds (s : Physical) : presence s.val ∈ Ico (0 : ℝ) 1 :=
  Saturation.ratio_bounds (s.property.2 0 ())

theorem canonical_gradient (ε : ℝ) (r : Unit → ℝ) (hr : 0 ≤ r) :
    (coefficients ε).presenceDerivative r () = 1 / (1 + r ()) ^ 2 := by
  change (fderivWithin ℝ (PageFamily.presence true) {r | 0 ≤ r} r) _ = _
  rw [PageFamily.presence_fderiv true r hr]
  simp

theorem assembled_presenceRate (ε : ℝ) (s : Physical) :
    assembledPresenceRate (coefficients ε) s.val 0 = presenceRate s.val := by
  simp only [assembledPresenceRate, Fintype.sum_unique]
  rw [canonical_gradient ε _ (s.property.2 0)]
  change (1 / (1 + trace s.val) ^ 2) * 1 * (activity s.val - trace s.val) = _
  unfold presenceRate
  ring

theorem residual_formula (ε : ℝ) (u : Fin 1 → ℝ) (s : Physical) (b : Fin 2) :
    assembledResidual (coefficients ε) u s.val () b =
      u 0 + (presenceRate s.val - presence s.val) * value s.val b := by
  simp only [assembledResidual, Fin.sum_univ_one]
  rw [assembled_presenceRate]
  change u 0 + (presenceRate s.val - presence s.val / 1) * value s.val b = _
  rw [div_one]

theorem value_writer (ε : ℝ) (u q : Fin 1 → ℝ) (s : Physical) (b : Fin 2) :
    mindValue (assembledDrift (coefficients ε) u q s.val) 0 b () =
      (![1, 2] : Fin 2 → ℝ) b * presence s.val *
        (u 0 + (presenceRate s.val - presence s.val) * value s.val b) := by
  change presence s.val * (![1, 2] : Fin 2 → ℝ) b *
    assembledResidual (coefficients ε) u s.val () b = _
  rw [residual_formula]
  ring

theorem value_transformed_writer (ε : ℝ) (u q : Fin 1 → ℝ) (s : Physical)
    (b : Fin 2) :
    multiplier ((![1, 2] : Fin 2 → ℝ) b) (presence s.val) *
        mindValue (assembledDrift (coefficients ε) u q s.val) 0 b () +
      (-(![1, 2] : Fin 2 → ℝ) b * presence s.val *
        multiplier ((![1, 2] : Fin 2 → ℝ) b) (presence s.val)) *
          presenceRate s.val * value s.val b =
    (![1, 2] : Fin 2 → ℝ) b * presence s.val *
        multiplier ((![1, 2] : Fin 2 → ℝ) b) (presence s.val) * u 0 -
      (![1, 2] : Fin 2 → ℝ) b * (presence s.val) ^ 2 *
        (multiplier ((![1, 2] : Fin 2 → ℝ) b) (presence s.val) * value s.val b) := by
  rw [value_writer]
  exact transformed_writer _ _ _ _ _

theorem relation_writer (ε : ℝ) (u q : Fin 1 → ℝ) (s : PhysicalArray) :
    mindRelation (assembledDrift (coefficients ε) u q s) 0 0 =
      relationSource ε u q s - relationDamping ε u s * relation s := by
  change ((1 - (1 / 2 : ℝ)) * presence s *
      (driveAt u q s - ∑ j : Fin 1, mindRelation s 0 j * mindActivity s j) +
      (1 / 2 : ℝ) * activity s * (presence s - relation s)) * gainAt ε u s = _
  simp only [Fin.sum_univ_one]
  unfold relationSource relationDamping activity relation
  ring

theorem gainAt_bounds (ε : ℝ) (u : Fin 1 → ℝ) (s : PhysicalArray) :
    1 ≤ gainAt ε u s ∧ gainAt ε u s < 3 / 2 := by
  exact UnconfinedLearning.gain_bounds
    (fun a b ↦ |assembledResidual (coefficients ε) u s a b|)

theorem relation_bounds (ε : ℝ) (u q : Fin 1 → ℝ) (s : Physical)
    (hu : 0 ≤ u 0) (hq : q 0 ∈ ({0, 1} : Set ℝ)) :
    activity s.val / 2 ≤ relationDamping ε u s.val ∧
      0 ≤ relationSource ε u q s.val ∧
      relationSource ε u q s.val ≤ 3 + relationDamping ε u s.val := by
  have hM : gainAt ε u s.val ∈ Icc (1 : ℝ) (3 / 2) := by
    exact ⟨(gainAt_bounds ε u s.val).1, (gainAt_bounds ε u s.val).2.le⟩
  exact structural_bounds hM (s.property.1 0)
    ⟨(presence_bounds s).1, (presence_bounds s).2.le⟩
    (UnconfinedLearning.drive_bounds hu hq (mindValue s.val 0))

end
end MindFormal.A617Settling
