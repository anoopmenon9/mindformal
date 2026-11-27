import MindFormal.Example.AstraCarried.ReferenceWindow
import MindFormal.Example.AstraCarried.GainParameters
import MindFormal.Run.AstraCarried.Entrance
import MindFormal.Run.AstraCarried.NoiseWindow
import MindFormal.Run.AstraCarried.SlowLearning

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- Full native continuation from a state neighborhood known at the cut.
The comparison is constructed from the shifted physical calendar and a
deterministic full state. Every actual II/III/D4 coordinate and original
innovation continues; the II discrepancy is explicitly charged. -/
theorem native_comparison (C : Calendar N) (P : Parameters)
    (m : ℚ) (hm : 0 < m) (hm1 : m ≤ 1) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (c : HorizonTime (H : ℝ)) (z : PhysicalState N 1 Unit Unit)
    {B R δ b : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hb : 0 ≤ b)
    (hyB : ∀ t, ‖referencePath (C.shift c) P z ⟨H - c, sub_nonneg.mpr c.2.2⟩ t‖ ≤ B)
    (hclose : 2 * (δ + b + (m : ℝ) *
        fullBoxDriftBound (gainComparison (coefficients N P 1) 1)
          (gainComparison_regular _ (coefficientRegular N P) 1) C.bound B * (H - c)) *
      Real.exp (2 * (fullBoxLipschitz (gainComparison (coefficients N P 1) 1)
        (gainComparison_regular _ (coefficientRegular N P) 1) C.bound (B + R) : ℝ) * (H - c)) < R)
    (ω : Ω)
    (hg :
      (C.experiment (by omega) (P.withGain m hm) e he G hG H).own.data.toPhysicalNoiseData.Good ω)
    (hstart : ω ∈ entrance (C.experiment (by omega) (P.withGain m hm) e he G hG H)
      ⟨c, c.2.1⟩ z.val δ)
    (hbad : ω ∉ (C.experiment (by omega) (P.withGain m hm) e he G hG H).ownExcursion
      id (fun _ ↦ b) (fun _ ↦ (⟨c, c.2.1⟩ : ℝ≥0))
      (⟨H - c, sub_nonneg.mpr c.2.2⟩ : ℝ≥0)) :
    ∀ t : HorizonTime ((H : ℝ) - c),
      ‖((C.experiment (by omega) (P.withGain m hm) e he G hG H).supportHistory ω).state (c + t) -
        ((C.shift c).reference P z).state t‖ < R := by
  let E := C.experiment (by omega) (P.withGain m hm) e he G hG H
  let A := E.supportHistory ω
  let D := A.toFinite H
  let h : ℝ≥0 := ⟨H - c, sub_nonneg.mpr c.2.2⟩
  let y := referencePath (C.shift c) P z h
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmR1 : (m : ℝ) ≤ 1 := by exact_mod_cast hm1
  have hd : D.data = gainComparison (coefficients N P 1) m := by
    change canonicalPresenceData (mind N 1 (by omega) (P.withGain m hm) e).drift = _
    rw [coefficients_eq, coefficients_withGain]
  have hx := native_continuation C (by omega) (P.withGain m hm) he G hG H ω hg c
  change PhysicalFixedSolution (sub_nonneg.mpr c.2.2) D.data
    (C.shift c).input (fun _ ↦ 0) (A.state c)
    (shiftDriver c D.driver) (shiftPath c (D.response D.coupledHistory)) at hx
  rw [hd] at hx
  have hz : ‖A.state c - z.val‖ ≤ δ := hstart.le
  have hxB := full_driver_bound E H c hb hg hbad
  have hc := slow_learning_corridor h.coe_nonneg (coefficients N P 1)
    (coefficientRegular N P) hmR hmR1 (C.shift c).input (fun _ ↦ 0)
    (A.state c) z.val (shiftDriver c D.driver) (shiftPath c (D.response D.coupledHistory)) y
    hx (referencePath_solution (C.shift c) P z h)
    C.bound.coe_nonneg hB hR hδ hb
    (fun t _ ↦ C.bounded (c + t)) (fun t _ i ↦ C.nonnegative (c + t) i)
    (by intro t _ i; exact Or.inl rfl) hyB hz hxB hclose
  intro t
  have hxe : shiftPath c (D.response D.coupledHistory) t = A.state (c + t) := by
    rw [physicalGlobal_state_eq A H (c + t) (shiftTime c t).2]
    exact (Set.IccExtend_val H.coe_nonneg _ (shiftTime c t)).symm
  have hh := hc t
  change ‖shiftPath c (D.response D.coupledHistory) t - referencePath (C.shift c) P z h t‖ < R at hh
  rw [hxe, referencePath_eval] at hh
  exact hh

end
end MindFormal.AstraCarried
