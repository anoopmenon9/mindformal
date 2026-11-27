import MindFormal.Run.A695LogicPaper.UnitObserved
import MindFormal.Tools.GroupsWorld.RowLinearity

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Units
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

omit [Fintype J] in
theorem row_smul_sections [Countable J] {H : ℝ≥0} (f : OriginalRow ℱ μ H J) (c : ℝ) :
    ∀ᵐ ω ∂μ, ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 H)), ∀ j,
      (c • f) j (t, ω) = c*f j (t, ω) := by
  have h (j : J) : ∀ᵐ ω ∂μ, ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 H)),
      (c • f) j (t, ω) = c*f j (t, ω) := by
    apply ae_ae_of_ae_predMeasure (ℱ := ℱ) _ (Lp.coeFn_smul c (f j))
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (Lp.stronglyMeasurable ((c • f) j)).measurableSet_eq_fun
      ((Lp.stronglyMeasurable (f j)).const_smul c)
  filter_upwards [ae_all_iff.mpr h] with ω hω
  exact ae_all_iff.mpr hω

/-- Every stopped native equation transports on its original Brownian
bank. The stopping times, local integrability and domain are unchanged. -/
def window (r : ObservedContinuation μ ℱ A N n V Λ J)
    (hA : ∀ b, HSInstanceAdmission (r.member b)) (a : ℝ) (ha : 0 < a)
    {H : ℝ≥0} (w : r.EquationWindow hB H) :
    (observed r a ha).EquationWindow hB H where
  time := w.time
  stopping := w.stopping
  time_le := w.time_le
  drift b z := UnitTransport.state a (w.drift b z)
  drift_predictable b := (UnitTransport.stateLinear (N := N b) (n := n b)
    (T := V b) (Λ := Λ b) a).continuous.comp_stronglyMeasurable
    (w.drift_predictable b)
  drift_square b := (UnitTransport.stateLinear (N := N b) (n := n b)
    (T := V b) (Λ := Λ b) a).comp_memLp' (w.drift_square b)
  rows b i := UnitTransport.factor a i • w.rows b i
  drift_native := by
    filter_upwards [w.drift_native, r.physical] with ω hn hp
    filter_upwards [hn] with t ht b
    rw [ht b]
    by_cases hc : t ≤ w.time ω
    · simp only [hc, ite_true]
      rw [mode]
      exact (physical_drift (hA b) a ha _ (hp b t) _ _
        (r.input_nonnegative t ω b) (r.rawMode_binary t ω b)).symm
    · simp only [hc, ite_false]
      exact (UnitTransport.stateLinear a).map_zero
  rows_native := by
    have hs := ae_all_iff.mpr fun b ↦ ae_all_iff.mpr fun i ↦
      row_smul_sections (w.rows b i) (UnitTransport.factor a i)
    filter_upwards [w.rows_native, hs] with ω hn hs
    have hs' := ae_all_iff.mpr fun b ↦ ae_all_iff.mpr fun i ↦ hs b i
    filter_upwards [hn, hs'] with t ht hs b i j
    rw [hs b i j, ht b i j]
    by_cases hc : t ≤ w.time ω
    · simp only [hc, ite_true]
      rw [mode]
      change UnitTransport.factor a i*(r.member b).amplitude _ i j =
        UnitTransport.factor a i*(r.member b).amplitude
          (UnitTransport.state a⁻¹ (UnitTransport.state a (r.path b t ω)), _, _) i j
      rw [UnitTransport.state_inv ha.ne']
      rfl
    · simp [hc]
  equation := by
    have hs := ae_all_iff.mpr fun b ↦ ae_all_iff.mpr fun i ↦
      rowCont_smul hB H (UnitTransport.factor a i) (w.rows b i)
    have hi := ae_all_iff.mpr fun b ↦
      ae_integrableOn_section ((w.drift_square b).integrable one_le_two)
    filter_upwards [w.equation, hs, hi] with ω he hs hi b t ht
    let D := UnitTransport.stateLinear (N := N b) (n := n b) (T := V b) (Λ := Λ b) a
    have hd : driftPath (fun z ↦ D (w.drift b z)) H t ω = D (driftPath (w.drift b) H t ω) := by
      unfold driftPath
      exact D.integral_comp_comm ((hi b).mono_set (Ioc_subset_Ioc_right (min_le_right t H)))
    change D (r.path b (min t (w.time ω)) ω) =
      D (r.path b 0 ω)+driftPath (fun z ↦ D (w.drift b z)) H t ω+
        D (r.push b (min t (w.time ω)) ω)+_
    rw [he b t ht, hd, map_add, map_add, map_add]
    congr 1
    funext i
    exact (hs b i t).symm

def equations (r : ObservedContinuation μ ℱ A N n V Λ J)
    (hA : ∀ b, HSInstanceAdmission (r.member b)) (a : ℝ) (ha : 0 < a)
    (E : r.NativeEquations hB) : (observed r a ha).NativeEquations hB where
  window k := window r hA a ha (E.window k)
  coverage := E.coverage

end
end MindFormal.A695LogicPaper.Units
