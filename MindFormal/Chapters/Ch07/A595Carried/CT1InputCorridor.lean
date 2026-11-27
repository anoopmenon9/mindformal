import MindFormal.Chapters.Ch07Concepts.CoholdingNativeBox
import MindFormal.Run.PhysicalShift

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set MeasureTheory CoholdingExample ConceptPreparation AccessibleOutcome
open scoped NNReal

variable {N : ℕ} {H : ℝ≥0}

/-- A restart estimate for a full physical solution, including a carried
initial error. The reference innovation may be a small deterministic defect;
the actual path is not assumed to stay inside the proposed rectangle. -/
theorem restarted_input_corridor (P : Parameters) (e : ℝ) (u : ℝ → Fin N → ℝ)
    (E : PhysicalCouplingData H N 1 Unit Unit)
    (hE : E.data=coefficients N P e)
    (hinput : ∀ t ∈ Icc (0 : ℝ) H,E.world.input (emptyHistory (Fin N)) t=u t)
    (S : State N) (w x y : C(HorizonTime H,State N))
    (hx : PhysicalFixedSolution H.coe_nonneg (coefficients N P e)
      u (fun _ ↦ 0) S w x)
    {Ub X K V δ d₀ b : ℝ} (hX : 0 ≤ X) (hK : 0 ≤ K)
    (hδ : 0 < δ) (hd₀ : 0 ≤ d₀) (hb : 0 ≤ b) (hU : ∀ t ∈ Icc (0 : ℝ) H,∀ i,|u t i| ≤ Ub)
    (hy : ∀ t,InFormationInterior X K V δ (y t))
    (hy₀ : y ⟨0,le_rfl,H.coe_nonneg⟩=E.start.val)
    (hstart : ‖S-E.start.val‖ ≤ d₀)
    (hdriver : ∀ t,‖w t-referenceInnovation E y (fun t ↦ (hy t).1) t‖ ≤ b)
    (hclose : 2*(d₀+b)*Real.exp (2*sourceLK N P Ub X K V*H) < δ) :
    ∀ t,‖x t-y t‖ ≤ 2*(d₀+b)*Real.exp (2*sourceLK N P Ub X K V*H) ∧
      ‖x t-y t‖ < δ := by
  let f := fun t ↦ assembledDrift (coefficients N P e) (u t) 0 (x.IccExtend H.coe_nonneg t)
  let g := quietForcing E y
  have hf : IntervalIntegrable f volume 0 (H : ℝ) := hx.2.2.choose
  have hg := quietForcing_integrable E y (fun t ↦ (hy t).1)
  have hfix : reflectedForcing H.coe_nonneg mindFloor f hf S w=x := hx.2.2.choose_spec
  have hL := sourceLK_nonneg N P (U := Ub) (V := V) hX hK
  have hlocal (t : HorizonTime H) (ht : ‖x t-y t‖ ≤ δ) :
      ‖f t-g t‖ ≤ sourceLK N P Ub X K V*‖x t-y t‖+0 := by
    have hxb := box_of_near_interior (hy t) (hx.2.1 t) ht
    have hyb := interior_box hδ.le (hy t)
    have he := formation_drift_difference P e (u t) hX hK (hU t t.property) hxb hyb
    dsimp only [f,g,quietForcing]
    rw [show x.IccExtend H.coe_nonneg t=x t from Set.IccExtend_val H.coe_nonneg x t,
      show y.IccExtend H.coe_nonneg t=y t from Set.IccExtend_val H.coe_nonneg y t,
      hE,hinput t t.property,add_zero]
    exact he
  have hexp : 1 ≤ Real.exp (2*sourceLK N P Ub X K V*H) :=
    Real.one_le_exp_iff.mpr (by positivity)
  have hzero : ‖x ⟨0,le_rfl,H.coe_nonneg⟩-y ⟨0,le_rfl,H.coe_nonneg⟩‖ < δ := by
    rw [hx.1,hy₀]
    apply hstart.trans_lt
    have hnon : 0 ≤ d₀+b := add_nonneg hd₀ hb
    have hmul := mul_le_mul_of_nonneg_left hexp (by linarith : 0 ≤ 2*(d₀+b))
    nlinarith
  simpa only [add_zero] using reflectedForcing_corridor_closed
    H.coe_nonneg mindFloor f g hf hg S E.start.val w
    (referenceInnovation E y (fun t ↦ (hy t).1)) x y hfix
    (reference_equation E y (fun t ↦ (hy t).1))
    hd₀ hb hL (by norm_num : (0 : ℝ) ≤ 0) hstart
    (fun _ _ t _ ↦ hdriver t) (fun _ ↦ 0) intervalIntegrable_const
    (by intro _; simp) hlocal hzero (by simpa only [add_zero] using hclose)

end
end MindFormal.A595Carried.CT1
