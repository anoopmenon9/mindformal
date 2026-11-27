import MindFormal.Run.CoupledFrozenCorridor
import MindFormal.Run.LearningReference
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

variable {H : ℝ≥0} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 02.20 paragraph 4: an explicit full-state continuing-reference error.
K is the proved joint drift constant on input radius U and state radius B+C.
Delta_u/Delta_q are bounds on
ordinary prefix integrals of input/focus discrepancies. The verified reference
integrates every II/III writer and D4 term, so
there is no omitted-writer charge. -/
def learningCorridorError (d : MindDriftData (Fin N) n T Λ)
    (hd : PhysicalCoefficientRegularity d) (H U B C d0 dw Δu Δq : ℝ) : ℝ :=
  let K : ℝ := fullBoxLipschitz d hd U (B+C)
  2*(d0+dw+(K*(Δu+Δq)))*Real.exp (2*K*H)

/-- 02.20 RP7/RP9--RP10 paragraph 4, constant-additive actual coupled run
versus a verified continuing reference. Primitive PhysicalCouplingData supply
the ACTUAL solved equation, its own input/pulse, physical invariance and start.
Assume nonnegative input/reference/clearance radii U,B,C; reference path norm
<=B; both input norms <=U; start error <=d0; driver norm <=dw; nonnegative
d0,dw,Delta_u,Delta_q and the stated prefix integral bounds on actual input
and native-focus discrepancies. If the computed learningCorridorError<C,
first-exit exclusion derives the full-state corridor and strict C-enclosure
through H, including simultaneous endpoint contact. No actual equation,
writer bound, Lipschitz constant, box membership or corridor is supplied.
This is the paragraph-4 bound; the sharper activity-only RP9 constants are
not claimed by this theorem. -/
theorem coupled_learning_corridor (D : PhysicalCouplingData H N n T Λ)
    (R : LearningReference D.data H) {U B C d0 dw Δu Δq : ℝ}
    (hU : 0 ≤ U) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hd0 : 0 ≤ d0) (hdw : 0 ≤ dw) (hΔu : 0 ≤ Δu) (hΔq : 0 ≤ Δq)
    (href : ∀ t, ‖R.path t‖ ≤ B)
    (hinput : ∀ t ∈ Icc 0 (H : ℝ), ‖D.coupledInput t‖ ≤ U)
    (hrefinput : ∀ t ∈ Icc 0 (H : ℝ), ‖R.input t‖ ≤ U)
    (hstart : ‖D.start.val - R.start.val‖ ≤ d0) (hdriver : ∀ t, ‖D.driver t‖ ≤ dw)
    (hinput_error : ∀ t : HorizonTime H,
      (∫ s in (0 : ℝ)..(t : ℝ), ‖D.coupledInput s-R.input s‖) ≤ Δu)
    (hfocus_error : ∀ t : HorizonTime H,
      (∫ s in (0 : ℝ)..(t : ℝ), ‖D.coupledMode s-R.mode s‖) ≤ Δq)
    (hclose : learningCorridorError D.data D.regular H U B C d0 dw Δu Δq < C) :
    ∀ t, ‖D.response D.coupledHistory t-R.path t‖ ≤
      learningCorridorError D.data D.regular H U B C d0 dw Δu Δq ∧
      ‖D.response D.coupledHistory t-R.path t‖ < C := by
  let x := D.response D.coupledHistory
  let f := fun s ↦ assembledDrift D.data (D.coupledInput s) (D.coupledMode s)
    (x.IccExtend H.coe_nonneg s)
  let g := learningForcing D.data H.coe_nonneg R.input R.mode R.path
  obtain ⟨hx0, hxphys, hf, hx⟩ := physical_response_spec D D.coupledHistory
  change IntervalIntegrable f volume 0 (H : ℝ) at hf
  change reflectedForcing H.coe_nonneg mindFloor f hf D.start.val D.driver = x at hx
  let K : ℝ := fullBoxLipschitz D.data D.regular U (B+C)
  let Δ := K*(Δu+Δq)
  let m := fun s ↦ K*(‖D.coupledInput s-R.input s‖+‖D.coupledMode s-R.mode s‖)
  have hK : 0 ≤ K := (fullBoxLipschitz D.data D.regular U (B+C)).coe_nonneg
  have hΔ : 0 ≤ Δ := by dsimp [Δ]; positivity
  have hmode (t : ℝ) : ‖D.coupledMode t‖ ≤ 1 :=
    binary_array_norm _ (historyPulse_binary _ _ _)
  have hrmode (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) : ‖R.mode t‖ ≤ 1 :=
    binary_array_norm _ (R.mode_binary t ht)
  have hui : IntervalIntegrable (fun t ↦ ‖D.coupledInput t-R.input t‖) volume 0 (H : ℝ) :=
    bounded_input_difference_integrable H.coe_nonneg _ _
    (D.world.measurable _ (D.coupledHistory false).property)
    R.input_measurable hinput hrefinput
  have hqi : IntervalIntegrable (fun t ↦ ‖D.coupledMode t-R.mode t‖) volume 0 (H : ℝ) :=
    bounded_input_difference_integrable H.coe_nonneg _ _
    (historyPulse_measurable _ _) R.mode_measurable (fun t _ ↦ hmode t) hrmode
  have hm : IntervalIntegrable m volume 0 (H : ℝ) := (hui.add hqi).const_mul K
  have hbudget (t : HorizonTime H) : (∫ s in (0 : ℝ)..(t : ℝ), m s) ≤ Δ := by
    have hsub : uIcc (0 : ℝ) t ⊆ uIcc 0 (H : ℝ) := by
      rw [uIcc_of_le t.property.1, uIcc_of_le H.coe_nonneg]
      exact Icc_subset_Icc le_rfl t.property.2
    have hu := hui.mono_set hsub
    have hq := hqi.mono_set hsub
    dsimp [m, Δ]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hu hq]
    exact mul_le_mul_of_nonneg_left (add_le_add (hinput_error t) (hfocus_error t)) hK
  have hlocal (t : HorizonTime H) (hxy : ‖x t-R.path t‖ ≤ C) :
      ‖f t-g t‖ ≤ K*‖x t-R.path t‖+m t := by
    have hxb : ‖x t‖ ≤ B+C := by
      have hh := norm_le_norm_sub_add (x t) (R.path t)
      linarith [href t]
    have hrb : ‖R.path t‖ ≤ B+C := (href t).trans (le_add_of_nonneg_right hC)
    have hun : 0 ≤ D.coupledInput t := by
      simpa only [PhysicalCouplingData.coupledInput, PhysicalWorld.input,
        max_eq_left t.property.1] using
        D.world.nonnegative _ (D.coupledHistory false).property t t.property
    have hd := physicalDrift_box_difference D.data D.regular hU (add_nonneg hB hC)
      (D.coupledInput t) (D.coupledMode t) (R.input t) (R.mode t) (x t) (R.path t)
      (hinput t t.property) (hmode t) hxb (hrefinput t t.property) (hrmode t t.property)
      hrb hun (R.input_nonnegative t t.property) (historyPulse_binary _ _ _)
      (R.mode_binary t t.property) (hxphys t).2 (R.physical t).2
    dsimp only [f, g, learningForcing]
    rw [show x.IccExtend H.coe_nonneg t = x t from Set.IccExtend_val H.coe_nonneg x t,
      show R.path.IccExtend H.coe_nonneg t = R.path t from
        Set.IccExtend_val H.coe_nonneg R.path t]
    exact hd.trans_eq (by dsimp [K, m]; ring)
  change 2*(d0+dw+Δ)*Real.exp (2*K*(H : ℝ)) < C at hclose
  have hz : ‖x ⟨0, le_rfl, H.coe_nonneg⟩-R.path ⟨0, le_rfl, H.coe_nonneg⟩‖ < C := by
    rw [show x ⟨0, le_rfl, H.coe_nonneg⟩ = D.start.val from hx0, learningReference_initial R]
    have hex : 1 ≤ Real.exp (2*K*(H : ℝ)) := Real.one_le_exp (by positivity)
    have hn : 0 ≤ 2*(d0+dw+Δ) := by positivity
    have hp := mul_le_mul_of_nonneg_left hex hn
    exact hstart.trans_lt (by nlinarith)
  exact reflectedForcing_corridor_closed H.coe_nonneg mindFloor f g hf R.integrable
    D.start.val R.start.val D.driver 0 x R.path hx R.equation hd0 hdw hK hΔ
    hstart (by intro _ _ t _; change ‖D.driver t-0‖ ≤ dw; rw [sub_zero]; exact hdriver t)
    m hm hbudget hlocal hz hclose

end
end MindFormal
