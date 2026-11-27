import MindFormal.Tools.ScalarExit.Scale
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.ScalarExit
noncomputable section
open Set MeasureTheory Filter Topology

/-- Differentiation on a finite interval with a continuous parameter derivative.
The domination bound is obtained from compactness, not supplied by a consumer. -/
theorem compact_integral_derivative (f df : ℝ → ℝ → ℝ)
    (hc : Continuous (Function.uncurry f)) (hdc : Continuous (Function.uncurry df))
    (hd : ∀ p z, HasDerivAt (fun q ↦ f q z) (df p z) p) (a b p : ℝ) :
    HasDerivAt (fun q ↦ ∫ z in a..b, f q z) (∫ z in a..b, df p z) p := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn
    (hdc.continuousOn (s := Icc (p-1) (p+1) ×ˢ Set.uIcc a b))
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := df) (s := Icc (p-1) (p+1)) (bound := fun _ ↦ C)
    (Icc_mem_nhds (by linarith) (by linarith)) ?_ ?_ ?_ ?_
    (intervalIntegrable_const) ?_).2
  · exact .of_forall fun q ↦ (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  · exact (hdc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact .of_forall fun z hz q hq ↦ hC (q,z) ⟨hq, Set.uIoc_subset_uIcc hz⟩
  · exact .of_forall fun z _ q _ ↦ hd q z

/-- OC1.9: the unnormalized first-moment integral. -/
def moment (k : ℕ) (K d L : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..L, z^k * Real.exp (K*(z^2+2*d*z))

/-- OC1.9's tilted moments retain the entire finite support. -/
def mean (k : ℕ) (K d L : ℝ) : ℝ := moment k K d L / mass K d L

theorem mass_derivative_d (K d L : ℝ) :
    HasDerivAt (fun q ↦ mass K q L) (2*K*moment 1 K d L) d := by
  have h := compact_integral_derivative
    (fun q z ↦ Real.exp (K*(z^2+2*q*z)))
    (fun q z ↦ 2*K*z*Real.exp (K*(z^2+2*q*z)))
    (by fun_prop) (by fun_prop) (fun q z ↦ by
      have hp : HasDerivAt (fun q : ℝ ↦ K*(z^2+2*q*z)) (2*K*z) q := by
        convert (((hasDerivAt_id q).const_mul 2).mul_const z |>.const_add (z^2)).const_mul K using 1 <;> (try dsimp [id, Function.comp_def, accuracy]) ; (first | rfl | ring)
      convert hp.exp using 1; (first | rfl | ring)) 0 L d
  convert h using 1 <;> (try rfl)
  unfold moment
  simp only [pow_one, ← intervalIntegral.integral_const_mul]
  congr 1
  ext z
  ring

theorem mass_derivative_K (K d L : ℝ) :
    HasDerivAt (fun q ↦ mass q d L) (moment 2 K d L + 2*d*moment 1 K d L) K := by
  have h := compact_integral_derivative
    (fun q z ↦ Real.exp (q*(z^2+2*d*z)))
    (fun q z ↦ (z^2+2*d*z)*Real.exp (q*(z^2+2*d*z)))
    (by fun_prop) (by fun_prop) (fun q z ↦ by
      convert ((hasDerivAt_id q).mul_const (z^2+2*d*z)).exp using 1 <;> (try dsimp [id, Function.comp_def, accuracy]) ; (first | rfl | ring)) 0 L K
  convert h using 1 <;> (try rfl)
  unfold moment
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
    ((show Continuous (fun z : ℝ ↦ z^2 * Real.exp (K*(z^2+2*d*z))) by fun_prop).intervalIntegrable 0 L)
    ((show Continuous (fun z : ℝ ↦ 2*d*(z^1 * Real.exp (K*(z^2+2*d*z)))) by fun_prop).intervalIntegrable 0 L)]
  apply intervalIntegral.integral_congr
  intro z _
  simp only [pow_one]
  ring

theorem mass_derivative_L (K d L : ℝ) :
    HasDerivAt (mass K d) (Real.exp (K*(L^2+2*d*L))) L :=
  (show Continuous (fun z : ℝ ↦ Real.exp (K*(z^2+2*d*z))) by fun_prop).integral_hasStrictDerivAt 0 L |>.hasDerivAt

theorem moment_one_pos (K d : ℝ) {L : ℝ} (hL : 0 < L) : 0 < moment 1 K d L := by
  apply intervalIntegral.integral_pos hL (by fun_prop)
  · intro z hz; exact mul_nonneg (pow_nonneg hz.1.le _) (Real.exp_pos _).le
  · refine ⟨L, ⟨hL.le, le_rfl⟩, ?_⟩
    exact mul_pos (pow_pos hL _) (Real.exp_pos _)

/-- The exact derivative of the symmetric scale ratio with respect to advantage. -/
theorem accuracy_derivative_d (K d : ℝ) {L : ℝ} (hL : 0 < L) :
    HasDerivAt (fun q ↦ accuracy K q L)
      (2*K*(moment 1 K d L*mass K (-d) L + mass K d L*moment 1 K (-d) L) /
        (mass K d L+mass K (-d) L)^2) d := by
  have hp := mass_derivative_d K d L
  have hm := (mass_derivative_d K (-d) L).comp d (hasDerivAt_neg d)
  convert hp.div (hp.add hm) (ne_of_gt (add_pos (mass_pos K d hL) (mass_pos K (-d) hL))) using 1 <;> (try dsimp [id, Function.comp_def, accuracy]) <;> (first | rfl | ring)

/-- Strictness in OC1.9 comes from positive first moments, not an assumed accuracy order. -/
theorem accuracy_derivative_d_pos {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (d : ℝ) :
    0 < deriv (fun q ↦ accuracy K q L) d := by
  rw [(accuracy_derivative_d K d hL).deriv]
  exact div_pos (mul_pos (mul_pos (by norm_num) hK)
    (add_pos (mul_pos (moment_one_pos K d hL) (mass_pos K (-d) hL))
      (mul_pos (mass_pos K d hL) (moment_one_pos K (-d) hL))))
    (sq_pos_of_pos (add_pos (mass_pos K d hL) (mass_pos K (-d) hL)))

/-- A strictly nonchance retained scale gives a nonempty positive-advantage
interval of excess over the exact scalar probability. -/
theorem small_advantage_gap {K L q : ℝ} (hL : 0 < L) (hq : 1/2 < q) :
    ∃ δ > 0, ∀ d ∈ Ioo (0:ℝ) δ, 0 < q-accuracy K d L := by
  have hc := (accuracy_derivative_d K 0 hL).continuousAt
  have hev : ∀ᶠ d in 𝓝 (0:ℝ), accuracy K d L < q :=
    hc.eventually (gt_mem_nhds (by simpa only [accuracy_zero K hL] using hq))
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ,hδ,fun d h ↦ sub_pos.mpr (hd ?_)⟩
  simpa [Real.dist_eq, abs_of_pos h.1] using h.2

end
end MindFormal.ScalarExit
