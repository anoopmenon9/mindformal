import MindFormal.Tools.Corridor
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

/-- 02.12: coordinate projection onto the symmetric maximum-norm box of
radius R >= 0, used only to construct a global cutoff drift. -/
def vectorClamp {I : Type*} (R : ℝ) (hR : 0 ≤ R) (z : I → ℝ) : I → ℝ :=
  fun i ↦ (Set.projIcc (-R) R (by linarith) (z i) : ℝ)

/-- 02.12. On a finite real coordinate space, clamping each coordinate to
[-R,R] for R >= 0 is one-Lipschitz in the maximum norm. This proves the
cutoff map estimate needed for the locally Lipschitz construction. -/
theorem vectorClamp_lipschitz {I : Type*} [Fintype I] {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith 1 (@vectorClamp I R hR) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (dist_nonneg (x := x) (y := y))).mpr
  intro i
  have hs := (LipschitzWith.projIcc (show -R ≤ R by linarith)).dist_le_mul (x i) (y i)
  have hi : ‖x i - y i‖ ≤ ‖x - y‖ := norm_le_pi_norm (x - y) i
  simpa [vectorClamp, Subtype.dist_eq, dist_eq_norm] using
    hs.trans (by simpa [dist_eq_norm] using hi)

/-- 02.12. For R >= 0 and a finite real coordinate space, the coordinate
clamp lies in the closed maximum-norm ball of radius R. Every point already
in that ball is fixed by clamping. -/
theorem vectorClamp_ball {I : Type*} [Fintype I] {R : ℝ} (hR : 0 ≤ R) (z : I → ℝ) :
    vectorClamp R hR z ∈ Metric.closedBall 0 R ∧
      (‖z‖ ≤ R → vectorClamp R hR z = z) := by
  constructor
  · rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg hR).mpr
    intro i
    exact abs_le.mpr (Set.projIcc (-R) R (by linarith) (z i)).property
  · intro hz
    funext i
    have hi := (pi_norm_le_iff_of_nonneg hR).mp hz i
    exact congrArg Subtype.val (Set.projIcc_of_mem (by linarith) (abs_le.mp hi))

/-- 02.12. On a finite real coordinate set, for a nonnegative box radius,
coordinate clamping cannot increase
the maximum norm. This preserves the original drift's linear-growth constant
when the cutoff drift is formed by precomposing with the clamp. -/
theorem vectorClamp_norm {I : Type*} [Fintype I] {R : ℝ} (hR : 0 ≤ R) (z : I → ℝ) :
    ‖vectorClamp R hR z‖ ≤ ‖z‖ := by
  have hz : vectorClamp R hR (0 : I → ℝ) = 0 :=
    (vectorClamp_ball hR 0).2 (by simpa using hR)
  have he := (vectorClamp_lipschitz (I := I) hR).dist_le_mul z 0
  simpa [hz, dist_zero_right] using he

end
end MindFormal
