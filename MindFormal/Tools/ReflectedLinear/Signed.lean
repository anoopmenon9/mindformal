import MindFormal.Tools.ReflectedLinear.Deterministic
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! The signed rate-one equation on a closed finite interval, with right
derivatives at the entering endpoint. No reflection or noise is presumed. -/
namespace MindFormal.ReflectedLinear
noncomputable section
open Set

theorem signed_constant_response {a b c : ℝ} (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt f (c-f t) (Ici t) t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    f t = c+(f a-c)*Real.exp (-(t-a)) := by
  let Z := fun s ↦ Real.exp (s-a)*(f s-c)
  have hZ : ContinuousOn Z (Icc a b) := by
    exact ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).continuousOn).mul
      (hf.sub continuousOn_const)
  have hZd (s : ℝ) (hs : s ∈ Ico a b) : HasDerivWithinAt Z 0 (Ici s) s := by
    have he := ((hasDerivAt_id s).sub_const a).exp.hasDerivWithinAt (s := Ici s)
    convert he.mul ((hd s hs).sub_const c) using 1 <;> first | rfl | ring
  have hupper := image_le_of_deriv_right_le_deriv_boundary
    (f := Z) (f' := fun _ ↦ (0 : ℝ)) (B := fun _ ↦ Z a) (B' := fun _ ↦ (0 : ℝ))
    hZ hZd le_rfl continuousOn_const (fun s _ ↦ (hasDerivAt_const s (Z a)).hasDerivWithinAt)
    (fun _ _ ↦ le_rfl) ht
  have hlower := image_le_of_deriv_right_le_deriv_boundary
    (f := fun s ↦ -Z s) (f' := fun _ ↦ (0 : ℝ)) (B := fun _ ↦ -Z a) (B' := fun _ ↦ (0 : ℝ))
    hZ.neg (fun s hs ↦ by convert (hZd s hs).neg using 1; first | rfl | norm_num)
    le_rfl continuousOn_const (fun s _ ↦ (hasDerivAt_const s (-Z a)).hasDerivWithinAt)
    (fun _ _ ↦ le_rfl) ht
  have heq : Real.exp (t-a)*(f t-c) = f a-c := by
    have hh : Z t = Z a := le_antisymm hupper (by linarith)
    simpa only [Z,sub_self,Real.exp_zero,one_mul] using hh
  have he : Real.exp (-(t-a))*Real.exp (t-a) = 1 := by rw [← Real.exp_add]; simp
  have hh := congrArg (fun z : ℝ ↦ Real.exp (-(t-a))*z) heq
  rw [← mul_assoc,he,one_mul] at hh
  linarith

end
end MindFormal.ReflectedLinear
