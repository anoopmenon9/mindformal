import MindFormal.Tools.ScalarExit.Threshold
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.ScalarExit
noncomputable section
open Set Filter Topology

/-- A registered bounded lead scale with a freely chosen interior slope. -/
def clippedScale (L k x : ℝ) : ℝ := max (1/2) (min 1 (3/4+k*(x-L)))

theorem clippedScale_range (L k x : ℝ) : clippedScale L k x ∈ Icc (1/2:ℝ) 1 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clippedScale_monotone (L : ℝ) {k : ℝ} (hk : 0 ≤ k) : Monotone (clippedScale L k) := by
  intro x y hxy
  apply max_le_max le_rfl
  apply min_le_min le_rfl
  nlinarith

theorem clippedScale_zero {L k : ℝ} (h : 1/4 ≤ k*L) : clippedScale L k 0=1/2 := by
  dsimp [clippedScale]
  rw [max_eq_left]
  exact (min_le_right _ _).trans (by nlinarith)

theorem clippedScale_derivative (L k : ℝ) : HasDerivAt (clippedScale L k) k L := by
  have hf : HasDerivAt (fun x ↦ 3/4+k*(x-L)) k L := by
    convert (((hasDerivAt_id L).sub_const L).const_mul k).const_add (3/4) using 1 <;> simp
  have he : clippedScale L k =ᶠ[𝓝 L] fun x ↦ 3/4+k*(x-L) := by
    have hh := hf.continuousAt.eventually (Ioo_mem_nhds (a := (1/2:ℝ)) (b := 1) (by norm_num) (by norm_num))
    filter_upwards [hh] with x hx
    exact max_eq_right (by rw [min_eq_right hx.2.le]; exact hx.1.le) |>.trans (min_eq_right hx.2.le)
  exact hf.congr_of_eventuallyEq he

/-- The admitted lead-scale class has both threshold signs. Flat and steep
retained scales satisfy the same range, zero and monotonicity requirements. -/
theorem no_universal_threshold_sign {K d L : ℝ} (hK : 0<K) (hd : 0<d) (hL : 0<L) :
    ∃ F G : ℝ → ℝ,
      (∀ x, F x ∈ Icc (1/2:ℝ) 1 ∧ G x ∈ Icc (1/2:ℝ) 1) ∧
      F 0=1/2 ∧ G 0=1/2 ∧ Monotone F ∧ Monotone G ∧
      deriv (fun x ↦ F x-accuracy K d x) L<0 ∧
      0<deriv (fun x ↦ G x-accuracy K d x) L := by
  let p := deriv (accuracy K d) L
  have hp : 0<p := accuracy_derivative_L_pos hK hd hL
  let k := 2*p+1/L
  have hk : 0<k := by dsimp [k]; positivity
  have hkL : 1/4 ≤ k*L := by
    dsimp [k]
    rw [add_mul,one_div_mul_cancel hL.ne']
    nlinarith [mul_pos hp hL]
  refine ⟨fun _ ↦ 1/2,clippedScale L k,fun x ↦ ⟨by norm_num,clippedScale_range L k x⟩,
    rfl,clippedScale_zero hkL,monotone_const,clippedScale_monotone L hk.le,?_,?_⟩
  · have hh := (hasDerivAt_const L (1/2:ℝ)).sub (accuracy_derivative_L K d hL)
    change deriv ((fun _ ↦ (1/2:ℝ))-accuracy K d) L<0
    rw [hh.deriv]
    have he := (accuracy_derivative_L K d hL).deriv
    dsimp [p] at hp
    linarith
  · have hh := (clippedScale_derivative L k).sub (accuracy_derivative_L K d hL)
    change 0<deriv (clippedScale L k-accuracy K d) L
    rw [hh.deriv]
    have he := (accuracy_derivative_L K d hL).deriv
    dsimp [k,p] at *
    have hpL : (0:ℝ)<1/L := by positivity
    linarith

end
end MindFormal.ScalarExit
