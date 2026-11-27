import MindFormal.Tools.A630TwoRaces.ScalarFlow
import MindFormal.Tools.A630TwoRaces.Depth
set_option linter.style.header false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal

structure ChainParameters where
  (A B g : ℝ)
  A_pos : 0 < A
  AB : A < B
  g_pos : 0 < g
  sum_lt : A + B + 2 * g < 1

namespace ChainParameters
variable (P : ChainParameters)
def pool : ℝ := 1 / (1 - P.A - P.B - 2 * P.g)
def u : ℝ := (P.A + P.g) * P.pool
def w : ℝ := (P.B + P.g) * P.pool / P.A
def gate : ℝ := P.g * (1 + P.u) / ((1 - P.g) * P.w)
def headTarget (x : ℝ) : ℝ := max (P.u / (1 + P.u + P.w * max x 0) - P.g) 0
def followTarget (x : ℝ) : ℝ :=
  max (P.w * max x 0 / (1 + P.u + P.w * max x 0) - P.g) 0
def field (x : ℝ) : ℝ := P.headTarget x - x

theorem pool_pos : 0 < P.pool := by
  unfold pool
  exact div_pos (by norm_num) (by linarith [P.sum_lt])
theorem u_pos : 0 < P.u := mul_pos (by linarith [P.A_pos,P.g_pos]) P.pool_pos
theorem w_pos : 0 < P.w :=
  div_pos (mul_pos (by linarith [P.A_pos,P.AB,P.g_pos]) P.pool_pos) P.A_pos
theorem g_lt : P.g < 1 := by linarith [P.A_pos,P.AB,P.sum_lt]
theorem denom_pos (x : ℝ) : 0 < 1 + P.u + P.w * max x 0 := by
  have := P.u_pos
  have := mul_nonneg P.w_pos.le (le_max_right x 0)
  linarith

theorem pool_eq : 1 + P.u + P.w * P.A = P.pool := by
  have hd : (1 - P.A - P.B - 2 * P.g) ≠ 0 := by linarith [P.sum_lt]
  have hp : P.pool * (1 - P.A - P.B - 2 * P.g) = 1 := by
    exact div_mul_cancel₀ 1 hd
  have hw : P.w * P.A = (P.B + P.g) * P.pool := by
    unfold w
    exact div_mul_cancel₀ _ P.A_pos.ne'
  rw [hw]
  dsimp [u]
  nlinarith

theorem head_root : P.headTarget P.A = P.A := by
  unfold headTarget
  rw [max_eq_left P.A_pos.le,P.pool_eq]
  unfold u
  rw [mul_div_cancel_right₀ _ P.pool_pos.ne']
  simpa using max_eq_left P.A_pos.le

theorem follow_root : P.followTarget P.A = P.B := by
  unfold followTarget
  rw [max_eq_left P.A_pos.le,P.pool_eq]
  have he : P.w * P.A / P.pool = P.B + P.g := by
    unfold w
    rw [div_mul_cancel₀ _ P.A_pos.ne',mul_div_cancel_right₀ _ P.pool_pos.ne']
  rw [he]
  have hB : 0 ≤ P.B := P.A_pos.le.trans P.AB.le
  simpa using max_eq_left hB

theorem head_antitone : Antitone P.headTarget := by
  intro x y hxy
  unfold headTarget
  apply max_le_max _ le_rfl
  apply sub_le_sub_right
  exact div_le_div_of_nonneg_left P.u_pos.le (P.denom_pos x)
    (by nlinarith [max_le_max hxy (le_refl (0 : ℝ)),P.w_pos])

theorem share_lipschitz : LipschitzWith (P.u * P.w).toNNReal
    (fun x : ℝ ↦ P.u / (1 + P.u + P.w * max x 0)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hpx := P.denom_pos x
  have hpy := P.denom_pos y
  have hd : P.u / (1 + P.u + P.w * max x 0) -
      P.u / (1 + P.u + P.w * max y 0) =
      P.u * P.w * (max y 0 - max x 0) /
        ((1 + P.u + P.w * max x 0) * (1 + P.u + P.w * max y 0)) := by
    field_simp
    ring
  rw [Real.dist_eq,Real.dist_eq,hd,abs_div,abs_mul,
    abs_of_pos (mul_pos hpx hpy),abs_of_pos (mul_pos P.u_pos P.w_pos),
    Real.coe_toNNReal _ (mul_pos P.u_pos P.w_pos).le,
    div_le_iff₀ (mul_pos hpx hpy)]
  have hx : 1 ≤ 1 + P.u + P.w * max x 0 := by
    nlinarith [P.u_pos,mul_nonneg P.w_pos.le (le_max_right x 0)]
  have hy : 1 ≤ 1 + P.u + P.w * max y 0 := by
    nlinarith [P.u_pos,mul_nonneg P.w_pos.le (le_max_right y 0)]
  have hprod : 1 ≤ (1 + P.u + P.w * max x 0) * (1 + P.u + P.w * max y 0) :=
    (mul_le_mul hx hy (by norm_num) (by linarith)).trans' (by norm_num)
  have hab : |max y 0 - max x 0| ≤ |x - y| := by
    rw [abs_sub_comm]
    exact abs_max_sub_max_le_abs x y 0
  exact (mul_le_mul_of_nonneg_left hab (mul_pos P.u_pos P.w_pos).le).trans
    (le_mul_of_one_le_right (mul_nonneg (mul_pos P.u_pos P.w_pos).le (abs_nonneg _)) hprod)

theorem target_lipschitz : LipschitzWith (P.u * P.w).toNNReal P.headTarget := by
  have h : LipschitzWith (P.u * P.w).toNNReal
      (fun x : ℝ ↦ P.u / (1 + P.u + P.w * max x 0) - P.g) := by
    simpa using P.share_lipschitz.sub (LipschitzWith.const P.g)
  exact h.max_const 0

theorem field_lipschitz : LipschitzWith ((P.u * P.w).toNNReal + 1) P.field :=
  P.target_lipschitz.sub LipschitzWith.id

def head : ℝ → ℝ := globalPath P.field_lipschitz 0
def follow : ℝ → ℝ := expConv 1 0 (fun t ↦ P.followTarget (P.head t))

theorem head_solution : ScalarSolution P.field P.head ∧ P.head 0 = 0 :=
  globalPath_solution P.field_lipschitz 0

theorem head_below {t : ℝ} (ht : 0 ≤ t) : P.head t < P.A :=
  (scalarSolution_side P.field_lipschitz P.head_solution.1
    (show P.field P.A = 0 by rw [field,P.head_root]; ring)).2
    (by rw [P.head_solution.2]; exact P.A_pos) t ht

theorem head_formula {t : ℝ} (ht : 0 ≤ t) :
    P.head t = expConv 1 0 (fun s ↦ P.headTarget (P.head s)) t := by
  have hx := P.head_solution.1
  have hT : ContinuousOn (fun s ↦ P.headTarget (P.head s)) (Ici 0) :=
    P.target_lipschitz.continuous.comp_continuousOn hx.continuous
  have hint : IntervalIntegrable (fun s ↦ Real.exp s * P.headTarget (P.head s)) volume 0 t :=
    ContinuousOn.intervalIntegrable ((Real.continuous_exp.continuousOn.mul hT).mono
      (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    ((Real.continuous_exp.continuousOn.mul hx.continuous).mono Icc_subset_Ici_self)
    (fun s hs ↦ by
      have h := (Real.hasDerivAt_exp s).mul (hx.inner s hs.1)
      convert h using 1
      dsimp [field]
      ring) hint
  change (∫ y in (0 : ℝ)..t, Real.exp y * P.headTarget (P.head y)) =
    Real.exp t * P.head t - Real.exp 0 * P.head 0 at he
  rw [P.head_solution.2,Real.exp_zero,mul_zero,sub_zero] at he
  unfold expConv
  norm_num only [one_mul,neg_one_mul,mul_zero,zero_add]
  rw [he,← mul_assoc,← Real.exp_add]
  simp

theorem head_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ P.head t := by
  rw [P.head_formula ht,expConv]
  apply mul_nonneg (Real.exp_pos _).le
  norm_num only [mul_zero,zero_add,one_mul]
  exact intervalIntegral.integral_nonneg ht (fun s _ ↦
    mul_nonneg (Real.exp_pos _).le (le_max_right _ _))

theorem head_tendsto : Tendsto P.head atTop (𝓝 P.A) := by
  apply scalarSolution_from_below P.field_lipschitz P.head_solution.1
    (show P.field P.A = 0 by rw [field,P.head_root]; ring)
  · intro y hy
    have hh := P.head_antitone hy.le
    rw [P.head_root] at hh
    dsimp [field]
    linarith
  · rw [P.head_solution.2]
    exact P.A_pos

theorem follow_continuous : Continuous P.followTarget := by
  unfold followTarget
  refine Continuous.max (Continuous.sub (Continuous.div (by fun_prop) (by fun_prop) ?_)
    continuous_const) continuous_const
  exact fun x ↦ (P.denom_pos x).ne'

theorem follow_tendsto : Tendsto P.follow atTop (𝓝 P.B) := by
  have hc := P.follow_continuous.comp_continuousOn P.head_solution.1.continuous
  have hl := (P.follow_continuous.tendsto P.A).comp P.head_tendsto
  rw [P.follow_root] at hl
  change Tendsto (fun t ↦ P.follow t) atTop (𝓝 P.B)
  simpa [follow,expConv] using exp_convolution_tendsto 0 hc hl

theorem head_envelope {t : ℝ} (ht : 0 ≤ t) :
    P.A * (1 - Real.exp (-t)) ≤ P.head t ∧
      P.head t ≤ min P.A (P.headTarget 0 * (1 - Real.exp (-t))) := by
  have hi : IntervalIntegrable (fun s ↦ P.headTarget (P.head s)) volume 0 t :=
    ContinuousOn.intervalIntegrable
      ((P.target_lipschitz.continuous.comp_continuousOn
        P.head_solution.1.continuous).mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self))
  have hlo := expConv_mono (by norm_num : (0 : ℝ) < 1) ht (le_refl (0 : ℝ))
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ P.A) volume 0 t) hi
    (fun s hs ↦ by simpa only [P.head_root] using P.head_antitone (P.head_below hs.1).le)
  have hhi := expConv_mono (by norm_num : (0 : ℝ) < 1) ht (le_refl (0 : ℝ)) hi
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ P.headTarget 0) volume 0 t)
    (fun s hs ↦ P.head_antitone (P.head_nonneg hs.1))
  rw [← P.head_formula ht] at hlo hhi
  simp only [expConv_constant (by norm_num : (0 : ℝ) < 1),depthKernel,expSeries,
    mul_one, neg_one_mul] at hlo hhi
  exact ⟨hlo,le_min (P.head_below ht).le hhi⟩

theorem gate_bounds : 0 < P.gate ∧ P.gate < P.A := by
  have hd : 0 < (1 - P.g) * P.w := mul_pos (by linarith [P.g_lt]) P.w_pos
  refine ⟨div_pos (mul_pos P.g_pos (by linarith [P.u_pos])) hd,?_⟩
  unfold gate
  rw [div_lt_iff₀ hd]
  have hr : P.w * P.A = (P.B + P.g) * P.pool := by
    unfold w
    exact div_mul_cancel₀ _ P.A_pos.ne'
  have he : P.A * ((1 - P.g) * P.w) - P.g * (1 + P.u) = P.B * P.pool := by
    calc
      _ = P.w * P.A - P.g * (1 + P.u + P.w * P.A) := by ring
      _ = (P.B + P.g) * P.pool - P.g * P.pool := by rw [P.pool_eq,hr]
      _ = _ := by ring
  have hh := mul_pos (P.A_pos.trans P.AB) P.pool_pos
  linarith

theorem follow_zero_of_below {x : ℝ} (hx : 0 ≤ x) (hxg : x ≤ P.gate) :
    P.followTarget x = 0 := by
  have hd : 0 < (1 - P.g) * P.w := mul_pos (by linarith [P.g_lt]) P.w_pos
  have hh := (le_div_iff₀ hd).mp hxg
  unfold followTarget
  rw [max_eq_left hx]
  apply max_eq_right
  have hp : 0 < 1 + P.u + P.w * x := by simpa only [max_eq_left hx] using P.denom_pos x
  have h := (div_le_iff₀ hp).mpr (show P.w * x ≤ P.g * (1 + P.u + P.w * x) by
    nlinarith)
  linarith

end ChainParameters
end
end MindFormal.A630TwoRaces
