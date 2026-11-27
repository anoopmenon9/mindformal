import MindFormal.Tools.A617Judgment.EpisodeCornerBank
set_option linter.style.header false

/-! The limiting bank has row mass A. In particular its Euclidean row
ceiling stays bounded while the finite acquisition settings are chosen. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix Finset
open scoped BigOperators Topology
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem bindingRow_nonneg (G : Generator I) (d : I → ℝ) (hd : ∀ i, 0 < d i)
    {A rate : ℝ} (hA : 0 ≤ A) (hrate : 0 < rate) (i j : I) :
    0 ≤ bindingRow G d A rate i j := by
  let : Nonempty I := ⟨i⟩
  exact div_nonneg (mul_nonneg (mul_nonneg hA (hd j).le)
    (G.resolvent_nonneg hrate j i)) (hd i).le

theorem bindingRow_pos (G : Generator I) (hir : G.Irreducible)
    (d : I → ℝ) (hd : ∀ i, 0 < d i) {A rate : ℝ}
    (hA : 0 < A) (hrate : 0 < rate) (i j : I) :
    0 < bindingRow G d A rate i j :=
  div_pos (mul_pos (mul_pos hA (hd j)) (G.resolvent_pos hir hrate j i)) (hd i)

theorem bindingRow_sum (G : Generator I) (d : I → ℝ)
    (hd : d ᵥ* G.Q = 0) (hdpos : ∀ i, 0 < d i) {rate : ℝ} (hrate : 0 < rate)
    (A : ℝ) (i : I) : ∑ j, bindingRow G d A rate i j = A := by
  have he := congrFun (G.stationary_resolvent d hd hrate) i
  change (∑ j, d j*G.resolvent rate j i) = d i at he
  calc
    _ = A/d i*(∑ j, d j*G.resolvent rate j i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [bindingRow]
      ring
    _ = A := by rw [he]; field_simp [ne_of_gt (hdpos i)]

theorem bindingRow_euclidean_bound (G : Generator I) (d : I → ℝ)
    (hd : d ᵥ* G.Q = 0) (hdpos : ∀ i, 0 < d i)
    {A rate : ℝ} (hA : 0 ≤ A) (hrate : 0 < rate) (i : I) :
    ‖WithLp.toLp 2 (bindingRow G d A rate i)‖ ≤ A := by
  have hs := Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (fun j _ ↦ bindingRow_nonneg G d hdpos hA hrate i j)
  rw [bindingRow_sum G d hd hdpos hrate] at hs
  have he : ‖WithLp.toLp 2 (bindingRow G d A rate i)‖^2 =
      ∑ j, (bindingRow G d A rate i j)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  nlinarith [norm_nonneg (WithLp.toLp 2 (bindingRow G d A rate i))]

def cornerCeiling (G : Generator I) (d : I → ℝ) (rate σ g t : ℝ) : ℝ :=
  ‖fun i ↦ ‖WithLp.toLp 2 (cornerForce G d rate σ g t i)‖/
    ((1-t^2)*cornerAmplitude σ g t*d i)‖

theorem cornerCeiling_continuousAt (G : Generator I) (d : I → ℝ)
    (hdpos : ∀ i, 0 < d i) (rate σ : ℝ) {g : ℝ} (hg : g < 1) :
    ContinuousAt (cornerCeiling G d rate σ g) 0 := by
  have hA := cornerAmplitude_continuousAt σ g
  have hp : ContinuousAt (fun t ↦ fun i ↦ ‖WithLp.toLp 2 (cornerForce G d rate σ g t i)‖/
      ((1-t^2)*cornerAmplitude σ g t*d i)) 0 := by
    apply continuousAt_pi.mpr
    intro i
    have hf := cornerForce_continuousAt G d rate σ g i
    have hfn := ((PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).continuousAt.comp hf).norm
    apply hfn.div (by fun_prop)
    simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,sub_zero,
      cornerAmplitude_zero,one_mul]
    exact ne_of_gt (mul_pos (sub_pos.mpr hg) (hdpos i))
  exact hp.norm

theorem cornerCeiling_zero_bound (G : Generator I) (d : I → ℝ)
    (hd : d ᵥ* G.Q = 0) (hdpos : ∀ i, 0 < d i)
    {rate g : ℝ} (hrate : 0 < rate) (hg : g < 1) (σ : ℝ) :
    cornerCeiling G d rate σ g 0 ≤ 1-g := by
  have hA : 0 < 1-g := sub_pos.mpr hg
  unfold cornerCeiling
  apply (pi_norm_le_iff_of_nonneg hA.le).mpr
  intro i
  have hμ : 0 < (1-g)*d i := mul_pos hA (hdpos i)
  have he := corner_balance G d rate σ g hdpos i
  rw [cornerMatrix_zero,Matrix.smul_mulVec,Matrix.one_mulVec] at he
  simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,sub_zero,
    cornerAmplitude_zero,one_mul,he,WithLp.toLp_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hμ,
    mul_div_cancel_left₀ _ (ne_of_gt hμ)]
  rw [abs_of_nonneg (norm_nonneg _)]
  exact bindingRow_euclidean_bound G d hd hdpos hA.le hrate i

end
end MindFormal.A617Judgment.Episodes
