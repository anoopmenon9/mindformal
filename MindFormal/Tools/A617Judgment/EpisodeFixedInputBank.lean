import MindFormal.Tools.A617Judgment.EpisodeBindingBounds
set_option linter.style.header false

/-! Fast activity and dominant binding with the training input held
fixed. A common dose bound uses only an occupancy floor and row mass;
it does not use any conditional entry of the presentation table. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix Filter Set
open scoped BigOperators Topology NNReal
variable {I : Type*} [Fintype I] [DecidableEq I]

def fixedInputMatrix (G : Generator I) (d : I → ℝ) (rate A t : ℝ) (i : I) : Matrix I I ℝ :=
  cornerMatrix G d rate 0 (1-A) t i

def fixedInputForce (G : Generator I) (d : I → ℝ) (rate A U t : ℝ) (i : I) : I → ℝ :=
  fun j ↦ t^2*U*cornerCross G d rate 0 (1-A) t j i+
    (1-t^2)*cornerTrace G d rate 0 (1-A) t j i

def fixedInputCeiling (G : Generator I) (d : I → ℝ) (rate A U t : ℝ) : ℝ :=
  ‖fun i ↦ ‖WithLp.toLp 2 (fixedInputForce G d rate A U t i)‖/((1-t^2)*A*d i)‖

theorem fixedInputForce_continuousAt (G : Generator I) (d : I → ℝ)
    (rate A U : ℝ) (i : I) : ContinuousAt (fun t ↦ fixedInputForce G d rate A U t i) 0 := by
  have hK := cornerCross_continuousAt G d rate 0 (1-A)
  have hH := cornerTrace_continuousAt G d rate 0 (1-A)
  apply continuousAt_pi.mpr
  intro j
  have hKji := ((continuous_apply i).continuousAt).comp
    (((continuous_apply j).continuousAt).comp hK)
  have hHji := ((continuous_apply i).continuousAt).comp
    (((continuous_apply j).continuousAt).comp hH)
  dsimp only [fixedInputForce]
  fun_prop

@[simp] theorem fixedInputForce_zero (G : Generator I) (d : I → ℝ)
    (rate A U : ℝ) (i j : I) :
    fixedInputForce G d rate A U 0 i j = A^2*d j*G.resolvent rate j i := by
  simp [fixedInputForce]

@[simp] theorem fixedInputMatrix_zero (G : Generator I) (d : I → ℝ)
    (rate A : ℝ) (i : I) : fixedInputMatrix G d rate A 0 i = (A*d i) • 1 := by
  simp [fixedInputMatrix]

theorem fixedInput_balance (G : Generator I) (d : I → ℝ) (rate A U : ℝ)
    (hd : ∀ i, 0 < d i) (i : I) :
    fixedInputForce G d rate A U 0 i =
      fixedInputMatrix G d rate A 0 i *ᵥ bindingRow G d A rate i := by
  ext j
  simp only [fixedInputForce_zero,fixedInputMatrix_zero,Matrix.smul_mulVec,
    Matrix.one_mulVec,Pi.smul_apply,smul_eq_mul,bindingRow]
  field_simp [ne_of_gt (hd i)]

theorem fixedInputCeiling_continuousAt (G : Generator I) (d : I → ℝ)
    (hdpos : ∀ i, 0 < d i) (rate U : ℝ) {A : ℝ} (hA : 0 < A) :
    ContinuousAt (fixedInputCeiling G d rate A U) 0 := by
  unfold fixedInputCeiling
  apply ContinuousAt.norm
  apply continuousAt_pi.mpr
  intro i
  have hf := fixedInputForce_continuousAt G d rate A U i
  have hfn := ((PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).continuousAt.comp hf).norm
  apply hfn.div (by fun_prop)
  simpa using ne_of_gt (mul_pos hA (hdpos i))

theorem fixedInputCeiling_zero_bound (G : Generator I) (d : I → ℝ)
    (hd : d ᵥ* G.Q = 0) (hdpos : ∀ i, 0 < d i)
    {rate A : ℝ} (hrate : 0 < rate) (hA : 0 < A) (U : ℝ) :
    fixedInputCeiling G d rate A U 0 ≤ A := by
  unfold fixedInputCeiling
  apply (pi_norm_le_iff_of_nonneg hA.le).mpr
  intro i
  have hμ : 0 < A*d i := mul_pos hA (hdpos i)
  have he := fixedInput_balance G d rate A U hdpos i
  rw [fixedInputMatrix_zero,Matrix.smul_mulVec,Matrix.one_mulVec] at he
  simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,sub_zero,one_mul,
    he,WithLp.toLp_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hμ,
    mul_div_cancel_left₀ _ (ne_of_gt hμ)]
  rw [abs_of_nonneg (norm_nonneg _)]
  exact bindingRow_euclidean_bound G d hd hdpos hA.le hrate i

theorem finite_common_dose {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ Real.exp (-c*D) < ε/2 := by
  have ht : Tendsto (fun D : ℝ ↦ Real.exp (-c*D)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul,id_eq] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
  exact ((eventually_gt_atTop (0 : ℝ)).and
    (ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε/2)))).exists

variable [MeasurableSpace I] [MeasurableSingletonClass I] [TopologicalSpace I]
  [DiscreteTopology I] [Nonempty I]

theorem fixed_input_bank_at_dose (G : Generator I) (hir : G.Irreducible)
    (d : I → ℝ) (hd : d ᵥ* G.Q = 0) (hds : ∑ i, d i = 1) (hdpos : ∀ i, 0 < d i)
    {rate A Alo dmin dose ε : ℝ} (hrate : 0 < rate) (hAlo : 0 < Alo)
    (hA : Alo ≤ A) (hA1 : A ≤ 1) (hdmin : 0 < dmin) (hfloor : ∀ i, dmin ≤ d i)
    (hdose : 0 < dose) (hε : 0 < ε)
    (htail : Real.exp (-(Alo * dmin / 2) * dose) < ε / 2) (U : ℝ)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ G.Q i i) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j,
      |matrixLearningCoordinates (fixedInputMatrix G d rate A t i) 1
        (fixedInputForce G d rate A U t i) dose j-bindingRow G d A rate i j| < ε := by
  let c := Alo*dmin/2
  have hc : 0 < c := by dsimp [c]; positivity
  have hA0 := hAlo.trans_le hA
  apply Filter.eventually_all.mpr
  intro i
  have hco : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ v : I → ℝ,
      c*(∑ j, v j^2) ≤ v ⬝ᵥ (fixedInputMatrix G d rate A t i *ᵥ v) := by
    have hh := corner_eventually_coercive G hir d hd hds hdpos hrate
      (by linarith : 1-A < 1) 0 q hq hcap i
    filter_upwards [hh] with t ht
    intro v
    have hmul := mul_le_mul hA (hfloor i) hdmin.le hA0.le
    have hcoeff : c ≤ (1-(1-A))*d i/2 := by dsimp [c]; nlinarith
    exact (mul_le_mul_of_nonneg_right hcoeff
      (Finset.sum_nonneg fun j _ ↦ sq_nonneg (v j))).trans (ht v)
  have hr : Tendsto (fun t ↦ ‖WithLp.toLp 2
      (fixedInputForce G d rate A U t i-
        fixedInputMatrix G d rate A t i *ᵥ bindingRow G d A rate i)‖/c)
      (𝓝 (0 : ℝ)) (𝓝 0) := by
    have hh := (coefficient_residual_continuousAt
      (fun t ↦ fixedInputMatrix G d rate A t i)
      (fun t ↦ fixedInputForce G d rate A U t i) (bindingRow G d A rate i)
      (cornerMatrix_continuousAt G d rate 0 (1-A) i)
      (fixedInputForce_continuousAt G d rate A U i)).tendsto.div_const c
    simpa only [fixedInput_balance G d rate A U hdpos i,sub_self,
      WithLp.toLp_zero,norm_zero,zero_div] using hh
  have hres : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖WithLp.toLp 2 (fixedInputForce G d rate A U t i-
        fixedInputMatrix G d rate A t i *ᵥ bindingRow G d A rate i)‖/c < ε/2 :=
    (hr.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε/2))).filter_mono
      nhdsWithin_le_nhds
  have hnorm : ‖WithLp.toLp 2 (bindingRow G d A rate i)‖ ≤ 1 :=
    (bindingRow_euclidean_bound G d hd hdpos hA0.le hrate i).trans hA1
  filter_upwards [hco,hres] with t hco hres
  intro j
  have hh := matrixLearningCoordinates_comparison (fixedInputMatrix G d rate A t i)
    hc (by norm_num : (0 : ℝ) ≤ 1) hco (fixedInputForce G d rate A U t i)
    (bindingRow G d A rate i) hdose.le j
  have htail' := mul_le_mul_of_nonneg_left hnorm (Real.exp_pos (-c*dose)).le
  simp only [one_mul,mul_one] at hh htail'
  linarith

end
end MindFormal.A617Judgment.Episodes
