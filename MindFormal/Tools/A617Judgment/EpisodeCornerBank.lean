import MindFormal.Tools.A617Judgment.EpisodeCornerIdentity
import MindFormal.Tools.A617Judgment.EpisodeContinuousAccuracy
import MindFormal.Tools.A617Judgment.EpisodeResolventPositive
set_option linter.style.header false

/-! A finite averaged bank can approach the labelled association bank.
The calculation retains both II writers at every chosen positive t. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix Filter Set
open scoped BigOperators Topology NNReal
variable {I : Type*} [Fintype I] [DecidableEq I]

def bindingRow (G : Generator I) (d : I → ℝ) (A rate : ℝ) (i : I) : I → ℝ :=
  fun j ↦ A*d j*G.resolvent rate j i/d i

theorem corner_balance (G : Generator I) (d : I → ℝ) (rate σ g : ℝ)
    (hd : ∀ i, 0 < d i) (i : I) :
    cornerForce G d rate σ g 0 i =
      cornerMatrix G d rate σ g 0 i *ᵥ bindingRow G d (1-g) rate i := by
  ext j
  simp only [cornerForce_zero,cornerMatrix_zero,Matrix.smul_mulVec,Matrix.one_mulVec,
    Pi.smul_apply,smul_eq_mul,bindingRow]
  field_simp [ne_of_gt (hd i)]

variable [MeasurableSpace I] [MeasurableSingletonClass I] [TopologicalSpace I]
  [DiscreteTopology I] [Nonempty I]

theorem corner_eventually_coercive (G : Generator I) (hir : G.Irreducible)
    (d : I → ℝ) (hd : d ᵥ* G.Q = 0) (hds : ∑ i, d i = 1) (hdpos : ∀ i, 0 < d i)
    {rate g : ℝ} (hrate : 0 < rate) (hg : g < 1) (σ : ℝ)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ G.Q i i) (i : I) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ v : I → ℝ,
      ((1-g)*d i/2)*(∑ j, v j^2) ≤ v ⬝ᵥ (cornerMatrix G d rate σ g t i *ᵥ v) := by
  have hA := cornerAmplitude_continuousAt σ g
  have hfactor : ContinuousAt (fun t ↦ (1-t^2)*cornerAmplitude σ g t*d i) 0 := by fun_prop
  have hfac : ∀ᶠ t in 𝓝[>] (0 : ℝ), (1-g)*d i/2 < (1-t^2)*cornerAmplitude σ g t*d i := by
    apply (hfactor.eventually (Ioi_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,sub_zero,
      cornerAmplitude_zero,one_mul]
    nlinarith [mul_pos (sub_pos.mpr hg) (hdpos i)]
  have hamp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < cornerAmplitude σ g t :=
    (hA.eventually (Ioi_mem_nhds (by simpa using sub_pos.mpr hg))).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [hfac,hamp,self_mem_nhdsWithin] with t hfac hA ht
  intro v
  have hm := rowMatrix_coercive G hir d hd hds (inv_pos.mpr ht) hrate hA.le
    (show 1-t^2 ≤ 1 by nlinarith [sq_nonneg t]) q hq hcap i v
  rw [← cornerMatrix_eq G d rate σ g ht i] at hm
  exact (mul_le_mul_of_nonneg_right hfac.le
    (Finset.sum_nonneg fun j _ ↦ sq_nonneg (v j))).trans hm

theorem finite_corner_bank (G : Generator I) (hir : G.Irreducible)
    (d : I → ℝ) (hd : d ᵥ* G.Q = 0) (hds : ∑ i, d i = 1) (hdpos : ∀ i, 0 < d i)
    {rate g : ℝ} (hrate : 0 < rate) (hg : g < 1) (σ : ℝ)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ G.Q i i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ dose ≥ D, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j,
      |matrixLearningCoordinates (cornerMatrix G d rate σ g t i) 1
        (cornerForce G d rate σ g t i) dose j-bindingRow G d (1-g) rate i j| < ε := by
  have hrow (i : I) : ∃ D : ℝ, 0 < D ∧ ∀ dose ≥ D, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j,
      |matrixLearningCoordinates (cornerMatrix G d rate σ g t i) 1
        (cornerForce G d rate σ g t i) dose j-bindingRow G d (1-g) rate i j| < ε := by
    exact finite_continuous_row_accuracy _ _ _
      (cornerMatrix_continuousAt G d rate σ g i)
      (cornerForce_continuousAt G d rate σ g i) (corner_balance G d rate σ g hdpos i)
      (div_pos (mul_pos (sub_pos.mpr hg) (hdpos i)) (by norm_num))
      (corner_eventually_coercive G hir d hd hds hdpos hrate hg σ q hq hcap i) hε
  choose D hD hgood using hrow
  refine ⟨max 1 ‖D‖,lt_of_lt_of_le (by norm_num) (le_max_left _ _),?_⟩
  intro dose hdose
  apply Filter.eventually_all.mpr
  intro i
  apply hgood i dose
  have hi : |D i| ≤ ‖D‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm D i
  exact (le_abs_self _).trans (hi.trans ((le_max_right _ _).trans hdose))

end
end MindFormal.A617Judgment.Episodes
