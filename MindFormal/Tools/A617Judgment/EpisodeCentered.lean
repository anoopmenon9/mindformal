import MindFormal.Tools.A617Judgment.EpisodeGenerator
set_option linter.style.header false

/-! Irreducibility gives the centered finite Poisson inverse. Connectivity
and stationary occupancy are primitive finite-world data; the inverse and
its Poisson equation are derived. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix Finset
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
namespace Generator
variable (G : Generator I)

def Irreducible : Prop := ∀ i j,
  Relation.ReflTransGen (fun a b ↦ 0 < G.Q a b) i j

omit [Nonempty I] in
theorem harmonic_edge {v : I → ℝ} (hv : G.Q *ᵥ v = 0) {i j : I}
    (hi : ∀ k, v k ≤ v i) (hij : 0 < G.Q i j) : v j = v i := by
  have hs : ∑ k, G.Q i k * (v k - v i) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,G.row_zero,zero_mul,sub_zero]
    exact congrFun hv i
  have hn (k : I) : G.Q i k * (v k-v i) ≤ 0 := by
    by_cases hk : i = k
    · subst k; simp
    · exact mul_nonpos_of_nonneg_of_nonpos (G.off_nonneg i k hk) (sub_nonpos.mpr (hi k))
  have he := (Finset.sum_eq_zero_iff_of_nonpos (fun k _ ↦ hn k)).mp hs j (mem_univ j)
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (ne_of_gt hij))

theorem harmonic_constant (hir : G.Irreducible) {v : I → ℝ}
    (hv : G.Q *ᵥ v = 0) : ∃ c : ℝ, ∀ i, v i = c := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image univ v univ_nonempty
  have hmax : ∀ k, v k ≤ v i := fun k ↦ hi k (mem_univ k)
  refine ⟨v i,?_⟩
  intro j
  have hp := hir i j
  induction hp with
  | refl => rfl
  | @tail a b hp hab ih =>
    have ha : ∀ k, v k ≤ v a := by simpa only [ih] using hmax
    exact (G.harmonic_edge hv ha hab).trans ih

def mean (d v : I → ℝ) : ℝ := ∑ i, d i * v i

def centeredMatrix (d : I → ℝ) : Matrix I I ℝ := fun i j ↦ -G.Q i j + d j

omit [Nonempty I] in
theorem centeredMatrix_apply (d v : I → ℝ) (i : I) :
    (G.centeredMatrix d *ᵥ v) i = -(G.Q *ᵥ v) i + mean d v := by
  simp only [centeredMatrix,Matrix.mulVec,dotProduct,add_mul,neg_mul,Finset.sum_add_distrib,
    Finset.sum_neg_distrib,mean]

omit [Nonempty I] in
theorem mean_generator (d v : I → ℝ) (hd : d ᵥ* G.Q = 0) :
    mean d (G.Q *ᵥ v) = 0 := by
  change d ⬝ᵥ (G.Q *ᵥ v) = 0
  rw [Matrix.dotProduct_mulVec,hd,zero_dotProduct]

omit [Nonempty I] in
theorem mean_centeredMatrix (d v : I → ℝ) (hd : d ᵥ* G.Q = 0)
    (hds : ∑ i, d i = 1) : mean d (G.centeredMatrix d *ᵥ v) = mean d v := by
  simp_rw [mean, G.centeredMatrix_apply,mul_add,mul_neg]
  rw [Finset.sum_add_distrib,Finset.sum_neg_distrib,← Finset.sum_mul,hds,one_mul]
  have hh := G.mean_generator d v hd
  change ∑ i, d i * (G.Q *ᵥ v) i = 0 at hh
  rw [hh,neg_zero,zero_add]
  rfl

theorem centeredMatrix_kernel (hir : G.Irreducible) (d v : I → ℝ)
    (hd : d ᵥ* G.Q = 0) (hds : ∑ i, d i = 1)
    (hv : G.centeredMatrix d *ᵥ v = 0) : v = 0 := by
  have hm : mean d v = 0 := by
    rw [← G.mean_centeredMatrix d v hd hds,hv]
    simp [mean]
  have hq : G.Q *ᵥ v = 0 := by
    ext i
    have hh := congrFun hv i
    rw [G.centeredMatrix_apply,hm] at hh
    simpa using hh
  obtain ⟨c,hc⟩ := G.harmonic_constant hir hq
  have hz : c = 0 := by
    simp_rw [mean,hc] at hm
    rw [← Finset.sum_mul,hds,one_mul] at hm
    exact hm
  ext i
  rw [hc i,hz]
  rfl

theorem centeredMatrix_det (hir : G.Irreducible) (d : I → ℝ)
    (hd : d ᵥ* G.Q = 0) (hds : ∑ i, d i = 1) :
    (G.centeredMatrix d).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w hvw
  have hh : G.centeredMatrix d *ᵥ (v-w) = 0 := by
    rw [Matrix.mulVec_sub,hvw,sub_self]
  exact sub_eq_zero.mp (G.centeredMatrix_kernel hir d (v-w) hd hds hh)

/-- The zero-mean solution is a computed inverse, not a supplied witness. -/
def centeredSolution (d h : I → ℝ) : I → ℝ := (G.centeredMatrix d)⁻¹ *ᵥ h

theorem centeredSolution_spec (hir : G.Irreducible) (d h : I → ℝ)
    (hd : d ᵥ* G.Q = 0) (hds : ∑ i, d i = 1) (hh : mean d h = 0) :
    mean d (G.centeredSolution d h) = 0 ∧
    -(G.Q *ᵥ G.centeredSolution d h) = h := by
  have he : G.centeredMatrix d *ᵥ G.centeredSolution d h = h := by
    rw [centeredSolution,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (G.centeredMatrix_det hir d hd hds)),
      Matrix.one_mulVec]
  have hm : mean d (G.centeredSolution d h) = 0 := by
    rw [← G.mean_centeredMatrix d (G.centeredSolution d h) hd hds,he,hh]
  refine ⟨hm,?_⟩
  ext i
  have hi := congrFun he i
  simpa only [G.centeredMatrix_apply,hm,add_zero,Pi.neg_apply] using hi
end Generator
end
end MindFormal.A617Judgment.Episodes
