import MindFormal.Example.A617Judgment.EpisodeVectorQueryMap
import MindFormal.Tools.A695LogicPaper.ReadFraction

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.CueRead
noncomputable section
open Set A617Judgment
open scoped BigOperators
variable {N : ℕ}

def display (σ : ℝ) (dose : Fin N → ℝ) : Fin N → ℝ := fun i ↦ σ*dose i

def direct (dose : Fin N → ℝ) : Fin N → ℝ := fun i ↦ dose i/(1+∑ j,dose j)

theorem direct_bounds (dose : Fin N → ℝ) (hd : ∀ i,0 ≤ dose i) (i : Fin N) :
    0 ≤ direct dose i ∧ direct dose i ≤ 1 := by
  have hsum := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ hd j
  have hi := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) ↦ hd j) (Finset.mem_univ i)
  exact ⟨div_nonneg (hd i) (by linarith),
    (div_le_one (by linarith : 0 < 1+∑ j,dose j)).mpr (by linarith)⟩

theorem zero_field {σ g : ℝ} (hσ : 0 < σ) (dose : Fin N → ℝ)
    (hd : ∀ i,0 ≤ dose i) (W : Fin N → Fin N → ℝ) (i : Fin N) :
    VectorQuery.field σ g W (display σ dose) 0 i=max (direct dose i-g) 0 := by
  have hr : VectorQuery.raw W (display σ dose) 0=display σ dose := by
    funext j
    simp only [VectorQuery.raw,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero]
    exact max_eq_left (mul_nonneg hσ.le (hd j))
  have hs : σ+∑ j,display σ dose j=σ*(1+∑ j,dose j) := by
    simp only [display,Finset.mul_sum,mul_add,mul_one]
  have hden : 1+∑ j,dose j ≠ 0 := ne_of_gt (by
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ hd j])
  unfold VectorQuery.field
  rw [hr]
  unfold normalizedTarget pool
  rw [hs]
  congr 2
  unfold display direct
  field_simp

/-- Every bounded full-pool fixed point is close to the direct display
share. The recurrence and the positive cutoff remain in the estimate. -/
theorem direct_error {σ g M : ℝ} (hσ : 0 < σ) (hg : 0 ≤ g) (hM : 0 ≤ M)
    (dose : Fin N → ℝ) (hd : ∀ i,0 ≤ dose i) (W : Fin N → Fin N → ℝ)
    (hrow : ∀ i,∑ j,|W i j| ≤ M) (z : Fin N → ℝ)
    (hfix : VectorQuery.field σ g W (display σ dose) z=z)
    (hz : ∀ i,0 ≤ z i ∧ z i ≤ 1) (i : Fin N) :
    |z i-direct dose i| ≤ VectorQuery.rate N σ M+g := by
  have hn : ‖z‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hz j).1] using (hz j).2
  have hL : 0 ≤ VectorQuery.rate N σ M := by unfold VectorQuery.rate; positivity
  have hh := VectorQuery.field_lipschitz hσ hM g W (display σ dose) hrow z 0
  rw [hfix,sub_zero] at hh
  have hi := (norm_le_pi_norm (z-VectorQuery.field σ g W (display σ dose) 0) i).trans
    (hh.trans (mul_le_of_le_one_right hL hn))
  simp only [Real.norm_eq_abs,Pi.sub_apply,zero_field hσ dose hd W i] at hi
  have hd0 := (direct_bounds dose hd i).1
  have hc : |max (direct dose i-g) 0-direct dose i| ≤ g := by
    rw [abs_le]
    constructor
    · linarith [le_max_left (direct dose i-g) 0]
    · have hh : max (direct dose i-g) 0 ≤ direct dose i :=
        max_le (by linarith) hd0
      linarith
  linarith [abs_sub_le (z i) (max (direct dose i-g) 0) (direct dose i)]

theorem numerator_error {σ g M Ω : ℝ} (hσ : 0 < σ) (hg : 0 ≤ g) (hM : 0 ≤ M)
    (dose : Fin N → ℝ) (hd : ∀ i,0 ≤ dose i)
    (W G : Fin N → Fin N → ℝ) (hrow : ∀ i,∑ j,|W i j| ≤ M)
    (hgap : ∀ i,∑ j,|W i j-G i j| ≤ Ω)
    (z : Fin N → ℝ) (hfix : VectorQuery.field σ g W (display σ dose) z=z)
    (hz : ∀ i,0 ≤ z i ∧ z i ≤ 1) (i : Fin N) :
    |(∑ j,W i j*z j)-(∑ j,G i j*direct dose j)| ≤
      M*(VectorQuery.rate N σ M+g)+Ω := by
  have hL : 0 ≤ VectorQuery.rate N σ M+g := by unfold VectorQuery.rate; positivity
  calc
    _ = |∑ j,(W i j*(z j-direct dose j)+(W i j-G i j)*direct dose j)| := by
      congr 1
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ ∑ j,|W i j*(z j-direct dose j)+(W i j-G i j)*direct dose j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j,(|W i j| * (VectorQuery.rate N σ M+g)+|W i j-G i j|) := by
      apply Finset.sum_le_sum
      intro j _
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (direct_error hσ hg hM dose hd W hrow z hfix hz j)
          (abs_nonneg _)
      · rw [abs_mul,abs_of_nonneg (direct_bounds dose hd j).1]
        exact mul_le_of_le_one_right (abs_nonneg _) (direct_bounds dose hd j).2
    _ ≤ M*(VectorQuery.rate N σ M+g)+Ω := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (hrow i) hL) (hgap i)

/-- An absent port's leading learned signal, with the actual recurrent
denominator, cutoff, and every row discrepancy charged. -/
theorem absent_error {σ g M M₀ Ω : ℝ} (hσ : 0 < σ) (hg : 0 ≤ g)
    (hM : 0 ≤ M)
    (dose : Fin N → ℝ) (hd : ∀ i,0 ≤ dose i)
    (W G : Fin N → Fin N → ℝ) (hW : ∀ i j,0 ≤ W i j)
    (hG : ∀ i j,0 ≤ G i j) (hrow : ∀ i,∑ j,|W i j| ≤ M)
    (hrow₀ : ∀ i,∑ j,G i j ≤ M₀)
    (hgap : ∀ i,∑ j,|W i j-G i j| ≤ Ω)
    (z : Fin N → ℝ) (hfix : VectorQuery.field σ g W (display σ dose) z=z)
    (hz : ∀ i,0 ≤ z i ∧ z i ≤ 1) (i : Fin N) (hi : dose i=0) :
    |z i-max ((∑ j,G i j*direct dose j)/(σ*(1+∑ j,dose j))-g) 0| ≤
      (M*(VectorQuery.rate N σ M+g)+Ω)/σ+M₀*(N*M)/σ^2 := by
  let recur : Fin N → ℝ := fun k ↦ ∑ j,W k j*z j
  have hr0 (k : Fin N) : 0 ≤ recur k :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW k j) (hz j).1
  have hrM (k : Fin N) : recur k ≤ M := by
    apply le_trans (Finset.sum_le_sum fun j _ ↦
      mul_le_of_le_one_right (hW k j) (hz j).2)
    simpa only [abs_of_nonneg (hW k _)] using hrow k
  have hraw : VectorQuery.raw W (display σ dose) z=fun k ↦ σ*dose k+recur k := by
    funext k
    exact max_eq_left (add_nonneg (mul_nonneg hσ.le (hd k)) (hr0 k))
  have hsum0 : 0 ≤ ∑ j,dose j := Finset.sum_nonneg fun j _ ↦ hd j
  let P₀ := σ*(1+∑ j,dose j)
  let P := P₀+∑ k,recur k
  have hP₀ : σ ≤ P₀ := by dsimp only [P₀]; nlinarith
  have hP : P₀ ≤ P := le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ hr0 k)
  have hD : P-P₀ ≤ N*M := by
    dsimp only [P]
    simpa using Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hrM k
  have hq : 0 ≤ ∑ j,G i j*direct dose j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hG i j) (direct_bounds dose hd j).1
  have hqM : (∑ j,G i j*direct dose j) ≤ M₀ :=
    (Finset.sum_le_sum fun j _ ↦
      mul_le_of_le_one_right (hG i j) (direct_bounds dose hd j).2).trans (hrow₀ i)
  have he := fraction_error hσ hP₀ hP hq hqM hD
    (numerator_error hσ hg hM dose hd W G hrow hgap z hfix hz i)
  have hzfield := congrFun hfix i
  unfold VectorQuery.field at hzfield
  rw [hraw] at hzfield
  have hpool : pool σ (fun k ↦ σ*dose k+recur k)=P := by
    simp only [pool,Finset.sum_add_distrib,← Finset.mul_sum,P,P₀]
    ring
  unfold normalizedTarget at hzfield
  rw [hpool] at hzfield
  change max ((σ*dose i+recur i)/P-g) 0=z i at hzfield
  rw [hi,mul_zero,zero_add] at hzfield
  rw [← hzfield]
  exact (abs_max_sub_max_le_abs _ _ 0).trans (by
    simpa only [sub_sub_sub_cancel_right,recur] using he)

end
end MindFormal.A695LogicPaper.CueRead
