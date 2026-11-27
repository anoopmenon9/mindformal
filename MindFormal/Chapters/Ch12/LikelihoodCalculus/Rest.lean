import MindFormal.Chapters.Ch12.LikelihoodCalculus.Reference
import MindFormal.Tools.LikelihoodCalculus.Rest
set_option linter.style.header false

namespace MindFormal.LikelihoodCalculus
noncomputable section
open Filter Topology
open scoped BigOperators
variable {C T Λ : Type*} {n : ℕ} [Fintype C] [DecidableEq C]

omit [DecidableEq C] in
theorem pooled_target_derivative (σ g : ℝ) (Z : ℝ → C → ℝ) (Z' : C → ℝ) (t : ℝ)
    (hZ : ∀ i, HasDerivAt (fun y ↦ Z y i) (Z' i) t)
    (hP : pool σ (Z t) ≠ 0) (i : C) (hb : Z t i / pool σ (Z t) - g ≠ 0) :
    HasDerivAt (fun y ↦ normalizedTarget σ g (Z y) i)
      (targetMask (pool σ (Z t)) g (Z t) i *
        ((Z' i * pool σ (Z t) - Z t i * ∑ j, Z' j) / pool σ (Z t) ^ 2)) t := by
  have hpool := (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ hZ j)).const_add σ
  have hdiv := ((hZ i).div hpool hP).sub_const g
  have h := clipped_derivative hdiv hb
  simpa [normalizedTarget, targetMask, ite_mul, pool] using h

/-- Held acquired W, q, and the entire vector bank; all rest traces equal X_i. -/
def restRaw (d : MindDriftData C n T Λ) (q : C → ℝ)
    (v : C → Fin n → T → ℝ) (W : Matrix C C ℝ)
    (u X : ℝ → C → ℝ) (y : ℝ) (i : C) : ℝ :=
  rawInput (fun j ↦ d.drive (u y j) (q j) (v j))
    (fun j ↦ d.residue (fun _ ↦ X y j)) W (X y) i

def restSupports (d : MindDriftData C n T Λ) (q : C → ℝ)
    (v : C → Fin n → T → ℝ) (W : Matrix C C ℝ)
    (u X : ℝ → C → ℝ) (y : ℝ) (i : C) : ℝ :=
  d.transform.ψ (restRaw d q v W u X y i)

def restCoupling (W : Matrix C C ℝ) (r' : C → ℝ) : Matrix C C ℝ :=
  W + Matrix.diagonal r'

/-- F1 is derived from the local rest equation, actual D/R/psi derivatives
and the inverse of the resulting complete Jacobian. Differentiable contacts
with the cutoff have zero derivative by nonnegativity and Fermat's theorem. -/
theorem regular_rest_gain (d : MindDriftData C n T Λ) (q : C → ℝ)
    (v : C → Fin n → T → ℝ) (W : Matrix C C ℝ) (u X : ℝ → C → ℝ)
    (t : ℝ) (u' X' du r' ψ' l : C → ℝ) (c₀ : ℝ)
    (hu : ∀ i, HasDerivAt (fun y ↦ u y i) (u' i) t)
    (hX : ∀ i, HasDerivAt (fun y ↦ X y i) (X' i) t)
    (hD : ∀ i, HasDerivAt (fun a ↦ d.drive a (q i) (v i)) (du i) (u t i))
    (hR : ∀ i, HasDerivAt (fun a ↦ d.residue (fun _ : Λ ↦ a)) (r' i) (X t i))
    (hψ : ∀ i, HasDerivAt d.transform.ψ (ψ' i) (restRaw d q v W u X t i))
    (hrest : ∀ᶠ y in 𝓝 t, ∀ i, X y i = normalizedTarget d.activity.σ d.activity.g
      (restSupports d q v W u X y) i)
    (hr : IsUnit (1 - restJacobian
      (pool d.activity.σ (restSupports d q v W u X t)) d.activity.g
      (restSupports d q v W u X t) ψ' * restCoupling W r').det) :
    HasDerivAt (fun y ↦ (∑ i, l i * X y i) + c₀)
      (∑ i, l i * ((1 - restJacobian
        (pool d.activity.σ (restSupports d q v W u X t)) d.activity.g
        (restSupports d q v W u X t) ψ' * restCoupling W r')⁻¹.mulVec
          ((restJacobian (pool d.activity.σ (restSupports d q v W u X t)) d.activity.g
            (restSupports d q v W u X t) ψ').mulVec (fun j ↦ du j * u' j))) i) t := by
  let a' : C → ℝ := fun i ↦ du i * u' i +
    r' i * X' i + ∑ j, W i j * X' j
  let Z := restSupports d q v W u X
  let P := pool d.activity.σ (Z t)
  let B := restJacobian P d.activity.g (Z t) ψ'
  have ha (i : C) : HasDerivAt (fun y ↦ restRaw d q v W u X y i) (a' i) t := by
    have hd := (hD i).comp t (hu i)
    have hr' := (hR i).comp t (hX i)
    have hw := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (hX j).const_mul (W i j)
    exact (hd.add hr').add hw
  have hz (i : C) : HasDerivAt (fun y ↦ Z y i) (ψ' i * a' i) t :=
    (hψ i).comp t (ha i)
  have hp : 0 < P := pool_pos _ _ d.activity.σ_pos (fun _ ↦ d.transform.nonneg _)
  have hlin : X' = B.mulVec a' := by
    funext i
    by_cases hb : Z t i / P - d.activity.g = 0
    · have hx0 : X t i = 0 := by
        have he := hrest.self_of_nhds i
        change X t i = max (Z t i / P - d.activity.g) 0 at he
        simpa [hb] using he
      have hm : IsLocalMin (fun y ↦ X y i) t := by
        change ∀ᶠ y in 𝓝 t, X t i ≤ X y i
        filter_upwards [hrest] with y hy
        rw [hx0, hy i]
        exact le_max_right _ _
      have hx' := hm.hasDerivAt_eq_zero (hX i)
      rw [restJacobian_action]
      simp [targetMask, hb, hx']
    · have ht := pooled_target_derivative d.activity.σ d.activity.g Z
        (fun j ↦ ψ' j * a' j) t hz hp.ne' i hb
      have ht' := ht.congr_of_eventuallyEq (hrest.mono fun y hy ↦ hy i)
      have he := (hX i).unique ht'
      rw [restJacobian_action]
      change X' i = targetMask P d.activity.g (Z t) i *
        ((ψ' i * a' i * P - Z t i * ∑ j, ψ' j * a' j) / P ^ 2) at he
      rw [he]
      field_simp [hp.ne']
  have hac : a' = (fun i ↦ du i * u' i) + (restCoupling W r').mulVec X' := by
    funext i
    simp only [restCoupling, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
    change a' i = du i * u' i + ((∑ j, W i j * X' j) + r' i * X' i)
    dsimp [a']
    ring
  rw [hac] at hlin
  have hx := solve_regular_rest B (restCoupling W r') (fun i ↦ du i * u' i) X' hlin hr
  have hj := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hX i).const_mul (l i)).add_const c₀
  simpa only [hx] using hj

end
end MindFormal.LikelihoodCalculus
