import MindFormal.Tools.A695GamesRoles.RetainedEligibility

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles.RetainedEligibility
noncomputable section
open Set
open scoped BigOperators

def movingWrite (eta kappa gamma : ℝ) (x r v : Fin 7 → ℝ) (i : Fin 7) : ℝ :=
  eta*r i*(kappa+∑ j, (gamma*(x j-r j)-r j)*v j)

def retainedWrite (eta kappa : ℝ) (p v : Fin 7 → ℝ) (i : Fin 7) : ℝ :=
  eta*p i*(kappa-∑ j, p j*v j)

theorem movingWrite_error {eta kappa gamma E d V : ℝ}
    (heta : 0 ≤ eta) (hk : |kappa| ≤ 28) (hg : gamma ∈ Icc (0 : ℝ) 1)
    (hE : 0 ≤ E) (hd : 0 ≤ d) (hV : 0 ≤ V)
    (x r p v w : Fin 7 → ℝ)
    (hx : ∀ j, x j ∈ Icc (0 : ℝ) 2) (hr : ∀ j, r j ∈ Icc (0 : ℝ) 2)
    (hp : ∀ j, p j ∈ Icc (0 : ℝ) 1)
    (traceError : ∀ j, |r j - p j| ≤ d)
    (valueError : ∀ j, |v j - w j| ≤ E) (refBound : ∀ j, |w j| ≤ V) (i : Fin 7) :
    |movingWrite eta kappa gamma x r v i-retainedWrite eta kappa p w i| ≤
      eta*(84*E+(28+21*V)*d+56*V*gamma) := by
  have hg0 : 0 ≤ gamma := hg.1
  let A : Fin 7 → ℝ := fun j ↦ gamma*(x j-r j)-r j
  have hxr (j : Fin 7) : |x j-r j| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [(hx j).1,(hx j).2,(hr j).1,(hr j).2]
  have hA (j : Fin 7) : |A j| ≤ 6 := by
    have h0 := abs_sub (gamma*(x j-r j)) (r j)
    rw [abs_mul,abs_of_nonneg hg.1,abs_of_nonneg (hr j).1] at h0
    have hm := mul_le_mul_of_nonneg_left (hxr j) hg.1
    dsimp [A]
    nlinarith [hg.2,(hr j).2]
  have hAp (j : Fin 7) : |A j+p j| ≤ 2*gamma+d := by
    have he : A j+p j=gamma*(x j-r j)-(r j - p j) := by dsimp [A]; ring
    rw [he]
    have h0 := abs_sub (gamma*(x j-r j)) (r j - p j)
    rw [abs_mul,abs_of_nonneg hg.1] at h0
    nlinarith [mul_le_mul_of_nonneg_left (hxr j) hg.1,traceError j]
  have hsumE : |∑ j, A j*(v j - w j)| ≤ 42*E := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j : Fin 7, 6*E := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hA j) (valueError j) (abs_nonneg _) (by norm_num)
      _ = _ := by simp; ring
  have hsumW : |∑ j, (A j+p j)*w j| ≤ 7*(2*gamma+d)*V := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j : Fin 7, (2*gamma+d)*V := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hAp j) (refBound j) (abs_nonneg _) (by positivity)
      _ = _ := by simp; ring
  have hsumP : |kappa-∑ j, p j*w j| ≤ 28+7*V := by
    have hs : |∑ j, p j*w j| ≤ 7*V := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _j : Fin 7, V := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul,abs_of_nonneg (hp j).1]
          exact (mul_le_mul_of_nonneg_left (refBound j) (hp j).1).trans
            (by nlinarith [(hp j).2])
        _ = _ := by simp
    exact (abs_sub _ _).trans (by linarith)
  have heq : movingWrite eta kappa gamma x r v i-retainedWrite eta kappa p w i =
      eta*((r i-p i)*(kappa-∑ j,p j*w j)+
        r i*(∑ j,A j*(v j - w j))+r i*(∑ j,(A j+p j)*w j)) := by
    change eta*r i*(kappa+∑ j,A j*v j)-eta*p i*(kappa-∑ j,p j*w j) = _
    simp only [mul_sub,add_mul,Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    ring
  rw [heq,abs_mul,abs_of_nonneg heta]
  apply mul_le_mul_of_nonneg_left _ heta
  have hfirst : |(r i-p i)*(kappa-∑ j,p j*w j)| ≤ d*(28+7*V) := by
    rw [abs_mul]
    exact mul_le_mul (traceError i) hsumP (abs_nonneg _) hd
  have hsecond : |r i*(∑ j,A j*(v j - w j))| ≤ 84*E := by
    rw [abs_mul,abs_of_nonneg (hr i).1]
    exact (mul_le_mul_of_nonneg_left hsumE (hr i).1).trans
      (by nlinarith [(hr i).2])
  have hthird : |r i*(∑ j,(A j+p j)*w j)| ≤ 14*(2*gamma+d)*V := by
    rw [abs_mul,abs_of_nonneg (hr i).1]
    exact (mul_le_mul_of_nonneg_left hsumW (hr i).1).trans
      (by nlinarith [mul_le_mul_of_nonneg_right (hr i).2 (by positivity : 0 ≤ 7*(2*gamma+d)*V)])
  exact (abs_add_le _ _).trans (by
    have hh := abs_add_le ((r i-p i)*(kappa-∑ j,p j*w j))
      (r i*(∑ j,A j*(v j - w j)))
    nlinarith [mul_nonneg hg.1 hV])

theorem movingWrite_error_scaled {eta kappa gamma E d epsilon : ℝ}
    (he : 0 ≤ epsilon) (heta : eta ∈ Icc (0 : ℝ) (72 * epsilon))
    (hk : |kappa| ≤ 28) (hg : gamma ∈ Icc (0 : ℝ) 1) (hE : 0 ≤ E) (hd : 0 ≤ d)
    (x r p v w : Fin 7 → ℝ)
    (hx : ∀ j, x j ∈ Icc (0 : ℝ) 2) (hr : ∀ j, r j ∈ Icc (0 : ℝ) 2)
    (hp : ∀ j, p j ∈ Icc (0 : ℝ) 1) (traceError : ∀ j, |r j - p j| ≤ d)
    (valueError : ∀ j, |v j - w j| ≤ E) (refBound : ∀ j, |w j| ≤ 168) (i : Fin 7) :
    |movingWrite eta kappa gamma x r v i-retainedWrite eta kappa p w i| ≤
      10000*epsilon*E+1000000*epsilon*(d+gamma) := by
  have hg0 : 0 ≤ gamma := hg.1
  have h := movingWrite_error heta.1 hk hg hE hd (by norm_num : (0 : ℝ) ≤ 168)
    x r p v w hx hr hp traceError valueError refBound i
  have hm := mul_le_mul_of_nonneg_right heta.2
    (by positivity : 0 ≤ 84*E+(28+21*(168:ℝ))*d+56*168*gamma)
  have heE := mul_nonneg he hE
  have hed := mul_nonneg he hd
  have heg := mul_nonneg he hg.1
  nlinarith

end
end MindFormal.A695GamesRoles.RetainedEligibility
