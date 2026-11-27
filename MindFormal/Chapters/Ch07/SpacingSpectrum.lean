import MindFormal.Chapters.Ch08.ValueCurves
import MindFormal.Chapters.Ch07.SpacingKernel
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! The finite equal-presentation multirate coefficient: SP6 and SP7.
The two numerical coefficients combine correction and both binding cross terms. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace SpacingSpectrum

def U (beta lam : ℝ) := lam/(1-lam)*((1-beta)/3+beta/(9*(1+lam)))
def V (beta lam : ℝ) := lam/(1-lam)*((1-beta)/3+beta*lam/(9*(1+lam)))
def kernel (beta lam z : ℝ) := U beta lam*Real.exp (-lam*z)-V beta lam*Real.exp (-z)
def H (lam p : ℝ) := p/lam-(1-Real.exp (-lam*p))/lam^2
def J (lam p : ℝ) := (1-Real.exp (-lam*p))^2/lam^2

def coefficient {L : Type*} [Fintype L] (beta p : ℝ) (rate weight : L → ℝ) (ell : ℝ) :=
  ∑ l, weight l*(2*(∫ z in (0:ℝ)..p, (p-z)*kernel beta (rate l) z)+
    ∫ u in (0:ℝ)..p, ∫ v in (0:ℝ)..p, kernel beta (rate l) (ell+u+v))

def base {L : Type*} [Fintype L] (beta p : ℝ) (rate weight : L → ℝ) :=
  2*∑ l, weight l*(U beta (rate l)*H (rate l) p-V beta (rate l)*H 1 p)
def slow {L : Type*} (beta p : ℝ) (rate weight : L → ℝ) (l : L) :=
  weight l*U beta (rate l)*J (rate l) p
def fast {L : Type*} [Fintype L] (beta p : ℝ) (rate weight : L → ℝ) :=
  J 1 p*∑ l, weight l*V beta (rate l)

theorem triangle {lam : ℝ} (hl : lam ≠ 0) (p : ℝ) :
    (∫ z in (0:ℝ)..p, (p-z)*Real.exp (-lam*z)) = H lam p := by
  have hd (z : ℝ) : HasDerivAt
      (fun z ↦ (z-p)*Real.exp (-lam*z)/lam+Real.exp (-lam*z)/lam^2)
      ((p-z)*Real.exp (-lam*z)) z := by
    have he := ((hasDerivAt_id z).const_mul (-lam)).exp
    convert ((((hasDerivAt_id z).sub_const p).mul he).div_const lam).add
      (he.div_const (lam^2)) using 1
    · rfl
    · dsimp only [id_eq]
      field_simp
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hd z)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold H
  simp only [mul_zero,Real.exp_zero,zero_sub]
  ring

theorem rectangle {lam : ℝ} (hl : lam ≠ 0) (p ell : ℝ) :
    (∫ u in (0:ℝ)..p, ∫ v in (0:ℝ)..p, Real.exp (-lam*(ell+u+v))) =
      Real.exp (-lam*ell)*J lam p := by
  have hexp (u v : ℝ) : Real.exp (-lam*(ell+u+v))=
      Real.exp (-lam*ell)*Real.exp (-lam*u)*Real.exp (-lam*v) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  simp_rw [hexp,intervalIntegral.integral_const_mul,integral_exp_neg hl]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,integral_exp_neg hl]
  unfold J
  ring

theorem evaluate {L : Type*} [Fintype L] (beta p ell : ℝ) (rate weight : L → ℝ)
    (hrate : ∀ l, rate l ≠ 0) :
    coefficient beta p rate weight ell = base beta p rate weight+
      (∑ l, slow beta p rate weight l*Real.exp (-rate l*ell))-
      fast beta p rate weight*Real.exp (-ell) := by
  have hi (a : ℝ) : IntervalIntegrable (fun z ↦ (p-z)*Real.exp (-a*z)) volume 0 p :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi2 (a u : ℝ) : IntervalIntegrable (fun v ↦ Real.exp (-a*(ell+u+v))) volume 0 p :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hinner (a u : ℝ) : (∫ v in (0:ℝ)..p, Real.exp (-a*(ell+u+v)))=
      Real.exp (-a*(ell+u))*(∫ v in (0:ℝ)..p, Real.exp (-a*v)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro v _
    dsimp only
    rw [← Real.exp_add]
    congr 1
    ring
  have houter (a : ℝ) : IntervalIntegrable
      (fun u ↦ ∫ v in (0:ℝ)..p, Real.exp (-a*(ell+u+v))) volume 0 p := by
    simp_rw [hinner]
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hone : (1:ℝ) ≠ 0 := by norm_num
  have hterm (l : L) :
      (∫ z in (0:ℝ)..p, (p-z)*kernel beta (rate l) z)=
        U beta (rate l)*H (rate l) p-V beta (rate l)*H 1 p := by
    unfold kernel
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub ((hi (rate l)).const_mul (U beta (rate l)) |>.congr
      (fun _ _ ↦ by ring)) ((hi 1).const_mul (V beta (rate l)) |>.congr
      (fun _ _ ↦ by simp; ring))]
    rw [show (fun z ↦ (p-z)*(U beta (rate l)*Real.exp (-rate l*z)))=
      (fun z ↦ U beta (rate l)*((p-z)*Real.exp (-rate l*z))) by funext z;ring,
      show (fun z ↦ (p-z)*(V beta (rate l)*Real.exp (-z)))=
      (fun z ↦ V beta (rate l)*((p-z)*Real.exp (-(1:ℝ)*z))) by funext z;simp;ring,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      triangle (hrate l),triangle hone]
  have hcross (l : L) :
      (∫ u in (0:ℝ)..p, ∫ v in (0:ℝ)..p, kernel beta (rate l) (ell+u+v))=
      U beta (rate l)*Real.exp (-rate l*ell)*J (rate l) p-
        V beta (rate l)*Real.exp (-ell)*J 1 p := by
    have hin (u : ℝ) : (∫ v in (0:ℝ)..p, kernel beta (rate l) (ell+u+v))=
        U beta (rate l)*(∫ v in (0:ℝ)..p, Real.exp (-rate l*(ell+u+v)))-
        V beta (rate l)*(∫ v in (0:ℝ)..p, Real.exp (-(1:ℝ)*(ell+u+v))) := by
      unfold kernel
      rw [intervalIntegral.integral_sub ((hi2 (rate l) u).const_mul _)
        (by simpa only [neg_mul,one_mul] using (hi2 1 u).const_mul (V beta (rate l))),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
      simp only [neg_mul,one_mul]
    simp_rw [hin]
    rw [intervalIntegral.integral_sub ((houter (rate l)).const_mul _)
      ((houter 1).const_mul _),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,rectangle (hrate l),rectangle hone]
    simp only [neg_mul,one_mul]
    ring
  unfold coefficient base slow fast
  simp_rw [hterm,hcross]
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem positive_slow {L : Type*} (beta p : ℝ) (rate weight : L → ℝ)
    (hb0 : 0 ≤ beta) (hb1 : beta < 1) (hp : 0 < p)
    (hrate : ∀ l, 0 < rate l ∧ rate l < 1) (hweight : ∀ l, 0 < weight l) :
    ∀ l, 0 < slow beta p rate weight l := by
  intro l
  have hd : 0 < 1-rate l := by linarith [(hrate l).2]
  have hu : 0 < U beta (rate l) := by
    unfold U
    apply mul_pos (div_pos (hrate l).1 hd)
    apply add_pos_of_pos_of_nonneg (by linarith)
    exact div_nonneg hb0 (by positivity [(hrate l).1])
  have he : Real.exp (-rate l*p) < 1 := Real.exp_lt_one_iff.mpr (by
    have h := mul_pos (hrate l).1 hp
    linarith)
  unfold slow J
  exact mul_pos (mul_pos (hweight l) hu)
    (div_pos (sq_pos_of_pos (sub_pos.mpr he)) (sq_pos_of_pos (hrate l).1))

end SpacingSpectrum
end
end MindFormal
