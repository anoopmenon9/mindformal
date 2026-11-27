import Mathlib

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PaperGames
noncomputable section
open scoped BigOperators

/-- CRG.1's response multiplier, retaining the own-number contribution. -/
def responseFactor (n γ : ℝ) : ℝ := γ*(n-1)/(n-γ)

def closenessLoss (n γ opponent z : ℝ) : ℝ :=
  (1-γ/n)^2*(z-responseFactor n γ*opponent)^2

theorem response_factor_bounds {n γ : ℝ} (hn : 2 ≤ n) (hγ : γ∈Set.Ioo (0 : ℝ) 1) :
    responseFactor n γ∈Set.Ioo (0 : ℝ) 1 := by
  have hd : 0< n-γ := by linarith [hγ.2]
  refine ⟨div_pos (mul_pos hγ.1 (by linarith)) hd,(div_lt_one hd).mpr ?_⟩
  have hh := mul_lt_mul_of_pos_right hγ.2 (by linarith : (0 : ℝ)< n)
  nlinarith

theorem collected_loss {n γ opponent z : ℝ} (hn : 2 ≤ n) (hγ : γ<1) :
    (z-γ*(z+(n-1)*opponent)/n)^2=closenessLoss n γ opponent z := by
  have hn0 : n≠0 := by linarith
  have hd : n-γ≠0 := by linarith
  unfold closenessLoss responseFactor
  field_simp [hn0,hd]
  ring

/-- A finite joint law covers arbitrarily dependent opponents. Expansion
leaves an action-independent variance term. -/
theorem random_opponent_expansion {K : Type*} [Fintype K]
    (p opponent : K → ℝ) (hp : ∑ k,p k=1) (h z : ℝ) :
    let mean := ∑ k,p k*opponent k
    (∑ k,p k*(z-h*opponent k)^2)=
      (z-h*mean)^2+h^2*∑ k,p k*(opponent k-mean)^2 := by
  intro mean
  have hexp : ∀ k,p k*(z-h*opponent k)^2=
      p k*z^2-2*z*h*(p k*opponent k)+h^2*(p k*opponent k^2) := by
    intro k
    ring
  have hvar : ∀ k,p k*(opponent k-mean)^2=
      p k*opponent k^2-2*mean*(p k*opponent k)+p k*mean^2 := by
    intro k
    ring
  simp_rw [hexp,hvar]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,hp,one_mul]
  change z^2-2*z*h*mean+h^2*(∑ k,p k*opponent k^2)=
    (z-h*mean)^2+h^2*((∑ k,p k*opponent k^2)-2*mean*mean+mean^2)
  ring

/-- Nearest menu points are exactly the finite-menu minimizers. -/
theorem nearest_menu {n γ opponent x y : ℝ} (hn : 2 ≤ n) (hγ : γ<1) :
    closenessLoss n γ opponent x ≤ closenessLoss n γ opponent y ↔
      |x-responseFactor n γ*opponent| ≤ |y-responseFactor n γ*opponent| := by
  have hc : 0<(1-γ/n)^2 := by
    apply sq_pos_of_ne_zero
    have hng : γ/n<1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  unfold closenessLoss
  rw [mul_le_mul_iff_right₀ hc,← sq_abs (x-_),← sq_abs (y-_)]
  exact sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)

/-- The literal recursion is a finite multiplication sequence. -/
def forecast (h z : ℝ) (d : ℕ) : ℝ := z*h^d

theorem forecast_step (h z : ℝ) (d : ℕ) : forecast h z (d+1)=forecast h z d*h := by
  unfold forecast
  rw [pow_succ]
  ring

theorem forecast_loss (n γ z : ℝ) (d k : ℕ) :
    closenessLoss n γ (forecast (responseFactor n γ) z k)
      (forecast (responseFactor n γ) z d)=
        (1-γ/n)^2*z^2*((responseFactor n γ)^d-(responseFactor n γ)^(k+1))^2 := by
  unfold closenessLoss forecast
  rw [pow_succ]
  ring

theorem forecast_strict_decrease {h z : ℝ} (hh : h∈Set.Ioo (0 : ℝ) 1)
    (hz : 0< z) {d k : ℕ} (hd : d< k+1) :
    (forecast h z (d+1)-forecast h z (k+1))^2<
      (forecast h z d-forecast h z (k+1))^2 := by
  have hp : h^(d+1)< h^d := by
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos hh.1 d) hh.2
  have hk : h^(k+1) ≤ h^(d+1) :=
    pow_le_pow_of_le_one hh.1.le hh.2.le (Nat.succ_le_of_lt hd)
  have ha : 0 ≤ forecast h z (d+1)-forecast h z (k+1) := by
    unfold forecast
    nlinarith [mul_le_mul_of_nonneg_left hk hz.le]
  have hb : forecast h z (d+1)-forecast h z (k+1)<
      forecast h z d-forecast h z (k+1) := by
    unfold forecast
    nlinarith [mul_lt_mul_of_pos_left hp hz]
  nlinarith

theorem forecast_strict_increase {h z : ℝ} (hh : h∈Set.Ioo (0 : ℝ) 1)
    (hz : 0< z) {d k : ℕ} (hd : k+1 ≤ d) :
    (forecast h z d-forecast h z (k+1))^2<
      (forecast h z (d+1)-forecast h z (k+1))^2 := by
  have hp : h^(d+1)< h^d := by
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos hh.1 d) hh.2
  have hk : h^d ≤ h^(k+1) := pow_le_pow_of_le_one hh.1.le hh.2.le hd
  have ha : forecast h z d-forecast h z (k+1) ≤ 0 := by
    unfold forecast
    nlinarith [mul_le_mul_of_nonneg_left hk hz.le]
  have hb : forecast h z (d+1)-forecast h z (k+1)<
      forecast h z d-forecast h z (k+1) := by
    unfold forecast
    nlinarith [mul_lt_mul_of_pos_left hp hz]
  nlinarith

theorem exact_closeness :
    closenessLoss 3 (2/3) 20 20=400/9 ∧
    closenessLoss 3 (2/3) 20 0=6400/81 ∧
    closenessLoss 3 (2/3) 20 (80/7)=0 ∧
    closenessLoss 3 (2/3) 20 0-closenessLoss 3 (2/3) 20 20=2800/81 ∧
    closenessLoss 3 (2/3) 20 (320/49)=6400/441 := by
  norm_num [closenessLoss,responseFactor]

def thirdPass (θ4 : ℝ) : ℝ := 3+3*θ4

def firstPass (θ2 θ4 : ℝ) : ℝ := 1+θ2*(max 4 (thirdPass θ4)-1)

theorem centipede_conditional (θ2 θ4 : ℝ) :
    thirdPass θ4=(1-θ4)*3+θ4*6 ∧
    firstPass θ2 θ4=(1-θ2)*1+θ2*max 4 (thirdPass θ4) := by
  simp only [thirdPass,firstPass]
  constructor <;> ring

theorem centipede_thresholds (θ2 θ4 : ℝ) :
    (4< thirdPass θ4 ↔ (1/3 : ℝ)<θ4) ∧
    (2< firstPass θ2 θ4 ↔ 1/(max 4 (thirdPass θ4)-1)<θ2) := by
  have hd : 0< max 4 (thirdPass θ4)-1 := by linarith [le_max_left 4 (thirdPass θ4)]
  refine ⟨by unfold thirdPass; constructor <;> intro h <;> linarith,?_⟩
  rw [div_lt_iff₀ hd]
  unfold firstPass
  constructor <;> intro h <;> nlinarith

def centipedePay (take3 : Bool) (pass2 pass4 : Bool) : ℝ :=
  if pass2 then if take3 then 4 else if pass4 then 6 else 3 else 1

theorem exact_centipede :
    centipedePay false true false=3 ∧ (2 : ℝ)<3 ∧
    centipedePay true true false=4 ∧
    centipedePay false true true=6 ∧
    (5 : ℝ)>4 ∧ (4 : ℝ)>3 ∧ (3 : ℝ)>2 ∧ (2 : ℝ)>1 := by
  norm_num [centipedePay]

theorem corrected_tie_cost {costCorrect costSimple : ℝ} (hc : costSimple< costCorrect) :
    6-costCorrect<6-costSimple := by linarith

end
end MindFormal.A695LogicPaper.PaperGames
