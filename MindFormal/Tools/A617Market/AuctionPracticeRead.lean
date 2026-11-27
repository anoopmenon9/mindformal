import MindFormal.Tools.A617Market.AuctionPractice
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market.Auction
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The standardized finite Gaussian practice argument in IM1.2. -/
theorem standardized_argument {x : ℝ} (hx : 0≤x) (hx1 : x<1) :
    (1-x)/Real.sqrt (1-x^2)=Real.sqrt ((1-x)/(1+x)) := by
  have hp : 0<1-x^2 := by nlinarith
  have hq : 0<(1-x)/(1+x) := div_pos (by linarith) (by linarith)
  have hs : ((1-x)/Real.sqrt (1-x^2))^2=(1-x)/(1+x) := by
    rw [div_pow,Real.sq_sqrt hp.le]
    field_simp
    ring
  have hn : 0≤(1-x)/Real.sqrt (1-x^2) := div_nonneg (by linarith) (Real.sqrt_nonneg _)
  nlinarith [Real.sq_sqrt hq.le,Real.sqrt_nonneg ((1-x)/(1+x))]

theorem practice_argument_formula {e target : ℝ} (he : 0<e) (he1 : e<1)
    (v : ℝ≥0) {m : ℕ} (hm : 0 < m) :
    target*(1-e^m)/Real.sqrt (practiceVariance e v m)=
      target/Real.sqrt ((v:ℝ)/(1-e^2))*Real.sqrt ((1-e^m)/(1+e^m)) := by
  have hpow : e^m<1 := pow_lt_one₀ he.le he1 (by omega)
  have he2 : e^2≠1 := ne_of_lt (by nlinarith : e^2<1)
  rw [practiceVariance_formula e v m he2]
  rw [show e^(2*m)=(e^m)^2 by rw [← pow_mul,Nat.mul_comm]]
  have hv : 0≤(v:ℝ)/(1-e^2) := div_nonneg v.coe_nonneg (by nlinarith)
  rw [Real.sqrt_mul hv,← standardized_argument (pow_nonneg he.le _) hpow]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem practice_probability_formula {e target : ℝ} (he : 0<e) (he1 : e<1)
    {v : ℝ≥0} (hv : 0 < v) (Z : ℕ → Ω → ℝ) (hi : iIndepFun Z μ)
    (hZ : ∀ j,HasLaw (Z j) (gaussianReal 0 v) μ) {m : ℕ} (hm : 0 < m) :
    μ.real {ω | 0<practice e target Z m ω}=
      normalCDF (target/Real.sqrt ((v:ℝ)/(1-e^2))*Real.sqrt ((1-e^m)/(1+e^m))) := by
  rw [gaussian_positive_chance (practice_gaussian e target v Z hi hZ m)
    (ne_of_gt (practiceVariance_positive (e:=e) hv hm)),practice_argument_formula he he1 v hm]

theorem practice_probability_increases {e target : ℝ} (he : 0<e) (he1 : e<1)
    (ht : 0<target) {v : ℝ≥0} (hv : 0 < v) (Z : ℕ → Ω → ℝ)
    (hi : iIndepFun Z μ) (hZ : ∀ j,HasLaw (Z j) (gaussianReal 0 v) μ)
    {m : ℕ} (hm : 0 < m) :
    μ.real {ω | 0<practice e target Z m ω}<μ.real {ω | 0<practice e target Z (m+1) ω} := by
  rw [practice_probability_formula he he1 hv Z hi hZ hm,
    practice_probability_formula he he1 hv Z hi hZ (by omega : 0 < m+1)]
  apply normalCDF_strictMono
  apply mul_lt_mul_of_pos_left
  · apply Real.sqrt_lt_sqrt (div_nonneg (by linarith [pow_lt_one₀ he.le he1 (by omega : m≠0)])
        (by positivity))
    apply (div_lt_div_iff₀ (by positivity : 0<1+e^m) (by positivity : 0<1+e^(m+1))).mpr
    rw [pow_succ]
    nlinarith [mul_pos (pow_pos he m) (sub_pos.mpr he1)]
  · exact div_pos ht (Real.sqrt_pos.mpr (div_pos (by exact_mod_cast hv) (by nlinarith)))

end
end MindFormal.A617Market.Auction
