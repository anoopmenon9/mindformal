import MindFormal.Tools.A641Practice.Dilution

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set Filter
open scoped Topology

def independentMoment₁ (μ₀ μ₁ p : ℝ) (n : ℕ) := μ₀*p+(μ₁-μ₀)*p^(n+1)
def independentMoment₂ (μ₀ μ₁ p : ℝ) (n : ℕ) :=
  if n=0 then 0 else μ₀*p^2+(μ₁-μ₀)*p^(n+1)

theorem independent_average_formula {b d binding μ₀ μ₁ p : ℝ} (hp : p≠0) (n : ℕ) :
    b*(μ₁*p^(n+1))/teachingAverage (n+1) d binding
      (independentMoment₁ μ₀ μ₁ p n) (independentMoment₂ μ₀ μ₁ p n) (μ₁*p^(n+1))=
      independentLink b d binding μ₀ μ₁ p n := by
  have he : teachingAverage (n+1) d binding
      (independentMoment₁ μ₀ μ₁ p n) (independentMoment₂ μ₀ μ₁ p n) (μ₁*p^(n+1))=
      p*independentDenominator d binding μ₀ μ₁ p n := by
    dsimp only [teachingAverage,independentMoment₁,independentMoment₂,independentDenominator]
    cases n with
    | zero => norm_num; ring
    | succ n => simp only [Nat.succ_ne_zero,ite_false,Nat.cast_add,Nat.cast_one]; rw [pow_succ]; ring
  rw [he,independentLink,pow_succ]
  rw [mul_comm p (independentDenominator d binding μ₀ μ₁ p n)]
  simp only [← mul_assoc]
  rw [mul_div_mul_right _ _ hp]

def mixtureJoint (ζ p : ℝ) (n : ℕ) := ζ*p+(1-ζ)*p^(n+1)
def mixturePair (ζ p : ℝ) := ζ*p+(1-ζ)*p^2
def dependentMoment₁ (μ₀ μ₁ ζ p : ℝ) (n : ℕ) := μ₀*p+(μ₁-μ₀)*mixtureJoint ζ p n
def dependentMoment₂ (μ₀ μ₁ ζ p : ℝ) (n : ℕ) :=
  if n=0 then 0 else μ₀*mixturePair ζ p+(μ₁-μ₀)*mixtureJoint ζ p n
def dependentDenominator (d binding μ₀ μ₁ ζ p : ℝ) (n : ℕ) :=
  teachingAverage (n+1) d binding (dependentMoment₁ μ₀ μ₁ ζ p n)
    (dependentMoment₂ μ₀ μ₁ ζ p n) (μ₁*mixtureJoint ζ p n)
def dependentLink (b d binding μ₀ μ₁ ζ p : ℝ) (n : ℕ) :=
  b*μ₁*mixtureJoint ζ p n/dependentDenominator d binding μ₀ μ₁ ζ p n

theorem dependent_denominator_formula (d binding μ₀ μ₁ ζ p : ℝ) (n : ℕ) :
    dependentDenominator d binding μ₀ μ₁ ζ p n=
      d*((μ₀*p+(μ₁-μ₀)*mixtureJoint ζ p n)+
        n*(μ₀*mixturePair ζ p+(μ₁-μ₀)*mixtureJoint ζ p n))+
        binding*μ₁*mixtureJoint ζ p n := by
  dsimp only [dependentDenominator,teachingAverage,dependentMoment₁,dependentMoment₂]
  cases n with
  | zero => norm_num; ring
  | succ n => simp only [Nat.succ_ne_zero,ite_false,Nat.cast_add,Nat.cast_one]; ring

theorem mixture_joint_limit {p ζ : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    Tendsto (mixtureJoint ζ p) atTop (𝓝 (ζ*p)) := by
  change Tendsto (fun n : ℕ ↦ ζ*p+(1-ζ)*p^(n+1)) atTop (𝓝 (ζ*p))
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.1.le hp.2).comp (tendsto_add_atTop_nat 1)
  simpa only [mul_zero,add_zero,mixtureJoint,Function.comp_def] using
    (tendsto_const_nhds.add (h.const_mul (1-ζ)) :
      Tendsto (fun n : ℕ ↦ ζ*p+(1-ζ)*p^(n+1)) atTop (𝓝 (ζ*p+(1-ζ)*0)))

theorem dependent_denominator_limit {d binding μ₀ μ₁ ζ p : ℝ}
    (hp : p ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n : ℕ ↦ dependentDenominator d binding μ₀ μ₁ ζ p n/(n+1))
      atTop (𝓝 (d*(μ₁*ζ*p+μ₀*(1-ζ)*p^2))) := by
  have hj := mixture_joint_limit (ζ:=ζ) hp
  have hi := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
  let m₁ n := μ₀*p+(μ₁-μ₀)*mixtureJoint ζ p n
  let m₂ n := μ₀*mixturePair ζ p+(μ₁-μ₀)*mixtureJoint ζ p n
  have h₁ : Tendsto m₁ atTop (𝓝 (μ₀*p+(μ₁-μ₀)*(ζ*p))) :=
    tendsto_const_nhds.add (hj.const_mul _)
  have h₂ : Tendsto m₂ atTop (𝓝 (μ₀*mixturePair ζ p+(μ₁-μ₀)*(ζ*p))) :=
    tendsto_const_nhds.add (hj.const_mul _)
  have he n : dependentDenominator d binding μ₀ μ₁ ζ p n/(n+1)=
      d*(m₂ n+(m₁ n-m₂ n)*(1/((n:ℝ)+1)))+
        binding*μ₁*mixtureJoint ζ p n*(1/((n:ℝ)+1)) := by
    rw [dependent_denominator_formula]
    dsimp only [m₁,m₂]
    field_simp
    ring
  simp_rw [he]
  have h := ((h₂.add ((h₁.sub h₂).mul hi)).const_mul d).add
    ((hj.const_mul (binding*μ₁)).mul hi)
  have hl : d*(μ₀*mixturePair ζ p+(μ₁-μ₀)*(ζ*p))=
      d*(μ₁*ζ*p+μ₀*(1-ζ)*p^2) := by dsimp only [mixturePair]; ring
  simpa only [mul_zero,add_zero,hl,Pi.add_apply,Pi.mul_apply,Pi.sub_apply] using h

/-- A positive common component changes the family to an inverse-count
rate. The limit is positive, so this is a genuine Theta(1/K) statement. -/
theorem dependent_link_asymptotic {b d binding μ₀ μ₁ ζ p : ℝ}
    (hB : 0 < b) (hd : 0 < d) (h₀ : 0 < μ₀) (h₁ : 0 < μ₁)
    (hζ : ζ ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1) :
    0 < b*μ₁*ζ*p/(d*(μ₁*ζ*p+μ₀*(1-ζ)*p^2)) ∧
    Tendsto (fun n : ℕ ↦ (n+1)*dependentLink b d binding μ₀ μ₁ ζ p n)
      atTop (𝓝 (b*μ₁*ζ*p/(d*(μ₁*ζ*p+μ₀*(1-ζ)*p^2)))) := by
  have hp₀ := hp.1
  have hζ₀ := hζ.1
  have hζ₁ : 0 < 1-ζ := sub_pos.mpr hζ.2
  have hc : 0 < d*(μ₁*ζ*p+μ₀*(1-ζ)*p^2) := by positivity
  refine ⟨by positivity,?_⟩
  have h := ((mixture_joint_limit (ζ:=ζ) hp).const_mul (b*μ₁)).div
    (dependent_denominator_limit (d:=d) (binding:=binding) (μ₀:=μ₀) (μ₁:=μ₁) (ζ:=ζ) hp) hc.ne'
  convert h using 1
  · ext n
    dsimp only [dependentLink,Pi.div_apply]
    rw [div_div_eq_mul_div]
    ring
  · congr 2; ring

end
end MindFormal.A641Practice
