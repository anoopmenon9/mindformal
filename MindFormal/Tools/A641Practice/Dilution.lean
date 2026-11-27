import MindFormal.Tools.A641Practice.Teaching
import Mathlib.Analysis.SpecificLimits.Normed

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set Filter
open scoped Topology

/-- `n+1` factors. All constants are held across the comparison family. -/
def independentDenominator (d binding μ₀ μ₁ p : ℝ) (n : ℕ) : ℝ :=
  d*μ₀*(1+n*p)+(d*(n+1)*(μ₁-μ₀)+binding*μ₁)*p^n
def independentLink (b d binding μ₀ μ₁ p : ℝ) (n : ℕ) : ℝ :=
  b*μ₁*p^n/independentDenominator d binding μ₀ μ₁ p n

theorem weighted_cue_lower {p μ₀ μ₁ : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    min μ₀ μ₁*(1+n*p) ≤ μ₀*(1+n*p)+(n+1)*(μ₁-μ₀)*p^n := by
  have hs : (n+1:ℝ)*p^n ≤ 1+n*p := by
    cases n with
    | zero => norm_num
    | succ n =>
      have hpow : p^(n+1) ≤ p := by
        rw [pow_succ]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (show p^n ≤ 1 from pow_le_one₀ hp.1.le hp.2.le) hp.1.le
      have hpow₁ : p^(n+1) ≤ 1 := pow_le_one₀ hp.1.le hp.2.le
      have hm := mul_le_mul_of_nonneg_left hpow (show 0 ≤ (n:ℝ)+1 by positivity)
      push_cast
      nlinarith only [hm,hpow₁]
  have hA : 0 ≤ 1+n*p-(n+1)*p^n := sub_nonneg.mpr hs
  have hB : 0 ≤ (n+1:ℝ)*p^n := mul_nonneg (by positivity) (pow_nonneg hp.1.le _)
  have ha := mul_le_mul_of_nonneg_right (min_le_left μ₀ μ₁) hA
  have hb := mul_le_mul_of_nonneg_right (min_le_right μ₀ μ₁) hB
  nlinarith only [ha,hb]

theorem independent_denominator_positive {d binding μ₀ μ₁ p : ℝ}
    (hd : 0 < d) (hb : 0 < binding) (h₀ : 0 < μ₀) (h₁ : 0 < μ₁)
    (hp : p ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    0 < independentDenominator d binding μ₀ μ₁ p n := by
  have hp₀ := hp.1
  have hl := weighted_cue_lower (μ₀:=μ₀) (μ₁:=μ₁) hp n
  have hm : 0 < min μ₀ μ₁ := lt_min h₀ h₁
  have ht : 0 < 1+(n:ℝ)*p := by positivity
  have hx := mul_le_mul_of_nonneg_left hl hd.le
  have hn : 0 < binding*μ₁*p^n := by positivity
  dsimp only [independentDenominator]
  nlinarith only [hx,mul_pos hd (mul_pos hm ht),hn]

theorem independent_link_decreasing {b d binding μ₀ μ₁ p : ℝ}
    (hB : 0 < b) (hd : 0 < d) (hb : 0 < binding) (h₀ : 0 < μ₀) (h₁ : 0 < μ₁)
    (hp : p ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    independentLink b d binding μ₀ μ₁ p (n+1) < independentLink b d binding μ₀ μ₁ p n := by
  have hp₀ := hp.1
  have hD := independent_denominator_positive hd hb h₀ h₁ hp n
  have hD' := independent_denominator_positive hd hb h₀ h₁ hp (n+1)
  have hinc : 0 < independentDenominator d binding μ₀ μ₁ p (n+1)-
      p*independentDenominator d binding μ₀ μ₁ p n := by
    have hs : 0 ≤ 1-p^(n+1)+(n:ℝ)*p*(1-p) := by
      have hx : p^(n+1) ≤ 1 := pow_le_one₀ hp.1.le hp.2.le
      exact add_nonneg (sub_nonneg.mpr hx)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hp.1.le) (sub_nonneg.mpr hp.2.le))
    have hpos := add_pos_of_nonneg_of_pos (mul_nonneg h₀.le hs)
      (mul_pos h₁ (pow_pos hp.1 (n+1)))
    have he : independentDenominator d binding μ₀ μ₁ p (n+1)-
        p*independentDenominator d binding μ₀ μ₁ p n=
        d*(μ₀*(1-p^(n+1)+(n:ℝ)*p*(1-p))+μ₁*p^(n+1)) := by
      dsimp only [independentDenominator]
      push_cast
      rw [pow_succ]
      ring
    rw [he]
    exact mul_pos hd hpos
  dsimp only [independentLink]
  apply (div_lt_div_iff₀ hD' hD).mpr
  rw [pow_succ]
  nlinarith only [mul_pos (show 0 < b*μ₁*p^n by positivity) hinc]

theorem independent_link_upper {b d binding μ₀ μ₁ p : ℝ}
    (hB : 0 < b) (hd : 0 < d) (hb : 0 < binding) (h₀ : 0 < μ₀) (h₁ : 0 < μ₁)
    (hp : p ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    independentLink b d binding μ₀ μ₁ p n ≤
      (b*μ₁/(d*min μ₀ μ₁))*p^n/(1+n*p) := by
  have hp₀ := hp.1
  have hD := independent_denominator_positive hd hb h₀ h₁ hp n
  have hl := mul_le_mul_of_nonneg_left (weighted_cue_lower (μ₀:=μ₀) (μ₁:=μ₁) hp n) hd.le
  have hsmall : 0 < d*min μ₀ μ₁*(1+(n:ℝ)*p) := by
    exact mul_pos (mul_pos hd (lt_min h₀ h₁)) (by positivity)
  have hle : d*min μ₀ μ₁*(1+(n:ℝ)*p) ≤ independentDenominator d binding μ₀ μ₁ p n := by
    dsimp only [independentDenominator]
    nlinarith only [hl,show 0 ≤ binding*μ₁*p^n by positivity]
  have he := (div_le_div_iff₀ hD hsmall).mpr
    (mul_le_mul_of_nonneg_left hle (show 0 ≤ b*μ₁*p^n by positivity))
  calc
    independentLink b d binding μ₀ μ₁ p n ≤ b*μ₁*p^n/(d*min μ₀ μ₁*(1+n*p)) := he
    _ = (b*μ₁/(d*min μ₀ μ₁))*p^n/(1+n*p) := by rw [div_mul_eq_div_div]; ring

theorem independent_denominator_limit {d binding μ₀ μ₁ p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n : ℕ ↦ independentDenominator d binding μ₀ μ₁ p n/(n+1))
      atTop (𝓝 (d*μ₀*p)) := by
  have hi := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
  have hpw := tendsto_pow_atTop_nhds_zero_of_lt_one hp.1.le hp.2
  have h : Tendsto (fun n : ℕ ↦ d*μ₀*(p+(1-p)*(1/((n:ℝ)+1)))+
      (d*(μ₁-μ₀)+binding*μ₁*(1/((n:ℝ)+1)))*p^n) atTop
      (𝓝 (d*μ₀*(p+(1-p)*0)+(d*(μ₁-μ₀)+binding*μ₁*0)*0)) :=
    (tendsto_const_nhds.mul (tendsto_const_nhds.add
    (tendsto_const_nhds.mul hi))).add
    ((tendsto_const_nhds.add (tendsto_const_nhds.mul hi)).mul hpw)
  have he n : independentDenominator d binding μ₀ μ₁ p n/(n+1)=
      d*μ₀*(p+(1-p)*(1/((n:ℝ)+1)))+
        (d*(μ₁-μ₀)+binding*μ₁*(1/((n:ℝ)+1)))*p^n := by
    dsimp only [independentDenominator]
    field_simp
    ring
  simp_rw [he]
  simpa only [mul_zero,add_zero] using h

theorem independent_link_asymptotic {b d binding μ₀ μ₁ p : ℝ}
    (hd : 0 < d) (hb : 0 < binding) (h₀ : 0 < μ₀) (h₁ : 0 < μ₁)
    (hp : p ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (n+1)*independentLink b d binding μ₀ μ₁ p n/p^n)
      atTop (𝓝 (b*μ₁/(d*μ₀*p))) := by
  have hp₀ := hp.1
  have h : Tendsto (fun n : ℕ ↦ b*μ₁/(independentDenominator d binding μ₀ μ₁ p n/(n+1)))
      atTop (𝓝 (b*μ₁/(d*μ₀*p))) := tendsto_const_nhds.div (independent_denominator_limit (d:=d)
    (binding:=binding) (μ₀:=μ₀) (μ₁:=μ₁) hp) (show d*μ₀*p≠0 by positivity)
  convert h using 1
  ext n
  dsimp only [independentLink]
  field_simp [(independent_denominator_positive hd hb h₀ h₁ hp n).ne',hp.1.ne']

theorem independent_link_ratio {b d binding μ₀ μ₁ p : ℝ}
    (hB : 0 < b) (hd : 0 < d) (hb : 0 < binding) (h₀ : 0 < μ₀) (h₁ : 0 < μ₁)
    (hp : p ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n : ℕ ↦ independentLink b d binding μ₀ μ₁ p (n+1)/
      independentLink b d binding μ₀ μ₁ p n) atTop (𝓝 p) := by
  have hp₀ := hp.1
  let A (n : ℕ) := ((n:ℝ)+1)*independentLink b d binding μ₀ μ₁ p n/p^n
  have hA : Tendsto A atTop (𝓝 (b*μ₁/(d*μ₀*p))) :=
    independent_link_asymptotic hd hb h₀ h₁ hp
  have hA' := hA.comp (tendsto_add_atTop_nat 1)
  have hi := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
  have h : Tendsto (fun n : ℕ ↦ p*(1-1/(((n+1:ℕ):ℝ)+1))*(A (n+1)/A n)) atTop
      (𝓝 (p*(1-0)*((b*μ₁/(d*μ₀*p))/(b*μ₁/(d*μ₀*p))))) :=
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub hi)).mul
    (hA'.div hA (show b*μ₁/(d*μ₀*p)≠0 by positivity))
  have he n : independentLink b d binding μ₀ μ₁ p (n+1)/independentLink b d binding μ₀ μ₁ p n=
      p*(1-1/(((n+1:ℕ):ℝ)+1))*(A (n+1)/A n) := by
    dsimp only [A,independentLink]
    push_cast
    rw [pow_succ]
    field_simp [(independent_denominator_positive hd hb h₀ h₁ hp n).ne',
      (independent_denominator_positive hd hb h₀ h₁ hp (n+1)).ne',hp.1.ne',hB.ne',h₁.ne']
    ring
  simp_rw [he]
  simpa only [sub_zero,mul_one,div_self (show b*μ₁/(d*μ₀*p)≠0 by positivity)] using h

end
end MindFormal.A641Practice
