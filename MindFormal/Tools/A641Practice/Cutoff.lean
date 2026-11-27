import MindFormal.Tools.A641Practice.QueryWindow
import MindFormal.Tools.A641Practice.Dilution

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set Filter
open scoped Topology

def queryShare (L z g K w : ℝ) : ℝ :=
  queryRaw (L+K*z) (K*w) g z/(L+K*z+queryRaw (L+K*z) (K*w) g z)

theorem query_share_upper {L z g K w : ℝ} (hL : 0 < L) (hz : 0 < z)
    (hg : 0 ≤ g) (hK : 0 < K) (hw : 0 ≤ w) (hp : g*(L+K*z) < z) :
    queryShare L z g K w ≤ w*K*z/(L+K*z)^2 ∧
    queryLimit L z g K w ≤ queryShare L z g K w := by
  have hU : 0 < L+K*z := by positivity
  have ha : 0 ≤ K*w := mul_nonneg hK.le hw
  have hn := query_raw_nonnegative hU ha hg hp
  have hf := query_raw_fixed hU ha hg hp
  have hcue : max (z/(L+K*z+queryRaw (L+K*z) (K*w) g z)-g) 0 ≤ z/(L+K*z) := by
    apply max_le
    · exact (sub_le_self _ hg).trans (div_le_div_of_nonneg_left hz.le hU (by linarith))
    · positivity
  have hraw := mul_le_mul_of_nonneg_left hcue ha
  rw [← hf.1] at hraw
  have hs := (div_le_div_of_nonneg_left hn hU (show L+K*z ≤ L+K*z+queryRaw (L+K*z) (K*w) g z by linarith)).trans
    (div_le_div_of_nonneg_right hraw hU.le)
  have he : (K*w*(z/(L+K*z)))/(L+K*z)=w*K*z/(L+K*z)^2 := by field_simp
  refine ⟨by simpa only [he,queryShare] using hs,?_⟩
  dsimp only [queryLimit,queryOutcome]
  rw [(query_cue_root hU ha hg hp).2.1]
  exact max_le (sub_le_self _ hg) (div_nonneg hn (by linarith))

theorem independent_query_bound {L z g Υ p w : ℝ} {n : ℕ}
    (hL : 0 < L) (hz : 0 < z) (hg : 0 ≤ g) (hΥ : 0 < Υ)
    (hp : p ∈ Ioo (0:ℝ) 1) (hw : 0 ≤ w)
    (hlink : w ≤ Υ*p^n/(1+n*p)) (hquery : g*(L+(n+1)*z) < z) :
    queryShare L z g (n+1) w ≤ Υ*p^n/(4*L) ∧
    queryShare L z g (n+1) w ≤ Υ*p^n/(p*z*(n+1)^2) := by
  have hp₀ := hp.1
  have hK : 0 < (n:ℝ)+1 := by positivity
  have hU : 0 < L+((n:ℝ)+1)*z := by positivity
  have hA : 0 < 1+(n:ℝ)*p := by positivity
  have hpow : 0 ≤ Υ*p^n := by positivity
  have hbase := (query_share_upper hL hz hg hK hw hquery).1
  have hplain : w ≤ Υ*p^n := hlink.trans
    ((div_le_iff₀ hA).mpr (by nlinarith [mul_nonneg hpow (mul_nonneg (Nat.cast_nonneg n) hp₀.le)]))
  have hpool : 4*L*(((n:ℝ)+1)*z) ≤ (L+((n:ℝ)+1)*z)^2 := by
    nlinarith [sq_nonneg (L-((n:ℝ)+1)*z)]
  have hcoarse : w*((n:ℝ)+1)*z/(L+((n:ℝ)+1)*z)^2 ≤ Υ*p^n/(4*L) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hU) (by positivity : 0 < 4*L)]
    have h₁ := mul_le_mul_of_nonneg_left hpool hpow
    have h₂ := mul_le_mul_of_nonneg_right hplain (show 0 ≤ (((n:ℝ)+1)*z)*(4*L) by positivity)
    nlinarith only [h₁,h₂]
  have hfine : w*((n:ℝ)+1)*z/(L+((n:ℝ)+1)*z)^2 ≤ Υ*p^n/(p*z*((n:ℝ)+1)^2) := by
    have hL₁ := (le_div_iff₀ hA).mp hlink
    have hKp : p*((n:ℝ)+1) ≤ 1+(n:ℝ)*p := by linarith [hp.2]
    have h₁ := mul_le_mul_of_nonneg_left hKp hw
    have h₂ : (((n:ℝ)+1)*z)^2 ≤ (L+((n:ℝ)+1)*z)^2 := by
      nlinarith [mul_nonneg hL.le (mul_nonneg hK.le hz.le)]
    rw [div_le_div_iff₀ (sq_pos_of_pos hU) (by positivity : 0 < p*z*((n:ℝ)+1)^2)]
    have h₃ := mul_le_mul_of_nonneg_right (h₁.trans hL₁)
      (show 0 ≤ (((n:ℝ)+1)*z)^2 by positivity)
    have h₄ := mul_le_mul_of_nonneg_left h₂ hpow
    nlinarith only [h₃,h₄]
  exact ⟨hbase.trans hcoarse,hbase.trans hfine⟩

theorem geometric_cutoff {Υ L θ p : ℝ} {n : ℕ}
    (hΥ : 0 < Υ) (hL : 0 < L) (hθ : 0 < θ) (hp : p ∈ Ioo (0:ℝ) 1)
    (h : θ < Υ*p^n/(4*L)) :
    1 < Υ/(4*L*θ) ∧ (n:ℝ)+1 < 1+Real.log (Υ/(4*L*θ))/Real.log (1/p) := by
  have hp₀ := hp.1
  have hpow : p^n ≤ 1 := pow_le_one₀ hp.1.le hp.2.le
  have hprod : 4*L*θ < Υ*p^n := by nlinarith [(lt_div_iff₀ (show 0 < 4*L by positivity)).mp h]
  have hratio : 1 < Υ/(4*L*θ) := (one_lt_div (by positivity)).mpr (by nlinarith)
  have hsmall : (4*L*θ)/Υ < p^n := (div_lt_iff₀ hΥ).mpr (by nlinarith only [hprod])
  have hl := Real.log_lt_log (show 0 < (4*L*θ)/Υ by positivity) hsmall
  rw [Real.log_pow] at hl
  have hlog : 0 < Real.log (1/p) := Real.log_pos ((one_lt_div hp.1).mpr hp.2)
  have hinv : Real.log ((4*L*θ)/Υ)= -Real.log (Υ/(4*L*θ)) := by
    rw [show (4*L*θ)/Υ=(Υ/(4*L*θ))⁻¹ by rw [inv_div],Real.log_inv]
  have hpLog : Real.log p= -Real.log (1/p) := by rw [one_div,Real.log_inv,neg_neg]
  rw [hinv,hpLog] at hl
  refine ⟨hratio,?_⟩
  have hh := (lt_div_iff₀ hlog).mpr (show (n:ℝ)*Real.log (1/p)<Real.log (Υ/(4*L*θ)) by nlinarith only [hl])
  linarith

end
end MindFormal.A641Practice
