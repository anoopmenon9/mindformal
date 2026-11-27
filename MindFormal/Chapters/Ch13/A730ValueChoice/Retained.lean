import MindFormal.Chapters.Ch13.A730ValueChoice.AllaisFields
import MindFormal.Tools.A730ValueChoice.Race
import MindTag

set_option linter.style.header false

/-! 16.13.8: (AO8) retention through separate equal exposures and the native
race's continuous first-crossing margins, at the `ζ_G = 1` common money read. -/
namespace MindFormal.A730ValueChoice
noncomputable section
open Set Real DescriptionWeights DescriptionWeightsAlgebra Coefficients
open scoped BigOperators

/-- The four (AO7) scores at the common `ζ_G = 1` money read. -/
def scoreAo : Fin 4 → ℝ
  | 0 => (actual 1 4 5 (2 / 25) (21 / 50)).sA (gainCurve 2 1 1 1)
  | 1 => (actual 1 4 5 (2 / 25) (21 / 50)).sB (gainCurve 2 1 1 5) (gainCurve 2 1 1 1)
      (gainCurve 2 1 1 0)
  | 2 => (actual 1 4 5 (2 / 25) (21 / 50)).sC (gainCurve 2 1 1 1) (gainCurve 2 1 1 0)
  | 3 => (actual 1 4 5 (2 / 25) (21 / 50)).sD (gainCurve 2 1 1 5) (gainCurve 2 1 1 0)

theorem scoreAo_values :
    scoreAo 0 = 1 ∧ scoreAo 1 = 325 / 378 ∧ scoreAo 2 = 4 / 33 ∧ scoreAo 3 = 130 / 693 := by
  obtain ⟨-, -, -, -, h11, h210, h211, h289, h310, h389, h301⟩ := ac7_values
  have g1 : gainCurve 2 1 1 1 = 1 := by norm_num [gainCurve]
  have g5 : gainCurve 2 1 1 5 = 5 / 3 := by norm_num [gainCurve]
  have g0 : gainCurve 2 1 1 0 = 0 := by norm_num [gainCurve]
  simp only [scoreAo, actual, sA, sB, sC, sD, g1, g5, g0, h11, h210, h211, h310, h389]
  norm_num

/-- 16.13.8 (AO8, AC13–AC15). Under the equal-exposure activity carrier: Equation I
at a held target is solved by the relaxation `T + (x₀ − T)e^{−νt}`, its only
solution through its entering value; two successive exposures of duration `d`
from zero leave a code described first at `χ w ϑ d_ret` and one described second
at `χ w ϑ` (`d_ret = e^{−νd}`, `ϑ = 1 − d_ret`), and the one common
money-to-response rule `G(m)/(χϑ)` summed over an option's own codes gives the
retained score `J_μ = d_μ S_μ`. With the (AO7) scores `(1, 325/378, 4/33,
130/693)` and `0 < d_ret ≤ 1`, both original choices survive both reading orders
exactly when `d_ret > 325/378 = max(325/378, 42/65)`; at `d_ret = 199/200` the
worst-order retained gaps are `5111/37800` and `907/13860`, every retained score
lies in `[0, 1]`, and in each order the winning lead is at least `907/13860`.
In the shared response pool (supports `1 + J e^{−t}`, pool `3 + J_Σ e^{−t}`,
`g = 2/25`) the reference solves Equation I from zero, and the two responses
differ by `(J_w − J_r)e^{−t}∫₀ᵗ ds/(3 + J_Σe^{−s}) ≥ (J_w − J_r)te^{−t}/5`. The
continuous first-crossing margin: on any continuous actual scores, the two
offered outputs within `E_O = 10⁻⁶` of their references on `[0, 1]` and every
other output below `ω = 1/20` there, the first time any output reaches `ω` lies
in `[log(184/179), 1]`, the intended output reaches `ω` there, no output reached
it earlier, and no other output reaches it at that time, so V's first act after
the released clock is the intended one whatever its priority. -/
@[clause "16.13" 8]
theorem result_16_13_8_L730 :
    (∀ ν T x₀ t : ℝ, HasDerivAt (relax ν T x₀) (ν * (T - relax ν T x₀ t)) t) ∧
    (∀ ν T x₀ : ℝ, relax ν T x₀ 0 = x₀) ∧
    (∀ (ν T a b : ℝ) (y : ℝ → ℝ), ContinuousOn y (Icc a b) →
      (∀ t ∈ Ico a b, HasDerivWithinAt y (ν * (T - y t)) (Ici t) t) →
      ∀ t ∈ Icc a b, y t = relax ν T (y a) (t - a)) ∧
    (∀ ν d χ w : ℝ,
      relax ν 0 (relax ν (χ * w) 0 d) d = χ * w * (1 - exp (-ν * d)) * exp (-ν * d) ∧
      relax ν (χ * w) (relax ν 0 0 d) d = χ * w * (1 - exp (-ν * d))) ∧
    (∀ (ι : Type) (s : Finset ι) (χ ϑ dμ : ℝ) (w G : ι → ℝ), χ ≠ 0 → ϑ ≠ 0 →
      ∑ c ∈ s, G c / (χ * ϑ) * (χ * w c * ϑ * dμ) = dμ * ∑ c ∈ s, w c * G c) ∧
    (scoreAo 0 = 1 ∧ scoreAo 1 = 325 / 378 ∧ scoreAo 2 = 4 / 33 ∧ scoreAo 3 = 130 / 693) ∧
    (∀ d : ℝ, 0 < d → d ≤ 1 →
      ((scoreAo 1 < d * scoreAo 0 ∧ d * scoreAo 1 < scoreAo 0 ∧
        scoreAo 2 < d * scoreAo 3 ∧ d * scoreAo 2 < scoreAo 3) ↔ 325 / 378 < d)) ∧
    (scoreAo 1 / scoreAo 0 = 325 / 378 ∧ scoreAo 2 / scoreAo 3 = 42 / 65 ∧
      max (325 / 378 : ℝ) (42 / 65) = 325 / 378) ∧
    (min (199 / 200 * scoreAo 0 - scoreAo 1) (scoreAo 0 - 199 / 200 * scoreAo 1) = 5111 / 37800 ∧
      min (199 / 200 * scoreAo 3 - scoreAo 2) (scoreAo 3 - 199 / 200 * scoreAo 2) =
        907 / 13860) ∧
    (∀ dw dl : ℝ, (dw = 199 / 200 ∧ dl = 1) ∨ (dw = 1 ∧ dl = 199 / 200) →
      (0 ≤ dl * scoreAo 1 ∧ dw * scoreAo 0 ≤ 1 ∧ 907 / 13860 ≤ dw * scoreAo 0 - dl * scoreAo 1) ∧
      (0 ≤ dl * scoreAo 2 ∧ dw * scoreAo 3 ≤ 1 ∧ 907 / 13860 ≤ dw * scoreAo 3 - dl * scoreAo 2)) ∧
    (∀ Jw Jr : ℝ, 0 ≤ Jr → Jr ≤ Jw → Jw ≤ 1 → ∀ t, 0 ≤ t →
      HasDerivAt (respRef Jw (Jw + Jr) (2 / 25))
        (respTarget Jw (Jw + Jr) (2 / 25) t - respRef Jw (Jw + Jr) (2 / 25) t) t ∧
      respRef Jw (Jw + Jr) (2 / 25) 0 = 0 ∧
      respRef Jw (Jw + Jr) (2 / 25) t - respRef Jr (Jw + Jr) (2 / 25) t =
        (Jw - Jr) * exp (-t) * ∫ s in (0 : ℝ)..t, 1 / (3 + (Jw + Jr) * exp (-s)) ∧
      (Jw - Jr) * t * exp (-t) / 5 ≤
        respRef Jw (Jw + Jr) (2 / 25) t - respRef Jr (Jw + Jr) (2 / 25) t) ∧
    (∀ (ι : Type) [Finite ι] (w r : ι) (Jw Jr : ℝ) (a : ι → ℝ → ℝ),
      0 ≤ Jr → Jr ≤ 1 → Jw ≤ 1 → 907 / 13860 ≤ Jw - Jr →
      (∀ k, ContinuousOn (a k) (Icc 0 1)) →
      (∀ t ∈ Icc (0 : ℝ) 1, |a w t - respRef Jw (Jw + Jr) (2 / 25) t| ≤ 1 / 10 ^ 6) →
      (∀ t ∈ Icc (0 : ℝ) 1, |a r t - respRef Jr (Jw + Jr) (2 / 25) t| ≤ 1 / 10 ^ 6) →
      (∀ k, k ≠ w → k ≠ r → ∀ t ∈ Icc (0 : ℝ) 1, a k t < 1 / 20) →
      ∃ ts ∈ Icc (log (184 / 179)) 1, 1 / 20 ≤ a w ts ∧
        (∀ s ∈ Ico 0 ts, ∀ k, a k s < 1 / 20) ∧ ∀ k, k ≠ w → a k ts < 1 / 20) := by
  obtain ⟨s0, s1, s2, s3⟩ := scoreAo_values
  refine ⟨relax_hasDerivAt, relax_zero, fun _ _ _ _ _ hc hd ↦ relax_unique hc hd,
    two_readings, fun _ s _ _ _ _ _ hχ hϑ ↦ retained_score s _ _ _ _ _ hχ hϑ,
    scoreAo_values, fun d hd hd1 ↦ ?_, ?_, ?_, fun dw dl h ↦ ?_,
    fun Jw Jr hr0 hrw hw1 t ht ↦ ?_, fun ι _ w r Jw Jr a hr0 hr1 hw1 hlead hc hw hr hoff ↦ ?_⟩
  · rw [s0, s1, s2, s3]
    constructor
    · rintro ⟨h1, -, -, -⟩; linarith
    · intro h
      refine ⟨by linarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rw [s0, s1, s2, s3]; norm_num
  · rw [s0, s1, s2, s3]; norm_num
  · rw [s0, s1, s2, s3]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  · have hsum : 0 ≤ Jw + Jr := by linarith
    exact ⟨respRef_hasDerivAt hsum t, respRef_zero _ _ _, respRef_sub hsum t,
      respRef_lead hsum (by linarith) hrw ht⟩
  · have hw0 : 0 ≤ Jw := by linarith
    obtain ⟨hpre, hone, hgap, hpos, hle1, hlate⟩ := original_margins hw0 hw1 hr0 hr1 hlead
    refine first_crossing hpos hle1 a w hc (fun k t ht ↦ ?_) ?_ (fun k hk ↦ ?_)
    · have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans hle1⟩
      by_cases hkw : k = w
      · subst hkw
        have := abs_le.mp (hw t htI)
        have := (hpre t ht).1
        norm_num at *
        linarith
      by_cases hkr : k = r
      · subst hkr
        have := abs_le.mp (hr t htI)
        have := (hpre t ht).2
        norm_num at *
        linarith
      exact hoff k hkw hkr t htI
    · have := abs_le.mp (hw 1 ⟨zero_le_one, le_rfl⟩)
      norm_num at *
      linarith
    · by_cases hkr : k = r
      · subst hkr
        left
        intro t ht
        have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hpos.le.trans ht.1, ht.2⟩
        have h1 := abs_le.mp (hw t htI)
        have h2 := abs_le.mp (hr t htI)
        have h3 := hlate t ht
        linarith [h3.1, h3.2]
      · exact Or.inr (hoff k hk hkr)

end
end MindFormal.A730ValueChoice
