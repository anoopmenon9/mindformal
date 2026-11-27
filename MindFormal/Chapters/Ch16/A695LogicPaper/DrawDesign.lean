import MindFormal.Chapters.Ch16.A695LogicPaper.DrawNative
import MindFormal.Tools.A695LogicPaper.DrawTuning

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory A595Paper Logic.L82.Paper
open scoped NNReal

/-- A useful lower bound on the exact filtered-source scale. The finite
rate can grow while the two activity innovations remain strictly positive. -/
theorem bit_scale_lower {ν σ : ℝ} (hν : 20 ≤ ν) (hσ : 0<σ) :
    σ/(2*ν) ≤ bitScale ν σ := by
  have hn : 0<ν := by linarith
  have hs := bit_scale_pos hn hσ
  have he : Real.exp (-2*ν) ≤ (1/2 : ℝ) := by
    have hx : 2 ≤ Real.exp (2*ν) := by linarith [Real.add_one_le_exp (2*ν)]
    rw [show -2*ν=-(2*ν) by ring,Real.exp_neg,inv_eq_one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith
  have hbs : bitScale ν σ^2*ν=σ^2*(1-Real.exp (-2*ν)) := by
    rw [bit_scale_sq hn]
    field_simp
  have h1 : σ^2 ≤ (bitScale ν σ)^2*(2*ν) := by
    have hh := mul_nonneg (sq_nonneg σ) (show 0 ≤ (1/2 : ℝ)-Real.exp (-2*ν) by linarith)
    nlinarith
  have h2 : 2*ν ≤ (2*ν)^2 := by nlinarith
  apply (sq_le_sq₀ (by positivity) hs.le).mp
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos (show 0<2*ν by positivity))).mpr
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))

theorem gaussian_bias_price {b s : ℝ} (hb : 0 ≤ b) (hs : 0<s) :
    2*b/Real.sqrt (2*Real.pi*s^2) ≤ b/s := by
  have hp : 0 ≤ 2*Real.pi := by positivity
  have hr : 2 ≤ Real.sqrt (2*Real.pi) := by
    have he := Real.sq_sqrt hp
    have hn := Real.sqrt_nonneg (2*Real.pi)
    nlinarith [Real.two_le_pi]
  rw [Real.sqrt_mul hp,Real.sqrt_sq hs.le]
  apply (div_le_div_iff₀ (by positivity) hs).mpr
  nlinarith [mul_nonneg hb (sub_nonneg.mpr hr)]

/-- CRS.3 chooses all primitive parameters once before the finite battery.
No native success or fairness certificate is an input to this choice. -/
theorem choose_draw_parameters (n : ℕ) {δ : ℝ} (hδ : 0<δ) :
    ∃ (P : EnvelopeParameters n) (σs : ℝ),P.parameters.σ ≤ σs ∧
      P.parameters.κ=paperDelivery n ∧ ordinaryPrice n P.K P.parameters.σ<δ ∧
      couplingPrice n P σs<δ := by
  let N : ℝ := n+4
  have hN : 4 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm := room_bounds hN
  have hd := decay_room_bounds hN
  have hmp := hm.1
  have hdp := hd.1
  have hbx : 0<activityNoiseRoom (n+4) := by
    unfold activityNoiseRoom activityRoom
    positivity
  obtain ⟨σs,hσs,_hcap,hprivate⟩ := choose_small_noise hbx hbx zero_lt_one
    (show 0<δ/8 by positivity) (c₁ := 4) (c₂ := 0)
  simp only [zero_mul,add_zero] at hprivate
  obtain ⟨ν,hν,hforget⟩ := choose_fast_rate hσs (show 0<δ/16 by positivity)
  have hνp : 0<ν := by linarith
  let s := bitScale ν σs
  have hsp : 0<s := bit_scale_pos hνp hσs
  let K := min (1/(128*N)) (δ*s/(1024*N))
  let χ := min (1/(8192*N)) (δ*s/1792)
  have hK : 0<K := lt_min (by positivity) (by positivity)
  have hχ : 0<χ := lt_min (by positivity) (by positivity)
  have hK0 : K ≤ 1/(64*N) := (min_le_left _ _).trans
    (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  have hχ0 : χ ≤ 1/(4096*N) := (min_le_left _ _).trans
    (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  have hKb : 8*N*K ≤ δ*s/128 := by
    have hh := (le_div_iff₀ (show 0<1024*N by positivity)).mp (min_le_right
      (1/(128*N)) (δ*s/(1024*N)))
    nlinarith
  have hχb : 14*χ ≤ δ*s/128 := by
    have hh := (le_div_iff₀ (by norm_num : (0 : ℝ)<1792)).mp
      (min_le_right (1/(8192*N)) (δ*s/1792))
    nlinarith
  let c := min (activityRoom N/(16*N)) (K*rowDecayRoom N/(96*N))
  have hcp : 0<c := lt_min (by positivity) (by positivity)
  have hbw : 0<relationNoiseRoom (n+4) K := by
    unfold relationNoiseRoom rowDecayRoom activityRoom
    positivity
  obtain ⟨σ₀,hσ₀,hs,hordinary⟩ := choose_small_noise hbx hbw hσs
    (show 0<δ/8 by positivity) (c₁ := 2*N) (c₂ := 2*N^2)
  let p : ComputationalParameters (n+4) := {
    size := by omega
    ν := ν
    χ := χ
    c := c
    σ := σ₀
    ν_lower := hν
    χ_pos := hχ
    c_pos := hcp
    σ_pos := hσ₀
    κ := paperDelivery n
    κ_nonnegative := paper_delivery_nonnegative n }
  let P : EnvelopeParameters n := {
    parameters := p
    K := K
    K_pos := hK
    K_bound := hK0
    χ_bound := hχ0
    c_bound := min_le_left _ _
    forcing_bound := min_le_right _ _ }
  have hscale : σs/(2*ν) ≤ s := bit_scale_lower hν hσs
  have hf : (11/5)*Real.exp (-ν)<(δ/16)*s := by
    have hh := (div_lt_iff₀ hσs).mp hforget
    have hlow := mul_le_mul_of_nonneg_left hscale (show 0 ≤ δ/16 by positivity)
    have hlow' : ((δ/16)*σs)/(2*ν) ≤ (δ/16)*s := by
      convert hlow using 1
      ring
    have hmul := (div_le_iff₀ (show 0<2*ν by positivity)).mp hlow'
    by_contra hn
    have hg := mul_le_mul_of_nonneg_left (le_of_not_gt hn)
      (show 0 ≤ 2*ν by positivity)
    nlinarith
  have hb : biasBound n P<(δ/8)*s := by
    change (11/5)*Real.exp (-ν)+2*(4*(n+4)*K+5*χ)+4*χ<_
    dsimp only [N] at hKb
    nlinarith
  have hbp : 0 ≤ biasBound n P := by
    unfold biasBound
    dsimp only [P,p]
    positivity
  have hdraw : drawPrice n K σ₀ σs<δ/4 := by
    apply (min_le_right _ _).trans_lt
    have ha : 0 ≤ Real.exp (-(activityNoiseRoom (n+4))^2/(2*σ₀^2)) :=
      (Real.exp_pos _).le
    dsimp only [N] at hordinary
    nlinarith
  refine ⟨P,σs,hs,rfl,?_,?_⟩
  · exact (min_le_right _ _).trans_lt (hordinary.trans (by linarith))
  · apply (min_le_right _ _).trans_lt
    have hp := gaussian_bias_price hbp hsp
    have hratio : biasBound n P/s<δ/8 := (div_lt_iff₀ hsp).mpr hb
    change 2*biasBound n P/Real.sqrt (2*Real.pi*s^2) ≤ biasBound n P/s at hp
    change drawPrice n K σ₀ σs+
      2*biasBound n P/Real.sqrt (2*Real.pi*s^2)<δ
    linarith

end
end MindFormal.A695LogicPaper.PrivatePaper
