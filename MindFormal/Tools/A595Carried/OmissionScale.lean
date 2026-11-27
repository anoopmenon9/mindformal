import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.OmissionScale
noncomputable section
open Filter Topology

def writePoly (m K d G T : ℝ) : ℝ :=
  m*(2*m*(2*d+6*K)*T+d+9*K*d+24*K^2+4*K*m^2+5*K*G+m^2)
def readPoly (m K d G T : ℝ) : ℝ :=
  d+m*(2*d+6*K)*T+2*K*d+8*K^2+K*m^2+2*K*G+m^2
def gain (R : ℝ) : ℝ := Real.exp (-R)
def horizon (C R : ℝ) : ℝ := 1+4*R+C
def relation (C R : ℝ) : ℝ := 4*gain R*horizon C R
def tail (R : ℝ) : ℝ := (1+4*R)*(gain R)^3
def gap (N R : ℝ) : ℝ := N*(gain R)^2

theorem gain_pos (R : ℝ) : 0 < gain R := Real.exp_pos _

theorem gain_limit : Tendsto gain atTop (𝓝 0) := by
  change Tendsto (fun R : ℝ ↦ Real.exp (-R)) atTop (𝓝 0)
  simpa only [pow_zero,one_mul] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0

theorem relation_limit (C : ℝ) : Tendsto (relation C) atTop (𝓝 0) := by
  have h0 := gain_limit.const_mul (4*(1+C))
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 16
  have h : Tendsto (fun R ↦ (4*(1+C))*gain R+16*(R*gain R)) atTop (𝓝 0) := by
    simpa only [pow_one,mul_zero,zero_add,gain] using h0.add h1
  exact h.congr fun R ↦ by dsimp only [relation,horizon]; ring

theorem tail_ratio_limit : Tendsto (fun R ↦ tail R/gain R) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R ↦ gain R+4*(R*gain R)) atTop (𝓝 0) := by
    simpa only [pow_one,mul_zero,zero_add,gain] using
      gain_limit.add ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 4)
  have h := h1.mul gain_limit
  simp only [mul_zero] at h
  refine h.congr fun R ↦ ?_
  dsimp only [tail]
  field_simp [(gain_pos R).ne']

theorem tail_limit : Tendsto tail atTop (𝓝 0) := by
  have h := tail_ratio_limit.mul gain_limit
  simpa only [zero_mul,div_mul_cancel₀ _ (gain_pos _).ne'] using h

theorem relation_square_ratio_limit (C : ℝ) :
    Tendsto (fun R ↦ (relation C R)^2/gain R) atTop (𝓝 0) := by
  have h0 := gain_limit.const_mul (16*(1+C)^2)
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (128*(1+C))
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul 256
  have h : Tendsto (fun R ↦ 16*(1+C)^2*gain R+
      128*(1+C)*(R*gain R)+256*(R^2*gain R)) atTop (𝓝 0) := by
    simpa only [pow_one,mul_zero,zero_add,gain] using (h0.add h1).add h2
  refine h.congr fun R ↦ ?_
  dsimp only [relation,horizon]
  field_simp [(gain_pos R).ne']
  ring

theorem relation_horizon_limit (C : ℝ) :
    Tendsto (fun R ↦ relation C R*horizon C R) atTop (𝓝 0) := by
  have h0 := gain_limit.const_mul (4*(1+C)^2)
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (32*(1+C))
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul 64
  have h : Tendsto (fun R ↦ 4*(1+C)^2*gain R+
      32*(1+C)*(R*gain R)+64*(R^2*gain R)) atTop (𝓝 0) := by
    simpa only [pow_one,mul_zero,zero_add,gain] using (h0.add h1).add h2
  exact h.congr fun R ↦ by dsimp only [relation,horizon]; ring

theorem read_ratio_limit (N C : ℝ) :
    Tendsto (fun R ↦ readPoly (gain R) (relation C R) (tail R) (gap N R) C/gain R)
      atTop (𝓝 0) := by
  have hm := gain_limit
  have hk := relation_limit C
  have hd := tail_limit
  have hd1 := tail_ratio_limit
  have hk2 := relation_square_ratio_limit C
  have hlin := ((hd.const_mul 2).add (hk.const_mul 6)).const_mul C
  have hkd := (hk.mul hd1).const_mul 2
  have hkm := hk.mul hm
  have hkg := (hk.mul (hm.const_mul N)).const_mul 2
  have h := ((((((hd1.add hlin).add hkd).add (hk2.const_mul 8)).add hkm).add hkg).add hm)
  simp only [mul_zero,add_zero] at h
  refine h.congr fun R ↦ ?_
  dsimp only [readPoly,gap]
  field_simp [(gain_pos R).ne']

theorem write_ratio_limit (N C : ℝ) :
    Tendsto (fun R ↦ writePoly (gain R) (relation C R) (tail R) (gap N R) C/(gain R)^2)
      atTop (𝓝 0) := by
  have hm := gain_limit
  have hk := relation_limit C
  have hd := tail_limit
  have hd1 := tail_ratio_limit
  have hk2 := relation_square_ratio_limit C
  have hlin := ((hd.const_mul 2).add (hk.const_mul 6)).const_mul (2*C)
  have hkd := (hk.mul hd1).const_mul 9
  have hkm := (hk.mul hm).const_mul 4
  have hkg := (hk.mul (hm.const_mul N)).const_mul 5
  have h := ((((((hlin.add hd1).add hkd).add (hk2.const_mul 24)).add hkm).add hkg).add hm)
  simp only [mul_zero,add_zero] at h
  refine h.congr fun R ↦ ?_
  dsimp only [writePoly,gap]
  field_simp [(gain_pos R).ne']

end
end MindFormal.A595Carried.OmissionScale
