import MindFormal.Tools.A641Practice.Teaching
import MindFormal.Tools.A641Practice.DoseNoise
import MindFormal.Tools.DampedHistory

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory
open scoped BigOperators

def cueMean {K : ℕ} (v : Fin K → ℝ) : ℝ := (∑ j,v j)/(K:ℝ)

theorem cueMean_const {K : ℕ} (hK : 0<K) (v : ℝ) : cueMean (fun _ : Fin K ↦ v)=v := by
  simp only [cueMean,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem cueMean_add {K : ℕ} (v w : Fin K → ℝ) : cueMean (v+w)=cueMean v+cueMean w := by
  simp only [cueMean,Pi.add_apply,Finset.sum_add_distrib,add_div]

theorem cueMean_sub {K : ℕ} (v w : Fin K → ℝ) : cueMean (v-w)=cueMean v-cueMean w := by
  simp only [cueMean,Pi.sub_apply,Finset.sum_sub_distrib,sub_div]

theorem cueMean_mul {K : ℕ} (a : ℝ) (v : Fin K → ℝ) :
    cueMean (fun j ↦ a*v j)=a*cueMean v := by
  simp only [cueMean,← Finset.mul_sum]
  ring

theorem cueMean_bound {K : ℕ} (hK : 0<K) (v : Fin K → ℝ) {b : ℝ}
    (hv : ∀ j,|v j|≤b) : |cueMean v|≤b := by
  have hk : (0:ℝ)<K := by exact_mod_cast hK
  rw [cueMean,abs_div,abs_of_pos hk,div_le_iff₀ hk]
  calc
    |∑ j,v j| ≤ ∑ j,|v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin K,b := Finset.sum_le_sum (fun j _ ↦ hv j)
    _ = b*(K:ℝ) := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring

theorem cueMean_matrix {K : ℕ} (hK : 0<K) (d binding m₁ m₂ mcap : ℝ) (v : Fin K → ℝ) :
    cueMean (teachingMatrix d binding m₁ m₂ mcap v)=
      teachingAverage K d binding m₁ m₂ mcap*cueMean v := by
  have hk : (K:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hK)
  dsimp only [cueMean,teachingMatrix,teachingAverage,teachingPerp]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

theorem cueMatrix_deviation {K : ℕ} (hK : 0<K) (d binding m₁ m₂ mcap : ℝ)
    (v : Fin K → ℝ) (j : Fin K) :
    teachingMatrix d binding m₁ m₂ mcap v j-
      cueMean (teachingMatrix d binding m₁ m₂ mcap v)=
      teachingPerp d binding m₁ m₂ mcap*(v j-cueMean v) := by
  rw [cueMean_matrix hK]
  have hk : (K:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hK)
  dsimp only [cueMean,teachingMatrix,teachingAverage,teachingPerp]
  field_simp
  ring

def residualIntegral (rate : ℝ) (R : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..t,Real.exp (-rate*(t-s))*R s
def innovationIntegral (rate : ℝ) (ξ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ξ t-∫ s in (0:ℝ)..t,Real.exp (-rate*(t-s))*rate*ξ s

/-- Exact scalar variation in an ordinary integral. The innovation is
continuous, and is never differentiated or treated as finite variation. -/
theorem teaching_scalar_variation {rate H forcing : ℝ} (hr : 0<rate) (hH : 0≤H)
    (x ξ R : ℝ → ℝ) (hx : ContinuousOn x (Icc 0 H))
    (hξ : ContinuousOn ξ (Icc 0 H)) (hξ₀ : ξ 0=0)
    (hR : IntervalIntegrable R volume 0 H)
    (he : ∀ t∈Icc 0 H,x t=x 0+(∫ s in (0:ℝ)..t,forcing-rate*x s+R s)+ξ t) :
    x H-teachingCurve rate forcing (x 0) H=
      residualIntegral rate R H+innovationIntegral rate ξ H := by
  have hξi : IntervalIntegrable ξ volume 0 H := hξ.intervalIntegrable_of_Icc hH
  have hT := (intervalIntegrable_const (c:=forcing)).add hR |>.div_const rate
  have hh := damped_history_from_origin hr hH x ξ (fun s ↦ (forcing+R s)/rate)
    hx hξ hξ₀ hT (by
      intro t ht
      convert he t ht using 1
      congr 2
      apply intervalIntegral.integral_congr
      intro s _
      field_simp
      ring)
  have hk : Continuous (fun s : ℝ ↦ Real.exp (-rate*(H-s))) := by fun_prop
  have hRk := hR.continuousOn_mul hk.continuousOn
  have hNk := hξi.continuousOn_mul hk.continuousOn
  have hsplit : (∫ s in (0:ℝ)..H,Real.exp (-rate*(H-s))*((forcing+R s)/rate-ξ s))=
      forcing/rate*(∫ s in (0:ℝ)..H,Real.exp (-rate*(H-s)))+
        (1/rate)*(∫ s in (0:ℝ)..H,Real.exp (-rate*(H-s))*R s)-
          ∫ s in (0:ℝ)..H,Real.exp (-rate*(H-s))*ξ s := by
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hk.intervalIntegrable _ _).const_mul _) (hRk.const_mul _),
      ← intervalIntegral.integral_sub
        (((hk.intervalIntegrable _ _).const_mul _).add (hRk.const_mul _)) hNk]
    apply intervalIntegral.integral_congr
    intro s _
    ring
  rw [expConv_eq,hsplit] at hh
  have hm := expKernel_integral hr H
  change rate*(∫ s in (0:ℝ)..H,Real.exp (-rate*(H-s)))=1-Real.exp (-rate*H) at hm
  dsimp only [teachingCurve,residualIntegral,innovationIntegral]
  rw [show (∫ s in (0:ℝ)..H,Real.exp (-rate*(H-s))*rate*ξ s)=
      rate*(∫ s in (0:ℝ)..H,Real.exp (-rate*(H-s))*ξ s) by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    ring]
  field_simp [hr.ne'] at hh
  simp only [neg_mul] at hh hm
  field_simp [hr.ne']
  linear_combination rate*hh+forcing*hm

theorem residualIntegral_bound {rate H ε : ℝ} (hr : 0<rate) (hH : 0≤H)
    (R : ℝ → ℝ) (hR : IntervalIntegrable R volume 0 H)
    (hb : ∀ s∈Icc 0 H,|R s|≤ε) :
    |residualIntegral rate R H|≤ε/rate*(1-Real.exp (-rate*H)) := by
  have hk : Continuous (fun s : ℝ ↦ Real.exp (-rate*(H-s))) := by fun_prop
  calc
    _ ≤ ∫ s in (0:ℝ)..H,|Real.exp (-rate*(H-s))*R s| :=
      intervalIntegral.abs_integral_le_integral_abs hH
    _ ≤ ∫ s in (0:ℝ)..H,Real.exp (-rate*(H-s))*ε := by
      apply intervalIntegral.integral_mono_on hH (hR.continuousOn_mul hk.continuousOn).abs
        ((hk.intervalIntegrable _ _).mul_const ε)
      intro s hs
      rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hb s hs) (Real.exp_pos _).le
    _ = _ := by
      rw [intervalIntegral.integral_mul_const]
      have hm := expKernel_integral hr H
      change rate*(∫ s in (0:ℝ)..H,Real.exp (-rate*(H-s)))=1-Real.exp (-rate*H) at hm
      have he : (∫ s in (0:ℝ)..H,Real.exp (-rate*(H-s)))=
          (1-Real.exp (-rate*H))/rate := by
        exact (eq_div_iff hr.ne').mpr (by simpa only [mul_comm] using hm)
      rw [he]
      ring

theorem innovationIntegral_bound {rate H b : ℝ} (hr : 0<rate) (hH : 0≤H)
    (ξ : ℝ → ℝ) (hξ : Continuous ξ) (hb : ∀ s∈Icc 0 H,|ξ s|≤b) :
    |innovationIntegral rate ξ H|≤2*b := by
  have hh := dose_noise_bound hH (intervalIntegrable_const (c:=rate)) hξ
    (fun _ _ ↦ hr.le) hb
  simpa only [innovationIntegral,doseKernel,intervalIntegral.integral_const,sub_zero,
    smul_eq_mul,show ∀ s : ℝ,-(H*rate)+s*rate= -rate*(H-s) by intro s;ring] using hh

end
end MindFormal.A641Practice
