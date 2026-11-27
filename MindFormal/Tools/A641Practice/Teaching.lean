import MindFormal.Tools.A641Practice.QueryEntry

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set Filter
open scoped Topology BigOperators

def teachingPerp (d binding m₁ m₂ mcap : ℝ) := d*(m₁-m₂)+binding*mcap
def teachingAverage (K : ℕ) (d binding m₁ m₂ mcap : ℝ) :=
  d*(m₁+((K:ℝ)-1)*m₂)+binding*mcap
def teachingMatrix {K : ℕ} (d binding m₁ m₂ mcap : ℝ) (v : Fin K → ℝ) (j : Fin K) :=
  teachingPerp d binding m₁ m₂ mcap*v j+d*m₂*∑ k, v k
def teachingCurve (rate forcing start t : ℝ) :=
  forcing/rate+(start-forcing/rate)*Real.exp (-rate*t)

theorem teaching_constant_vector (K : ℕ) (d binding m₁ m₂ mcap w : ℝ) (j : Fin K) :
    teachingMatrix d binding m₁ m₂ mcap (fun _ ↦ w) j=
      teachingAverage K d binding m₁ m₂ mcap*w := by
  simp only [teachingMatrix,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  dsimp only [teachingPerp,teachingAverage]
  ring

theorem teaching_rates {K : ℕ} {d binding m₁ m₂ mcap : ℝ}
    (hK : 0 < K) (hd : 0 ≤ d) (hb : 0 < binding) (h₂ : 0 ≤ m₂)
    (h₁₂ : m₂ ≤ m₁) (hc : 0 < mcap) :
    0 < teachingPerp d binding m₁ m₂ mcap ∧
    0 < teachingAverage K d binding m₁ m₂ mcap := by
  have hp : 0 < teachingPerp d binding m₁ m₂ mcap := by
    dsimp only [teachingPerp]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hd (sub_nonneg.mpr h₁₂)) (mul_pos hb hc)
  refine ⟨hp,?_⟩
  have he : teachingAverage K d binding m₁ m₂ mcap=
      teachingPerp d binding m₁ m₂ mcap+d*m₂*K := by
    dsimp only [teachingAverage,teachingPerp]; ring
  rw [he]
  exact add_pos_of_pos_of_nonneg hp (by positivity)

theorem teaching_curve_derivative {rate : ℝ} (hr : rate≠0) (forcing start t : ℝ) :
    HasDerivAt (teachingCurve rate forcing start)
      (forcing-rate*teachingCurve rate forcing start t) t := by
  convert ((((hasDerivAt_id t).const_mul (-rate)).exp).const_mul
    (start-forcing/rate)).const_add (forcing/rate) using 1
  · ext s; rfl
  · dsimp only [teachingCurve,id_eq]
    field_simp
    ring

/-- Cross-cue prediction is retained. Equal initial links are proved
to remain equal from the full matrix equation, before solving the
constant-vector mode. No equality of the subsequent links is assumed. -/
theorem teaching_trajectory {K : ℕ} {d binding m₁ m₂ mcap b w₀ : ℝ}
    (hK : 0 < K) (hd : 0 ≤ d) (hb : 0 < binding) (h₂ : 0 ≤ m₂)
    (h₁₂ : m₂ ≤ m₁) (hc : 0 < mcap)
    (W : ℝ → Fin K → ℝ) (hstart : ∀ j, W 0 j=w₀)
    (hW : ∀ t, 0 ≤ t → ∀ j, HasDerivWithinAt (fun s ↦ W s j)
      (b*mcap-teachingMatrix d binding m₁ m₂ mcap (W t) j) (Ici 0) t) :
    (∀ t, 0 ≤ t → ∀ j, W t j=
      teachingCurve (teachingAverage K d binding m₁ m₂ mcap) (b*mcap) w₀ t) ∧
    (∀ j, Tendsto (fun t ↦ W t j) atTop
      (𝓝 (b*mcap/teachingAverage K d binding m₁ m₂ mcap))) := by
  have hr := teaching_rates hK hd hb h₂ h₁₂ hc
  let r := teachingPerp d binding m₁ m₂ mcap
  let a := teachingAverage K d binding m₁ m₂ mcap
  have hr0 : r≠0 := hr.1.ne'
  have ha0 : a≠0 := hr.2.ne'
  have hpair (j k : Fin K) (t : ℝ) (ht : 0 ≤ t) : W t j=W t k := by
    apply same_target_activity
      (fun s ↦ (b*mcap-d*m₂*∑ l, W s l)/r) (fun s ↦ W s j) (fun s ↦ W s k) r
      (by rw [hstart,hstart]) _ _ t ht
    · intro s hs
      convert hW s hs j using 1
      dsimp only [teachingMatrix]
      change r*((b*mcap-d*m₂*∑ l, W s l)/r-W s j)=b*mcap-(r*W s j+d*m₂*∑ l, W s l)
      field_simp [hr0]
      ring
    · intro s hs
      convert hW s hs k using 1
      dsimp only [teachingMatrix]
      change r*((b*mcap-d*m₂*∑ l, W s l)/r-W s k)=b*mcap-(r*W s k+d*m₂*∑ l, W s l)
      field_simp [hr0]
      ring
  have heq (t : ℝ) (ht : 0 ≤ t) (j : Fin K) :
      W t j=teachingCurve a (b*mcap) w₀ t := by
    apply same_target_activity (fun _ ↦ b*mcap/a) (fun s ↦ W s j)
      (teachingCurve a (b*mcap) w₀) a
      (by simp only [teachingCurve,mul_zero,Real.exp_zero,mul_one]; rw [hstart]; ring) _ _ t ht
    · intro s hs
      have hm : W s=(fun _ ↦ W s j) := funext (fun k ↦ hpair k j s hs)
      have hh := hW s hs j
      rw [hm,teaching_constant_vector] at hh
      convert hh using 1
      change a*(b*mcap/a-W s j)=b*mcap-a*W s j
      field_simp [ha0]
    · intro s _
      convert (teaching_curve_derivative ha0 (b*mcap) w₀ s).hasDerivWithinAt using 1
      field_simp
  refine ⟨heq,fun j ↦ ?_⟩
  have hex : Tendsto (fun t : ℝ ↦ Real.exp (-a*t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr.2))
  have hlim := (hex.const_mul (w₀-b*mcap/a)).const_add (b*mcap/a)
  simp only [mul_zero,add_zero] at hlim
  exact hlim.congr' (eventually_atTop.2 ⟨0,fun t ht ↦ (heq t ht j).symm⟩)

end
end MindFormal.A641Practice
