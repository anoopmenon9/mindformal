import MindFormal.Run.A641Practice.ValueBias
import MindFormal.Run.A641Practice.Writers

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open scoped BigOperators
variable {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]

def forecastAt (d : MindDriftData C n T Λ) (s : MindState C n T Λ) (a : T) (b : Fin n) : ℝ :=
  ∑ j, (d.presence (mindTrace s j)/d.τ a-assembledPresenceRate d s j)*mindValue s j b a

def valueAtDelivery (d : MindDriftData C n T Λ) (s : MindState C n T Λ)
    (κ : Fin n → ℝ) (i : C) (b : Fin n) (a : T) : ℝ :=
  d.presence (mindTrace s i)*d.η b*d.response (fun k ↦ κ k-forecastAt d s a k) b

theorem residual_at_delivery (d : MindDriftData C n T Λ) (s : MindState C n T Λ)
    (u : C → ℝ) (a : T) (b : Fin n) :
    assembledResidual d u s a b=d.reward u b-forecastAt d s a b := by
  dsimp only [assembledResidual,forecastAt]
  simp_rw [show ∀ j, (assembledPresenceRate d s j-d.presence (mindTrace s j)/d.τ a)*
    mindValue s j b a = -((d.presence (mindTrace s j)/d.τ a-assembledPresenceRate d s j)*
      mindValue s j b a) by intro j; ring,Finset.sum_neg_distrib]
  ring

theorem actual_value_at_delivery (d : MindDriftData C n T Λ) (s : MindState C n T Λ)
    (u q : C → ℝ) (i : C) (b : Fin n) (a : T) :
    assembledDrift d u q s (.inr (.inr (.inl (i,b,a))))=
      valueAtDelivery d s (d.reward u) i b a := by
  have hr : assembledResidual d u s a=(fun k ↦ d.reward u k-forecastAt d s a k) :=
    funext (residual_at_delivery d s u a)
  dsimp only [assembledDrift,Sum.elim_inr,Sum.elim_inl,valueAtDelivery]
  rw [hr]

/-- AS4.5, for the complete vector response at every actual horizon.
The delivery comparison keeps the full forecast, not just the tested
carrier's own value. No innovation expectation is discarded. -/
theorem conditional_value_swing (d : MindDriftData C n T Λ) (s : MindState C n T Λ)
    (μ z : Fin n → ℝ) (i : C) (b : Fin n) (a : T) :
    (valueAtDelivery d s (μ+z) i b a+valueAtDelivery d s (μ-z) i b a)/2-
      valueAtDelivery d s μ i b a = d.presence (mindTrace s i)*d.η b*
      ((d.response (fun k ↦ μ k+z k-forecastAt d s a k) b+
        d.response (fun k ↦ μ k-z k-forecastAt d s a k) b)/2-
          d.response (fun k ↦ μ k-forecastAt d s a k) b) := by
  dsimp only [valueAtDelivery,Pi.add_apply,Pi.sub_apply]
  ring

omit [Fintype Λ] in
/-- AS4.8's instantaneous comparison retains correction and binding and
all predictor terms. The receiver's direct input is matched; the primary
delivery changes only the residual argument in this conditional read. -/
theorem conditional_relation_swing (d : MindDriftData C n T Λ) (s : MindState C n T Λ)
    (u q : C → ℝ) (i j : C) (μ z : T → Fin n → ℝ) :
    ((fullRelationBracket d u q s i j*d.gain (fun a b ↦ |μ a b+z a b|)+
      fullRelationBracket d u q s i j*d.gain (fun a b ↦ |μ a b-z a b|))/2-
        fullRelationBracket d u q s i j*d.gain (fun a b ↦ |μ a b|))=
      ((d.gain (fun a b ↦ |μ a b+z a b|)+d.gain (fun a b ↦ |μ a b-z a b|))/2-
        d.gain (fun a b ↦ |μ a b|))*fullRelationBracket d u q s i j := by ring

def swingForecast (up down μ d : ℝ) := μ+slopeAsymmetry up down*d
def swingValue (up down μ d τ C : ℝ) := τ/C*swingForecast up down μ d

theorem asymmetry_interval {up down : ℝ} (hu : 0<up) (hd : 0<down) :
    -1<slopeAsymmetry up down ∧ slopeAsymmetry up down<1 := by
  dsimp only [slopeAsymmetry]
  constructor
  · apply (lt_div_iff₀ (add_pos hu hd)).mpr
    linarith
  · apply (div_lt_iff₀ (add_pos hu hd)).mpr
    linarith

theorem swing_forecast_interval {up down μ d : ℝ} (hu : 0<up) (hd : 0<down)
    (hD : 0≤d) (hμ : d≤μ) :
    μ-d ≤ swingForecast up down μ d ∧ swingForecast up down μ d≤μ+d ∧
      0 ≤ swingForecast up down μ d := by
  have hχ := asymmetry_interval hu hd
  have hlo := mul_le_mul_of_nonneg_right hχ.1.le hD
  have hhi := mul_le_mul_of_nonneg_right hχ.2.le hD
  dsimp only [swingForecast]
  constructor
  · linarith
  · constructor <;> linarith

theorem swing_zero_iff {up down μ d F : ℝ} (hu : 0<up) (hd : 0<down)
    (hlo : μ-d≤F) (hhi : F≤μ+d) :
    (twoSlope up down (μ+d-F)+twoSlope up down (μ-d-F))/2=0 ↔
      F=swingForecast up down μ d := by
  have hsum : up+down≠0 := (add_pos hu hd).ne'
  have hpos : twoSlope up down (μ+d-F)=up*(μ+d-F) := by
    simp only [twoSlope,ite_eq_left (by linarith : 0≤μ+d-F)]
  have hneg : twoSlope up down (μ-d-F)=down*(μ-d-F) := by
    unfold twoSlope
    split_ifs with h
    · have hz : μ-d-F=0 := by linarith
      rw [hz]; simp
    · rfl
  rw [hpos,hneg]
  dsimp only [swingForecast,slopeAsymmetry]
  field_simp [hsum]
  constructor <;> intro h <;> nlinarith

theorem swing_value_magnitude {up down μ d τ C : ℝ} (hu : 0<up) (hd : 0<down)
    (hD : 0≤d) (hμ : d≤μ) (hτ : 0<τ) (hC : 0<C) :
    |swingValue up down μ d τ C|-|τ/C*μ|=τ/C*slopeAsymmetry up down*d := by
  have hF := (swing_forecast_interval hu hd hD hμ).2.2
  change |τ/C*swingForecast up down μ d|-|τ/C*μ|=_
  rw [abs_of_nonneg (mul_nonneg (div_pos hτ hC).le hF),
    abs_of_nonneg (mul_nonneg (div_pos hτ hC).le (hD.trans hμ))]
  dsimp only [swingValue,swingForecast]
  ring

/-- Opposite elementwise magnitude biases under the same positive,
equal-mean two-point delivery. These are the explicitly held conditional
mean-write fixed points, not expected magnitudes of a noisy native bank. -/
theorem opposite_swing_values :
    (twoSlope 2 1 (2-swingForecast 2 1 1 1)+twoSlope 2 1 (-swingForecast 2 1 1 1))/2=0 ∧
    (twoSlope 1 2 (2-swingForecast 1 2 1 1)+twoSlope 1 2 (-swingForecast 1 2 1 1))/2=0 ∧
    1 < |swingValue 2 1 1 1 1 1| ∧ |swingValue 1 2 1 1 1 1| < 1 := by
  norm_num [swingValue,swingForecast,slopeAsymmetry,twoSlope]

end
end MindFormal.A641Practice
