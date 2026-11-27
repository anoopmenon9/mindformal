import MindFormal.Tools.A617Settling.ReflectedIncrements
import MindFormal.Tools.A617Settling.ScoreCone
set_option linter.style.header false

/-! A noise cone forces both native scores upward for every bounded-drift
reflected response with that driver, including alternate record responses. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory
open scoped NNReal

theorem reflectedForcing_score_crossing {H : ℝ≥0} {I : Type*} [Fintype I]
    (reflect : I → Bool) (f : ℝ → I → ℝ)
    (hf : IntervalIntegrable f volume 0 H) (s : I → ℝ)
    (w x : C(HorizonTime (H : ℝ), I → ℝ))
    (hx : reflectedForcing H.coe_nonneg reflect f hf s w = x)
    (jx jv jw : I) (hjv : reflect jv = false) (hjw : reflect jw = false)
    {ε K : ℝ} (hε : 0 < ε)
    (hb : ∀ t : HorizonTime (H : ℝ), ‖f t‖ ≤ K)
    (B : I → ℝ≥0 → ℝ) (hw : ∀ t : HorizonTime (H : ℝ), ∀ j,
      w t j = ε * B j ⟨t,t.property.1⟩)
    (τ : ℝ≥0) (hτ : τ < H)
    (hc : ∀ L : ℝ, ∀ δ : ℝ≥0, 0 < δ →
      ∃ d : ℝ≥0, 0 < d ∧ d < δ ∧
        L*(d : ℝ) < ε * (B jx (τ+d)-B jx τ -
          (1/10 : ℝ)*(|B jv (τ+d)-B jv τ|+|B jw (τ+d)-B jw τ|))) :
    ∀ δ : ℝ≥0, 0 < δ → ∃ t : HorizonTime (H : ℝ),
      (τ : ℝ) < t ∧ (t : ℝ) < τ+δ ∧
      ∀ c : Bool,
        score c (x ⟨τ,τ.coe_nonneg,hτ.le⟩ jx)
          (x ⟨τ,τ.coe_nonneg,hτ.le⟩ jv) (x ⟨τ,τ.coe_nonneg,hτ.le⟩ jw) <
        score c (x t jx) (x t jv) (x t jw) := by
  intro δ hδ
  have hd : 0 < min δ (H-τ) := lt_min hδ (tsub_pos_iff_lt.mpr hτ)
  obtain ⟨d,hd0,hdd,hcone⟩ := hc ((6/5 : ℝ)*K) (min δ (H-τ)) hd
  have hdδ : d < δ := hdd.trans_le (min_le_left _ _)
  have hdt : τ+d ≤ H := by
    have hs : (d : ℝ) ≤ ((H-τ : ℝ≥0) : ℝ) :=
      NNReal.coe_le_coe.mpr (hdd.le.trans (min_le_right _ _))
    rw [NNReal.coe_sub hτ.le] at hs
    change (τ+d : ℝ≥0) ≤ H
    apply NNReal.coe_le_coe.mp
    push_cast
    linarith only [hs]
  let a : HorizonTime (H : ℝ) := ⟨τ,τ.coe_nonneg,hτ.le⟩
  let b : HorizonTime (H : ℝ) := ⟨τ+d,(τ+d).coe_nonneg,hdt⟩
  have hab : a ≤ b := show (τ : ℝ) ≤ (τ+d : ℝ≥0) from by
    exact_mod_cast (le_self_add : τ ≤ τ+d)
  have hi j := forcing_coordinate_integral_bound f hb a b hab j
  have hx' := reflectedForcing_increment H.coe_nonneg reflect f hf s w x hx a b hab jx
  have hv := reflectedForcing_unreflected_increment H.coe_nonneg reflect f hf s w x
    hx a b hab jv hjv
  have hw' := reflectedForcing_unreflected_increment H.coe_nonneg reflect f hf s w x
    hx a b hab jw hjw
  have hdif : (b : ℝ)-(a : ℝ) = d := by simp [a,b]
  rw [hdif] at hi
  have hx'' : ε*(B jx (τ+d)-B jx τ)-K*(d : ℝ) ≤ x b jx-x a jx := by
    rw [hw b jx,hw a jx] at hx'
    have hl := (abs_le.mp (hi jx)).1
    change -_ ≤ (∫ r in (a : ℝ)..(b : ℝ), f r) jx at hl
    change (∫ r in (a : ℝ)..(b : ℝ), f r) jx+
      (ε*B jx (τ+d)-ε*B jx τ) ≤ x b jx-x a jx at hx'
    linarith only [hx',hl]
  have hv' : |x b jv-x a jv-ε*(B jv (τ+d)-B jv τ)| ≤ K*(d : ℝ) := by
    rw [hw b jv,hw a jv] at hv
    rw [mul_sub]
    exact hv ▸ hi jv
  have hw'' : |x b jw-x a jw-ε*(B jw (τ+d)-B jw τ)| ≤ K*(d : ℝ) := by
    rw [hw b jw,hw a jw] at hw'
    rw [mul_sub]
    exact hw' ▸ hi jw
  refine ⟨b,?_,?_,fun c ↦ score_increases_of_cone c hε.le hx'' hv' hw'' ?_⟩
  · change (τ : ℝ) < (τ+d : ℝ≥0)
    exact_mod_cast lt_add_of_pos_right τ hd0
  · change (τ+d : ℝ≥0) < (τ : ℝ)+(δ : ℝ)
    have hdc : (d : ℝ) < δ := by exact_mod_cast hdδ
    change (τ : ℝ)+(d : ℝ) < (τ : ℝ)+(δ : ℝ)
    linarith only [hdc]
  · simpa only [mul_assoc] using hcone

end
end MindFormal.A617Settling
