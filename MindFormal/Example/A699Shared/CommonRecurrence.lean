import MindFormal.Example.A699Shared.CommonDriver
import MindFormal.Tools.A699Shared.IntervalUpcross
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.CommonNoise
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Takes the primitive common-noise family and a completed original Brownian
ground. Its actual continuing activity visits every fixed level arbitrarily
late, almost surely. Both relation writers, value learning, traces and native
clocks continue throughout. No success event, fixed target, bounded state,
restart kernel, or independence of the entering state is a hypothesis.
The consumer obtains a finite first qualification by choosing the level to
dominate its output requirement. -/
theorem ae_activity_upcross (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (i : Fin 2) (α : ℝ) :
    ∀ᵐ ω ∂G.μ, ∀ m : ℕ, ∃ t : ℝ≥0, (m : ℝ≥0) ≤ t ∧
      α < mindActivity ((global P G hG ω).state t) i := by
  have hf := ae_frequently_unit_increment (brownian_law P G hG)
    (brownian_measurable P G hG) (brownian_continuous P G hG)
    (α * (1 + P.activity.ν) / P.G)
  filter_upwards [hf, ae_fields P G hG, ae_brownian_original P G hG]
    with ω hf hw hb m
  obtain ⟨k, hmk, hk⟩ := frequently_atTop.mp hf m
  let H : ℝ≥0 := k + 1
  let R := global P G hG ω
  let D := R.toFinite H
  let a : HorizonTime (H : ℝ) := ⟨k, by positivity, by simp [H]⟩
  let b : HorizonTime (H : ℝ) := ⟨H, H.coe_nonneg, le_rfl⟩
  let w := pathCoordinate D.driver (.inr (.inl i))
  let x := pathCoordinate (D.response D.coupledHistory) (.inr (.inl i))
  have hdriver (t : HorizonTime (H : ℝ)) :
      w t = P.G * brownian P G hG ⟨t, t.property.1⟩ ω := by
    change R.driver ⟨t, t.property.1⟩ (.inr (.inl i)) = _
    rw [hw.1, loading_formula, hb]
    rfl
  have hab : a ≤ b := a.property.2
  have hi : α * (1 + P.activity.ν * ((b : ℝ) - a)) < w b - w a := by
    rw [hdriver, hdriver]
    have hk' := (div_lt_iff₀ P.G_pos).mp hk
    have ha : (⟨a, a.property.1⟩ : ℝ≥0) = k := by ext; rfl
    have hb' : (⟨b, b.property.1⟩ : ℝ≥0) = k + 1 := by ext; rfl
    rw [ha, hb']
    have hlen : (b : ℝ) - a = 1 := by simp [a, b, H]
    rw [hlen, mul_one]
    nlinarith
  obtain ⟨t, ht, hhit⟩ := upcross_between H.coe_nonneg
    ⟨P.activity.ν, P.activity.ν_pos.le⟩ α x w (D.scalarTarget D.coupledHistory i)
    (physical_scalar_dynamics D D.coupledHistory i) a b hab
    (fun s _ ↦ by change 0 ≤ max _ (0 : ℝ); exact le_max_right _ _) hi
  refine ⟨⟨t, t.property.1⟩, ?_, ?_⟩
  · have hmk' : (m : ℝ) ≤ k := by exact_mod_cast hmk
    exact hmk'.trans ht.1
  · have he := congrArg (fun z ↦ mindActivity z i)
      ((physicalGlobal_state_eq R H t t.property).trans
        (Set.IccExtend_val H.coe_nonneg _ t))
    exact he ▸ hhit

end
end MindFormal.A699Shared.CommonNoise
