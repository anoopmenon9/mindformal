import MindFormal.Example.A617Settling.ResidualChange
import MindFormal.Run.A617Settling.IncrementBounds
import MindFormal.Tools.A617Settling.ScoreCone
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Strict crossings of both actual scores after every finite stopping
time of the original information. This uses the actual full residual
solution, its endogenous bounded-on-compacts drift, and zero-floor regulator. -/
namespace MindFormal.A617Settling.Residual
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

def nativeScore (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (c : Bool) (t : ℝ≥0) (ω : Ω) : ℝ :=
  score c (activity ((native ε hε G complete s a ω).state t))
    (value ((native ε hε G complete s a ω).state t) 0)
    (value ((native ε hε G complete s a ω).state t) 1)

theorem native_score_crosses (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    ∀ᵐ ω ∂G.μ, ∀ δ : ℝ≥0, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ t < δ ∧
      ∀ c : Bool, nativeScore ε hε G complete s a c (τ ω) ω <
        nativeScore ε hε G complete s a c (τ ω + t) ω := by
  let : IsProbabilityMeasure G.μ := G.probability
  let jx : A × UnconfinedLearning.Coord := (a, .inr (.inl 0))
  let jv : A × UnconfinedLearning.Coord := (a, .inr (.inr (.inl (0,0,()))))
  let jw : A × UnconfinedLearning.Coord := (a, .inr (.inr (.inl (0,1,()))))
  have hxv : jx ≠ jv := by simp [jx, jv]
  have hxw : jx ≠ jw := by simp [jx, jw]
  filter_upwards [stopping_cone_dominates (groundBrownian G) jx jv jw hxv hxw hτ,
    native_activity_innovation ε hε G complete s a,
    native_value_innovation ε hε G complete s a 0,
    native_value_innovation ε hε G complete s a 1] with ω hc hix hiv hiw δ hδ
  let R := native ε hε G complete s a ω
  let H := τ ω + δ
  obtain ⟨K, _, hb⟩ := nativeDrift_locally_bounded ε hε G complete s a ω H
  have hb' (u : ℝ≥0) (hu : u ≤ H) :
      ‖assembledDrift R.data (R.input u) (R.pulse u) (R.state u)‖ ≤ K := hb u hu
  obtain ⟨t, ht0, htδ, hcone⟩ := hc ε hε ((6 / 5 : ℝ) * K) δ hδ
  have hst : τ ω ≤ τ ω + t := le_self_add
  have htH : τ ω + t ≤ H := add_le_add le_rfl htδ.le
  have hx := R.activity_increment_bound 0 hb' (τ ω) (τ ω + t) hst htH
  have hv := R.coordinate_increment_bound (.inr (.inr (.inl (0,0,())))) rfl
    hb' (τ ω) (τ ω + t) hst htH
  have hw := R.coordinate_increment_bound (.inr (.inr (.inl (0,1,())))) rfl
    hb' (τ ω) (τ ω + t) hst htH
  change (native ε hε G complete s a ω).driver _ _ -
    (native ε hε G complete s a ω).driver _ _ - _ ≤ _ at hx
  rw [hix, hix, ← mul_sub] at hx
  change |R.state _ _ - R.state _ _ -
    ((native ε hε G complete s a ω).driver _ _ -
      (native ε hε G complete s a ω).driver _ _)| ≤ _ at hv hw
  rw [hiv, hiv, ← mul_sub] at hv
  rw [hiw, hiw, ← mul_sub] at hw
  simp only [NNReal.coe_add, add_sub_cancel_left] at hx hv hw
  refine ⟨t, ht0, htδ, fun c ↦ ?_⟩
  apply score_increases_of_cone c hε.le hx hv hw
  simpa only [BrownianFiltration.futureAt, BrownianFiltration.future,
    jx, jv, jw, mul_assoc] using hcone

end
end MindFormal.A617Settling.Residual
