import MindFormal.Run.A640Settings.SmoothRatePair
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640Settings
noncomputable section
open scoped BigOperators
variable {C Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]

/-- MS1.3 at its local smooth common-mode, zero-bank and identity-response
scope. Complete ODEs imply the full surprise and gain tangents and the
second derivative of each complete II relation. The energy identity gives
Q's exact growth threshold. With positive changed credit, gain partial
and structural bracket, its sign is precisely Q's sign, including the
reverse and zero cases. No value, gain or relation writer is frozen. -/
@[clause "19.64" 4]
theorem result_19_64_4_L646 {d : MindDriftData C n Unit Λ} {η' : Fin n → ℝ} {b : Fin n}
    {u q : ℝ → C → ℝ} {hi lo : ℝ → MindState C n Unit Λ}
    (P : SmoothRatePair d η' b u q hi lo) :
    (HasDerivAt (fun t ↦ ∑ j, d.presence (mindTrace (lo t) j)^2)
      (2*∑ j, d.presence (mindTrace (lo 0) j)*assembledPresenceRate d (lo 0) j) 0 ∧
      forecastGrowth d (lo 0)=(1/2:ℝ)*(2*∑ j, d.presence (mindTrace (lo 0) j)*
        assembledPresenceRate d (lo 0) j)-(∑ j, d.presence (mindTrace (lo 0) j)^2)/d.τ ()) ∧
    HasDerivAt (fun t ↦ assembledResidual d (u t) (hi t) () b-assembledResidual d (u t) (lo t) () b)
      ((η' b-d.η b)*d.reward (u 0) b*forecastGrowth d (lo 0)) 0 ∧
    HasDerivAt (fun t ↦ d.gain (fun a k ↦ |assembledResidual d (u t) (hi t) a k|)-
      d.gain (fun a k ↦ |assembledResidual d (u t) (lo t) a k|))
      (P.gain_derivative (elementDirection b)*(η' b-d.η b)*d.reward (u 0) b*forecastGrowth d (lo 0)) 0 ∧
    (∀ i j, HasDerivAt (fun t ↦ deriv (fun s ↦ mindRelation (hi s) i j) t-
      deriv (fun s ↦ mindRelation (lo s) i j) t)
      (A641Practice.fullRelationBracket d (u 0) (q 0) (lo 0) i j*
        (P.gain_derivative (elementDirection b)*(η' b-d.η b)*d.reward (u 0) b*forecastGrowth d (lo 0))) 0) ∧
    (∀ i j, 0 < A641Practice.fullRelationBracket d (u 0) (q 0) (lo 0) i j →
      0 < P.gain_derivative (elementDirection b) → d.η b < η' b →
      let A := A641Practice.fullRelationBracket d (u 0) (q 0) (lo 0) i j*
        P.gain_derivative (elementDirection b)*(η' b-d.η b)*d.reward (u 0) b
      (A*forecastGrowth d (lo 0)<0 ↔ forecastGrowth d (lo 0)<0) ∧
      (0<A*forecastGrowth d (lo 0) ↔ 0<forecastGrowth d (lo 0)) ∧
      (A*forecastGrowth d (lo 0)=0 ↔ forecastGrowth d (lo 0)=0)) := by
  refine ⟨P.energy_identity,P.residual_tangent,P.gain_tangent,P.second_relation_tangent,?_⟩
  intro i j hJ hM hη
  dsimp only
  have hA := mul_pos (mul_pos (mul_pos hJ hM) (sub_pos.mpr hη)) (P.primary_positive b)
  refine ⟨?_,mul_pos_iff_of_pos_left hA,(mul_eq_zero).trans (or_iff_right hA.ne')⟩
  constructor
  · intro h
    by_contra hn
    have hp := mul_nonneg hA.le (le_of_not_gt hn)
    linarith
  · exact mul_neg_of_pos_of_neg hA

end
end MindFormal.A640Settings
