import MindFormal.Run.A641Awareness.PositivePrefix

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness
noncomputable section
open Set Filter Topology
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def fixedTarget (R : PhysicalGlobalData N n T Λ) (u q : Fin N → ℝ) (i : Fin N) (t : ℝ) : ℝ :=
  normalizedTarget R.data.activity.σ R.data.activity.g (assembledInputs R.data u q (R.state t)) i

theorem fixedTarget_continuous (R : PhysicalGlobalData N n T Λ)
    (u q : Fin N → ℝ) (hu : 0 ≤ u) (hq : ∀ i,q i ∈ ({0,1}:Set ℝ)) (i : Fin N) :
    Continuous (fixedTarget R u q i) := by
  let F (t : ℝ) := assembledDrift (extendMindData R.data) u q (R.state t) (.inr (.inl i))
  have hF : Continuous F := (continuous_apply (.inr (.inl i) : CoordinateIndex (Fin N) n T Λ)).comp
    ((assembledDrift_localLipschitz (extendMindData R.data)
      (extendMindData_regular R.data R.regular)).continuous.comp
        (continuous_const.prodMk (continuous_const.prodMk R.state.continuous)))
  have hx : Continuous (fun t ↦ mindActivity (R.state t) i) :=
    (continuous_apply (.inr (.inl i) : CoordinateIndex (Fin N) n T Λ)).comp R.state.continuous
  apply ((hF.div_const R.data.activity.ν).add hx).congr
  intro t
  have he := congrFun (extendMindData_drift_eq R.data u q (R.state t) hu hq
    (fun j ↦ (R.realPath t).property.2 j)) (.inr (.inl i))
  change F t=_ at he
  change F t/R.data.activity.ν+mindActivity (R.state t) i=fixedTarget R u q i t
  rw [he]
  change R.data.activity.ν*(fixedTarget R u q i t-mindActivity (R.state t) i)/R.data.activity.ν+
    mindActivity (R.state t) i=fixedTarget R u q i t
  field_simp [R.data.activity.ν_pos.ne']
  ring

end
end MindFormal.A641Awareness
