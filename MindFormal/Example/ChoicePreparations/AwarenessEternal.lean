import MindFormal.Example.ChoicePreparations.AwarenessExperiment

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Awareness
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The same constant-positive-loading source member on all time,
using the existing admitted constant-noise constructor. -/
def eternal (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) : AdmittedExperiment Ω 2 2 Unit Unit Coord where
  mind := mind ε
  admission := admitted hε
  constant := constant ε
  ground := G
  completed := hG
  world := world ε G
  start := ⟨fun _ ↦ zeroState, measurable_const⟩

private theorem finite_data_eq {H : ℝ} {D D' : PhysicalCouplingData H 2 2 Unit Unit}
    (hd : D.data = D'.data) (hs : D.start = D'.start)
    (hdr : D.driver = D'.driver) (hw : D.world = D'.world)
    (hp : D.pause = D'.pause) (hg : D.guard = D'.guard) (ho : D.score = D'.score) : D = D' := by
  cases D
  cases D'
  cases hd
  cases hs
  cases hdr
  cases hw
  cases hp
  cases hg
  cases ho
  rfl

private theorem world_eq {H : ℝ} {W W' : PhysicalWorld H 2}
    (h : W.read = W'.read) : W = W' := by
  cases W
  cases W'
  cases h
  rfl

set_option maxHeartbeats 1000000 in
-- Both data reductions include the complete native world and noise adapters.
/-- Every finite experiment is the restriction of this same all-time
member. Its driver after its solver horizon is irrelevant to this equality. -/
theorem finite_eternal_eq (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) :
    ∀ᵐ z ∂G.μ,
      ((experiment ε hε G hG H).supportHistory z).toFinite H =
        ((eternal ε hε G hG).data.toPhysicalBrownianData.globalData z).toFinite H := by
  let E := experiment ε hε G hG H
  let D := eternal ε hε G hG
  filter_upwards [E.ownPath_constant (constant ε),
    physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,
    physicalBrownian_good_ae D.data.toPhysicalBrownianData] with z hz hg hg'
  refine finite_data_eq (D := (E.supportHistory z).toFinite H)
    (D' := (D.data.toPhysicalBrownianData.globalData z).toFinite H)
    rfl rfl ?_ ?_ rfl rfl rfl
  · apply ContinuousMap.ext
    intro t
    funext c
    change (E.supportHistory z).driver ⟨t.val,t.property.1⟩ c =
      (D.data.toPhysicalBrownianData.globalData z).driver ⟨t.val,t.property.1⟩ c
    exact (E.own_driver_eq hg _ c).trans
      ((hz ⟨t.val,t.property.1⟩ t.property.2 c).trans
        (admitted_driver_eq D hg' _ c).symm)
  · apply world_eq
    funext t h
    change (if E.own.data.toPhysicalNoiseData.Good z then _ else _) =
      (if D.data.toPhysicalBrownianData.Good z then _ else _)
    simp only [hg,hg',ite_true]
    rfl

/-- The finite own-state histories agree with the uncapped source
member at every time through their deadline. -/
theorem finite_eternal_state (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) :
    ∀ᵐ z ∂G.μ, ∀ t ∈ Icc (0 : ℝ) H,
      ((experiment ε hε G hG H).supportHistory z).state t =
        ((eternal ε hε G hG).data.toPhysicalBrownianData.globalData z).state t := by
  filter_upwards [finite_eternal_eq ε hε G hG H] with z hz t ht
  rw [physicalGlobal_state_eq _ H t ht, physicalGlobal_state_eq _ H t ht, hz]

end
end MindFormal.ChoicePreparations.Awareness
