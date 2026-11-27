import MindFormal.Example.ReceptionExtension.OldField
import MindFormal.Run.SupportRecords
import MindFormal.Run.RestartedExcursion

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceptionExtension
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]

/-- A permitted protocol is retained verbatim as reception changes.
The sensed and primary sets are the complete two-content set in every member. -/
def worldAt (γ ε h : ℝ) (G : EquationGround Ω Coord)
    (W : ConstructedWorld (mind 0 ε h) G) : ConstructedWorld (mind γ ε h) G :=
  ⟨W.world,W.causal,W.nonnegative,W.off_sensed⟩

/-- The original own-noise experiment, with an arbitrary common physical
preparation and permitted strictly causal input. The fixed numerical solver
box is removed by the existing own-run construction. -/
def experiment (γ ε h : ℝ) (hγ : 0 ≤ γ) (hε : 0 < ε) (hh : 0 < h)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (W : ConstructedWorld (mind 0 ε h) G) (X : EquationStart G 2 2 Unit Unit)
    (hX : MemLp (fun ω ↦ (X.state ω).val) 2 G.μ) (H : ℝ≥0) :
    StateExperiment Ω 2 2 Unit Unit Coord where
  mind := mind γ ε h
  admission := admitted hγ hε hh
  ground := G
  completed := hG
  world := worldAt γ ε h G W
  start := X
  start_sq := hX
  horizon := H
  radius := 3
  radius_pos := by norm_num
  inputBound := 3
  allow := fun _ _ ↦ 1
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ ε+1
  bound_pos := fun _ ↦ by linarith
  amp_bound := by
    intro c z hz hs hu
    change (∑ j,(ε*(data.loading c j:ℝ))^2) ≤ (ε+1)^2
    rcases c with c | (c | (c | c)) <;>
      simp [data,apply_ite,ite_pow] <;> nlinarith

/-- The independent ten nontrace innovations remain exactly those of
G for every extension strength, with zero D4 loading. -/
theorem own_innovations (γ ε h : ℝ) (hγ : 0 ≤ γ) (hε : 0 < ε) (hh : 0 < h)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (W : ConstructedWorld (mind 0 ε h) G) (X : EquationStart G 2 2 Unit Unit)
    (hX : MemLp (fun ω ↦ (X.state ω).val) 2 G.μ) (H : ℝ≥0) :
    ∀ᵐ ω ∂G.μ, ∀ t ≤ H, ∀ c,
      (experiment γ ε h hγ hε hh G hG W X hX H).ownPath t ω c=
        match c with
        | .inr (.inr (.inr _)) => 0
        | _ => ε*G.brownian c t ω := by
  filter_upwards [(experiment γ ε h hγ hε hh G hG W X hX H).ownPath_constant
    (constant γ ε h)] with ω hω t ht c
  rw [hω t ht]
  rcases c with c | (c | (c | c)) <;>
    simp [loadedSum,constant,data,experiment,apply_ite,ite_mul]

end
end MindFormal.ReceptionExtension
