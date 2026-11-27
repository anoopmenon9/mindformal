import MindFormal.Run.Ground
import MindFormal.Tools.CompanionNativeSupport.SourceRotations
set_option linter.style.header false

namespace MindFormal.CompanionNativeSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory
open DeterministicBrownianShift.Joint
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq

variable {Ω J I : Type*} [MeasurableSpace Ω] [Fintype J]

omit [Fintype J] in
theorem groundBrownian (G : EquationGround Ω J) :
    BrownianFiltration G.μ G.filtration G.brownian :=
  ⟨G.isBrownian,G.adapted,G.joint_independent,G.future_independent⟩

/-- Constant orthonormal source rows give an actual equation ground on
the original measure and completed filtration. -/
def groundOfRows (G : EquationGround Ω J) (r : I → J → ℝ)
    (hr : ∀ i k, ∑ j, r i j * r k j = if i = k then 1 else 0) :
    EquationGround Ω I := by
  letI := G.probability
  let hB : BrownianFiltration G.μ G.filtration G.brownian :=
    ⟨G.isBrownian,G.adapted,G.joint_independent,G.future_independent⟩
  let hW := linearSources_brownian hB r hr
  exact {
    μ := G.μ
    probability := G.probability
    filtration := G.filtration
    brownian := linearSources r G.brownian
    isBrownian := hW.brownian
    adapted := hW.adapted
    joint_independent := hW.joint_independent
    future_independent := hW.future_independent }

theorem groundOfRows_completed (G : EquationGround Ω J) (hG : CompletedEquationGround G)
    (r : I → J → ℝ) (hr : ∀ i k, ∑ j, r i j * r k j = if i = k then 1 else 0) :
    CompletedEquationGround (groundOfRows G r hr) := hG

abbrev CouplingParameter := Icc (-1 : ℝ) 1

def couplingSine (c : CouplingParameter) : ℝ := Real.sqrt (1-c.val^2)

theorem coupling_circle (c : CouplingParameter) : c.val ^ 2 + couplingSine c ^ 2 = 1 := by
  have hh : 0 ≤ 1-c.val^2 := by nlinarith [c.property.1,c.property.2]
  rw [couplingSine,Real.sq_sqrt hh]
  ring

variable {K : Type*} [Fintype K]

/-- Each output source bank has exactly the printed marginal-preserving
coupling. No native path or record is a premise. -/
def coupledGround (G : EquationGround Ω (Bool × K)) (c : CouplingParameter) :
    EquationGround Ω K :=
  groundOfRows G (fun i ↦ rotationRow c.val (couplingSine c) (true,i))
    (fun i k ↦ by simpa using rotation_gram (coupling_circle c) (true,i) (true,k))

theorem coupledGround_completed (G : EquationGround Ω (Bool × K))
    (hG : CompletedEquationGround G) (c : CouplingParameter) :
    CompletedEquationGround (coupledGround G c) := hG

theorem coupledGround_sources (G : EquationGround Ω (Bool × K))
    (c : CouplingParameter) (i : K) (t : ℝ≥0) (ω : Ω) :
    (coupledGround G c).brownian i t ω =
      c.val * G.brownian (true,i) t ω + couplingSine c * G.brownian (false,i) t ω := by
  change (∑ j, rotationRow c.val (couplingSine c) (true,i) j * G.brownian j t ω) = _
  simpa [rotatePaths] using rotation_linear (c := c.val) (s := couplingSine c)
    (fun j ↦ G.brownian j t ω) (true,i)

/-- The whole rotated compact bank, projected to its first marginal, is
the actual coupled ground's continuous original-source realization. -/
theorem coupled_compact_sources (G : EquationGround Ω (Bool × K))
    (c : CouplingParameter) (H : ℝ≥0) :
    (fun ω i ↦ rotateMap H c.val (couplingSine c)
        (sourcePaths (groundBrownian G) H ω) (true,i)) =ᵐ[G.μ]
      sourcePaths (groundBrownian (coupledGround G c)) H := by
  have hb : ∀ᵐ ω ∂G.μ, ∀ j t,
      continuousSource (groundBrownian G) j t ω = G.brownian j t ω :=
    ae_all_iff.mpr fun j ↦ (G.isBrownian j).mk_ae_forall_eq
  have hc : ∀ᵐ ω ∂G.μ, ∀ j t,
      continuousSource (groundBrownian (coupledGround G c)) j t ω =
        (coupledGround G c).brownian j t ω :=
    ae_all_iff.mpr fun j ↦ ((coupledGround G c).isBrownian j).mk_ae_forall_eq
  filter_upwards [hb,hc] with ω hb hc
  funext i
  ext t
  simp [rotateMap,rotatePaths,sourcePaths,BrownianTube.horizonPath,hb,hc,
    coupledGround_sources,smul_eq_mul]

end
end MindFormal.CompanionNativeSupport
