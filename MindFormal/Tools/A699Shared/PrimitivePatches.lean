import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.WithTopology
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set Filter Topology

/-- Real integration constants with the discrete topology. This fiber
records a choice of local primitive, rather than a new geometric coordinate. -/
abbrev IntegrationConstant := WithTopology ℝ ⊥

instance : DiscreteTopology IntegrationConstant := by
  change DiscreteTopology (WithTopology ℝ ⊥)
  infer_instance

/-- Local real primitives whose differences are locally constant on
overlaps. The calculus construction proves these fields from a closed
one-form; no global potential or path independence is a field here. -/
structure PrimitivePatches (B : Type*) [TopologicalSpace B] where
  domain : B → Set B
  open_domain : ∀ i, IsOpen (domain i)
  center_mem : ∀ i, i ∈ domain i
  potential : B → B → ℝ
  transition_const : ∀ i j x, x ∈ domain i ∩ domain j →
    ∀ᶠ y in 𝓝 x, potential i y - potential j y = potential i x - potential j x

variable {B : Type*} [TopologicalSpace B] (P : PrimitivePatches B)

/-- The covering of all local integration constants. Coordinate changes
come from the actual differences of the supplied local primitives. -/
def PrimitivePatches.cover : FiberBundleCore B B IntegrationConstant where
  baseSet := P.domain
  isOpen_baseSet := P.open_domain
  indexAt := id
  mem_baseSet_at := P.center_mem
  coordChange := fun i j x c ↦ WithTopology.toTopology ⊥
    (WithTopology.ofTopology c + (P.potential i x - P.potential j x))
  coordChange_self := by
    intro i x hx c
    simp
  continuousOn_coordChange := by
    intro i j p hp
    have hd := (continuous_fst.continuousAt : ContinuousAt
      (Prod.fst : B × IntegrationConstant → B) p).eventually
        (P.transition_const i j p.1 hp.1)
    have hc : ∀ᶠ q : B × IntegrationConstant in 𝓝 p, q.2 = p.2 := by
      have h := continuous_snd.continuousAt.eventually
        ((isOpen_discrete ({p.2} : Set IntegrationConstant)).mem_nhds
          (show p.2 ∈ ({p.2} : Set IntegrationConstant) from rfl))
      exact h
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.congr_of_eventuallyEq
      (continuousAt_const (y := WithTopology.toTopology ⊥
        (WithTopology.ofTopology p.2 + (P.potential i p.1 - P.potential j p.1))))
    filter_upwards [hd, hc] with q hq hqc
    simp only [hq, hqc]
  coordChange_comp := by
    intro i j k x hx c
    apply (WithTopology.equiv ℝ ⊥).injective
    change (WithTopology.ofTopology c + (P.potential i x - P.potential j x)) +
      (P.potential j x - P.potential k x) =
      WithTopology.ofTopology c + (P.potential i x - P.potential k x)
    ring

/-- A locally exact one-form has a single global primitive on a simply
connected, locally path connected space. The proof constructs the covering
of local integration constants and lifts the identity. It does not replace
the domain by a convex or star-shaped subset. The conclusion is expressed
as equality up to a locally constant difference, so calculus consumers can
use it for both classical and weak local primitives. -/
theorem PrimitivePatches.global_primitive [SimplyConnectedSpace B]
    [LocallyPathConnectedSpace B] :
    ∃ F : B → ℝ, ∀ i x, x ∈ P.domain i →
      ∀ᶠ y in 𝓝 x, F y - P.potential i y = F x - P.potential i x := by
  let Z := P.cover
  have hcover : IsCoveringMap Z.proj := FiberBundle.isCoveringMap
  let x₀ : B := Classical.choice (inferInstance : Nonempty B)
  let e₀ : Z.TotalSpace := ⟨x₀, WithTopology.toTopology ⊥ 0⟩
  obtain ⟨s, hs, _⟩ := hcover.existsUnique_continuousMap_lifts
    (ContinuousMap.id B) x₀ e₀ rfl
  have hproj (x : B) : (s x).proj = x := congrFun hs.2 x
  let F : B → ℝ := fun x ↦ P.potential x x + WithTopology.ofTopology (s x).2
  refine ⟨F, ?_⟩
  intro i x hx
  have hmem : s x ∈ (Z.localTriv i).source := by
    change (s x).proj ∈ P.domain i
    rwa [hproj]
  have hc : ContinuousAt (fun y ↦ (Z.localTriv i (s y)).2) x :=
    ((Z.localTriv i).continuousOn.continuousAt
      ((Z.localTriv i).open_source.mem_nhds hmem)).snd.comp s.continuous.continuousAt
  have he : ∀ᶠ y in 𝓝 x, (Z.localTriv i (s y)).2 = (Z.localTriv i (s x)).2 := by
    exact hc.eventually
      ((isOpen_discrete ({(Z.localTriv i (s x)).2} : Set IntegrationConstant)).mem_nhds rfl)
  filter_upwards [he] with y hy
  have hreal := congrArg WithTopology.ofTopology hy
  simp only [FiberBundleCore.localTriv_apply] at hreal
  change WithTopology.ofTopology (s y).2 +
      (P.potential (s y).proj (s y).proj - P.potential i (s y).proj) =
    WithTopology.ofTopology (s x).2 +
      (P.potential (s x).proj (s x).proj - P.potential i (s x).proj) at hreal
  rw [hproj y, hproj x] at hreal
  dsimp only [F]
  linarith

end
end MindFormal.A699Shared
