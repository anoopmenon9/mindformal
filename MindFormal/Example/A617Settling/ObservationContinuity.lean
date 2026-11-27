import MindFormal.Example.A617Settling.CodePrefix
import MindFormal.Example.A617Settling.CurrentJoint
import MindFormal.Tools.A617Settling.ExponentialObservation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! An independent continuous observation misses all native event times.
The original process is observed without resetting any coordinate. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

theorem native_state_converge_exp (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : ℕ → A595Continuing.GroupState A) (s₀ : A595Continuing.GroupState A)
    (hs : Tendsto s atTop (𝓝 s₀)) :
    ∀ᵐ ω ∂G.μ, ∀ᵐ t ∂expMeasure 1,
      Tendsto (fun n ↦ Residual.fullState ε hε G complete (s n) t.toNNReal ω) atTop
        (𝓝 (Residual.fullState ε hε G complete s₀ t.toNNReal ω)) := by
  filter_upwards [native_state_converge_on_prefix ε hε G complete s₀] with ω hw
  have hav : ∀ᵐ t ∂volume, ∀ (H : ℕ) (c : A × Bool) (k : Fin (H+1)),
      segmentCodes ε hε G complete H s₀ (residualSources G ω) (H+1) c k ≠ t := by
    apply ae_all_iff.mpr
    intro H
    apply ae_all_iff.mpr
    intro c
    apply ae_all_iff.mpr
    intro k
    exact (volume.ae_ne _).mono (fun _ ht ↦ ht.symm)
  apply unitExp_ae_of_positive
  filter_upwards [ae_restrict_of_ae hav, ae_restrict_mem measurableSet_Ioi] with t ht hp
  obtain ⟨H, hH⟩ := exists_nat_gt (t.toNNReal : ℝ)
  apply hw H t.toNNReal hH _ s hs
  intro c k
  rw [Real.coe_toNNReal t hp.le]
  exact ht H c k

theorem native_state_converge_exp_product (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : ℕ → A595Continuing.GroupState A) (s₀ : A595Continuing.GroupState A)
    (hs : Tendsto s atTop (𝓝 s₀)) :
    ∀ᵐ p ∂G.μ.prod (expMeasure 1),
      Tendsto (fun n ↦ Residual.fullState ε hε G complete (s n) p.2.toNNReal p.1) atTop
        (𝓝 (Residual.fullState ε hε G complete s₀ p.2.toNNReal p.1)) := by
  let : IsProbabilityMeasure G.μ := G.probability
  have hm (r : A595Continuing.GroupState A) :
      Measurable (fun p : Ω × ℝ ↦ Residual.fullState ε hε G complete r p.2.toNNReal p.1) :=
    (Residual.fullState_joint ε hε G complete r).comp
      ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_tendsto_fun (fun n ↦ hm (s n)) (hm s₀))).mpr
    (native_state_converge_exp ε hε G complete s s₀ hs)

end
end MindFormal.A617Settling
