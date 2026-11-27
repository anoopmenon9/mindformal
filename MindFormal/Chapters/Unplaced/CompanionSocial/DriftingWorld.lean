import MindTag
import MindFormal.Run.CompanionSocial.Stationarity

set_option linter.style.header false

namespace MindFormal.CompanionSocial
noncomputable section
open Set MeasureTheory ProbabilityTheory HiddenMinds DriftingWorld

/-- 19.6.4: an actual admitted mind with its full reflected equations,
positive activity/W/value innovations and both native clocks is placed in
a zero-input causal world carrying z↦z+1 on ℕ at unit intervals. Its
actual joint snapshot laws on the ORIGINAL admitted ground differ at
successive times, as do the laws for EVERY independent entering counter
probability. Any homogeneous complete-state kernel respecting that
world update has no invariant probability, since an invariant would give
an impossible invariant counter marginal. The assertion assumes neither
uniform minorization nor a supplied successful native event; it concerns
the absence of the displayed equilibrium premises. -/
@[clause "19.6" 4]
theorem result_19_6_4 {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) :
    ∃ E : AdmittedExperiment Ω 1 2 Unit Unit Unit,
      E = experiment 0 G hG (PortProtocol.zero G) ∧
      (data 0 G hG (PortProtocol.zero G)).toPhysicalBrownianData.EvaluatedCompleteRun ∧
      (∀ z i, (mind 0).amplitude z (.inr (.inl i)) () = 1) ∧
      (∀ z i j, (mind 0).amplitude z (.inl (i, j)) () = 1) ∧
      (∀ z i b t, (mind 0).amplitude z (.inr (.inr (.inl (i, b, t)))) () = 1) ∧
      (∀ n : ℕ, G.μ.map (originalSnapshot G hG n) ≠
        G.μ.map (originalSnapshot G hG (n + 1))) ∧
      (∀ η : Measure ℕ, ∀ [IsProbabilityMeasure η], ∀ n : ℕ,
        (G.μ.prod η).map (snapshot G hG n) ≠
          (G.μ.prod η).map (snapshot G hG (n + 1))) ∧
      ∀ κ : Kernel JointSnapshot JointSnapshot,
        (∀ x, (κ x).map Prod.snd = Measure.dirac (Nat.succ x.2)) →
        ¬ ∃ π : Measure JointSnapshot, IsProbabilityMeasure π ∧ κ ∘ₘ π = π := by
  let : IsProbabilityMeasure G.μ := G.probability
  refine ⟨experiment 0 G hG (PortProtocol.zero G), rfl,
    complete 0 G hG (PortProtocol.zero G), ?_, ?_, ?_,
    native_original_laws_differ G hG, ?_, native_kernel_no_invariant⟩
  · simpa only [Nat.cast_zero, zero_add] using (innovation_bill 0).1
  · simpa only [Nat.cast_zero, zero_add] using (innovation_bill 0).2.1
  · simpa only [Nat.cast_zero, zero_add] using (innovation_bill 0).2.2.1
  · intro η _ n
    exact native_joint_laws_differ G hG (G.μ.prod η) n

end
end MindFormal.CompanionSocial
