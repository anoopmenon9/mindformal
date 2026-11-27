import MindFormal.Example.A595Carried.RecallNative
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory PageFamily Recall
open scoped NNReal

/-- 12.29.1. P: a completed finite original Brownian ground for three
contents, two unequal value rates, one trace and horizon. H: ground and
admission data only; no favorable history, target bound or hit event is
assumed. C: the explicitly admitted small-gain witness has one instance,
causal stream rule and pair of native clocks, with the two complete entering
states differing only at W10=4 versus zero. The target starts inactive in
both; its high/low awareness probabilities are at least 1-7.5e-8 and at most
7.5e-8. Both runs actually focus and act at zero; the strictly subsequent
received stream is derived from those own records. Full II, vector III,
surprise gain, D4, value-sensitive D/Y/O and every independent positive
innovation are retained. The gain's small positive scale and primitive
coefficients are part of this existential witness, not a domain restriction
on the general recall event. W/v have no regulator; only activity has its
minimal zero-floor push. Supplied proof steps: none. -/
@[clause "12.29" 1]
theorem result_12_29_1_L598 {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord 3)) (hB : CompletedEquationGround B) :
    InstanceAdmission (mind parameters) ∧
    (experiment B hB true).mind=(experiment B hB false).mind ∧
    initial true (.inl (1,0))=4 ∧ initial false (.inl (1,0))=0 ∧
    (∀ c : Coord 3,c≠.inl (1,0) → initial true c=initial false c) ∧
    (mind parameters).η 0=1 ∧ (mind parameters).η 1=2 ∧
    (mind parameters).gain 0<(mind parameters).gain (fun _ _ ↦ 1) ∧
    (∀ z : InstanceArguments 3 2 Unit Unit,
      (∀ i,0<(mind parameters).amplitude z (.inr (.inl i)) (.inr (.inl i))) ∧
      (∀ i j,0<(mind parameters).amplitude z (.inl (i,j)) (.inl (i,j))) ∧
      (∀ i b t,0<(mind parameters).amplitude z (.inr (.inr (.inl (i,b,t))))
        (.inr (.inr (.inl (i,b,t)))))) ∧
    (1-(7.5e-8:ℝ)≤B.μ.real (recallEvent B hB true) ∧
      B.μ.real (recallEvent B hB false)≤(7.5e-8:ℝ)) ∧
    (∀ high : Bool,∀ ω,
      ((experiment B hB high).supportHistory ω).state 0=initial high ∧
      (∀ c,((((experiment B hB high).supportHistory ω).native horizon c).search 0).event=
        some (0,2)) ∧
      (∀ t ∈ Icc (0:ℝ) horizon,
        ((experiment B hB high).supportHistory ω).pulse t=heldMode (some 2))) ∧
    (∀ high : Bool,∀ᵐ ω ∂B.μ,∀ t ∈ Ioc (0:ℝ) horizon,
      ((experiment B hB high).supportHistory ω).input t=![1,0,1]) ∧
    (∀ high : Bool,∀ᵐ ω ∂B.μ,∀ t≤horizon,∀ c : Coord 3,
      ((experiment B hB high).supportHistory ω).driver t c=
        ∑ j,matrix parameters.s c j*B.brownian j t ω) := by
  obtain ⟨hw,hz,he⟩ := one_entering_relation
  refine ⟨admission parameters,rfl,hw,hz,he,parameters_rates.1,parameters_rates.2,
    gain_nonconstant parameters.m_pos,noise_positive parameters,recall_probabilities B hB,
    ?_,returned_input B hB,original_drivers B hB⟩
  intro high ω
  exact ⟨initial_state B hB high ω,
    initial_events B hB high ω horizon horizon.coe_nonneg,
    fun _ ht ↦ native_focus B hB high ω ht⟩

end
end MindFormal.A595Carried
