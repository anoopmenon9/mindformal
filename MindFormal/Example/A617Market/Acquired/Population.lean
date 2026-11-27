import MindFormal.Example.A617Market.Acquired.Focus

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.A617Market.Acquired
noncomputable section
open Set MeasureTheory MindFormal.ReceiptTiming
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- The economic and behavioral conclusions concern the very same acquired
native run, without a bank reset, new response draw or noise substitution. -/
structure PersonOutcome (F : ReceiptFamily) (G : EquationGround Ω Source)
    (hG : CompletedEquationGround G) (ω : Ω) (i : Fin N) : Prop where
  tube : NativeArmTube F .steady G hG ω
  entry_positive : ∀ j,0 < weight (((F.E .steady G hG).supportHistory ω).state F.A.P.S) i j
  entry_maximum : wholeBudgetMaximum
    (weight (((F.E .steady G hG).supportHistory ω).state F.A.P.S) i) (fun _ ↦ 1) i
  entry_continuous : Continuous
    (linearJudgment (weight (((F.E .steady G hG).supportHistory ω).state F.A.P.S) i))
  entry_convex : ∀ c,Convex ℝ {z | z ∈ nonnegativeBundles ∧
    c ≤ linearJudgment (weight (((F.E .steady G hG).supportHistory ω).state F.A.P.S) i) z}
  entry_nonsatiated : MarketComparisonMath.LocallyNonsatiated
    (linearOrder (weight (((F.E .steady G hG).supportHistory ω).state F.A.P.S) i))
      nonnegativeBundles
  endpoint_positive : ∀ j,0 < weight
    (((F.E .steady G hG).supportHistory ω).state (F.A.P.S+10)) i j
  cyclic_gain : (53/100:ℝ) <
    weight (((F.E .steady G hG).supportHistory ω).state (F.A.P.S+10)) i (finRotate N i)-
      weight (((F.E .steady G hG).supportHistory ω).state (F.A.P.S+10)) i i
  native_advantage : (13/100:ℝ) <
    nativeO (((F.E .steady G hG).supportHistory ω).state (F.A.P.S+10)) b-
      nativeO (((F.E .steady G hG).supportHistory ω).state (F.A.P.S+10)) a
  native_request : ((F.D .steady G hG ω).coupledHistory false).val.val (F.A.P.index+1)=
    (F.A.P.S+10,Sum.inl b)
  returned : ∀ t : ℝ,F.A.P.S+10 < t → t < F.A.P.S+10+1/2 →
    t < F.A.P.H ∧
      receivedInput F.A.P .steady F.ε F.γ
        (inputPast ((F.D .steady G hG ω).coupledHistory false).val t) b=1+F.ε^2 ∧
      receivedInput F.A.P .steady F.ε F.γ
        (inputPast ((F.D .steady G hG ω).coupledHistory false).val t) 2=F.ε/4
  acquired_focus :
    (∃ k t,t ∈ Icc (2:ℝ) 3 ∧
      ((((F.E .steady G hG).supportHistory ω).native F.A.P.H true).search k).event=some (t,b)) ∧
    (∃ k t,t ∈ Icc (F.A.P.Hb+F.A.P.Hw+2) (F.A.P.Hb+F.A.P.Hw+3) ∧
      ((((F.E .steady G hG).supportHistory ω).native F.A.P.H true).search k).event=some (t,a))

theorem NativeArmTube.person_outcome {F : ReceiptFamily} {G : EquationGround Ω Source}
    {hG : CompletedEquationGround G} {ω : Ω} (T : NativeArmTube F .steady G hG ω)
    (hN : 2 ≤ N) (i : Fin N) : PersonOutcome F G hG ω i := by
  obtain ⟨hp,hm,hc,hv,hn⟩ := T.entry_equilibrium i
  exact ⟨T,hp,hm,hc,hv,hn,T.endpoint_weights_positive i,T.endpoint_cycle hN i,
    T.cyclic_gain.2,T.endpoint_event,fun _ ht ht' ↦ T.endpoint_received ht ht',T.preparation_focus⟩

/-- One common original-noise event certifies acquisition, whole-budget
entry equilibrium, every cyclic comparison and every actual reassignment
request. Correlation between people is allowed. -/
theorem population_outcome (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (G : EquationGround Ω (Fin N × Source)) (hG : CompletedEquationGround G) :
    ∃ F : ReceiptFamily,
      56*N*Real.exp (-(F.bStar^2/(2*F.A.P.H*F.ε^2))) ≤ ζ ∧
      ∃ good : Set Ω,MeasurableSet good ∧
        1-56*N*Real.exp (-(F.bStar^2/(2*F.A.P.H*F.ε^2))) ≤ G.μ.real good ∧
        1-ζ ≤ G.μ.real good ∧
        (∀ ω ∈ good,∀ i : Fin N,PersonOutcome F (personGround G i) hG ω i) ∧
        (∀ g : Fin N,(∑ i,unitBundle (finRotate N i) g)=∑ i,unitBundle i g) := by
  obtain ⟨F,hbill,good,hmg,hprice,hprob,hgood⟩ := joint_acquired_tube hN hζ hζ1 G hG
  exact ⟨F,hbill,good,hmg,hprice,hprob,
    fun ω hω i ↦ (hgood ω hω i .steady).person_outcome hN i,population_cycle_feasible⟩

end
end MindFormal.A617Market.Acquired
