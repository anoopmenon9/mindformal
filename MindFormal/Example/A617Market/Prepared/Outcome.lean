import MindFormal.Example.A617Market.Prepared.Controls

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market.Prepared
noncomputable section
open Set MeasureTheory ReceiptTiming
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {ε : ℝ}

def record (hε : 0 < ε) (c : Control) (G : EquationGround Ω Source)
    (hG : CompletedEquationGround G) (ω : Ω) :=
  (((controlExperiment hε c G hG).supportHistory ω).toFinite 11).coupledHistory

/-- The same constructed population, full original innovation event,
entire unit-good menu and whole continuous bundle economy. -/
structure PopulationOutcome (hN : 2 ≤ N) (hε : 0 < ε)
    (G : EquationGround Ω (Fin N × Source)) (hG : CompletedEquationGround G) (ω : Ω) : Prop where
  controls : ∀ i c,ControlTube hε c (personGround G i) hG ω
  margin : ∀ i j : Fin N,j≠i → (68/100:ℝ) <
    Acquired.weight (controlState hε 0 (personGround G i) hG ω 10) i i-
      Acquired.weight (controlState hε 0 (personGround G i) hG ω 10) i j
  entering : ∀ i : Fin N,Acquired.weight initial.val i (finRotate N i)-
    Acquired.weight initial.val i i=1/5
  cycle_feasible : ∀ g : Fin N,(∑ i,unitBundle (finRotate N i) g)=∑ i,unitBundle i g
  entering_strict : ∀ i : Fin N,(linearOrder (Acquired.weight initial.val i)).strict
    (unitBundle (finRotate N i)) (unitBundle i)
  first_use : ∀ i,((record hε 0 (personGround G i) hG ω false).val.val 0)=(0,Sum.inl a)
  retention : ∀ i,((record hε 0 (personGround G i) hG ω false).val.val 1)=(10,Sum.inl a)
  returned : ∀ i t,10 < t → actualInput ε (controlReward 0)
    (Acquired.inputPast (record hε 0 (personGround G i) hG ω false).val t) 2=ε/2
  focus : ∀ i,∀ k ≤ 10,
    ((((controlExperiment hε 0 (personGround G i) hG).supportHistory ω).native 11 true).search
      k).event=some ((k:ℝ),a)
  regular : ∀ i : Fin N,
    let w := Acquired.weight (controlState hε 0 (personGround G i) hG ω 10) i
    (∀ j,0 < w j) ∧ wholeBudgetMaximum w (fun _ ↦ 1) i ∧
    Continuous (linearJudgment w) ∧
    (∀ c,Convex ℝ {z | z ∈ nonnegativeBundles ∧ c ≤ linearJudgment w z}) ∧
    MarketComparisonMath.LocallyNonsatiated (linearOrder w) nonnegativeBundles
  certificate : MarketComparisonMath.PriceCertificate (fun _ : Fin N ↦ nonnegativeBundles)
    (fun i ↦ unitBundle i) (equalPrices (by omega : 0 < N))
    (fun i ↦ linearOrder (Acquired.weight (controlState hε 0 (personGround G i) hG ω 10) i))
    (permutationAllocation (Equiv.refl (Fin N)))

theorem population_outcome (hN : 2 ≤ N) (hε : 0 < ε)
    (hε1 : ε ≤ 1/1000000000000)
    (G : EquationGround Ω (Fin N × Source)) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω,MeasurableSet good ∧
      1-56*N*Real.exp (-(noiseRadius^2/(20*ε^2))) ≤ G.μ.real good ∧
      ∀ ω ∈ good,PopulationOutcome hN hε G hG ω := by
  obtain ⟨good,hm,hp,ht⟩ := population_controls hε hε1 G hG
  refine ⟨good,hm,hp,fun ω hω ↦ ?_⟩
  exact ⟨ht ω hω,fun i j hj ↦ (ht ω hω i 0).all_good_margin hε1 i j hj,
    (entering_cycle hN).1,(entering_cycle hN).2.1,(entering_cycle hN).2.2,
    fun i ↦ first_slot hε (controlReward_bounds 0).1
      ((controlReward_bounds 0).2.trans (by norm_num : (4/5:ℝ) ≤ 1)) (personGround G i) hG ω,
    fun i ↦ (ht ω hω i 0).retention hε1,
    fun i t htime ↦ (ht ω hω i 0).retention_received hε1 htime,
    fun i k hk ↦ ((ht ω hω i 0).focus_prefix hε1 k hk).2,
    fun i ↦ (ht ω hω i 0).endpoint_regular hε1 i,
    endpoint_certificate hN G hG hε1 (fun i ↦ ht ω hω i 0)⟩

theorem population_choose (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (G : EquationGround Ω (Fin N × Source)) (hG : CompletedEquationGround G) :
    ∃ ε : ℝ,∃ hε : 0 < ε,ε ≤ 1/1000000000000 ∧
      ∃ good : Set Ω,MeasurableSet good ∧ 1-ζ ≤ G.μ.real good ∧
        ∀ ω ∈ good,PopulationOutcome hN hε G hG ω := by
  obtain ⟨ε,hε,hcap,hbill⟩ := population_choose_noise hN (b:=noiseRadius)
    (by norm_num : (0:ℝ) < 10) (by norm_num [noiseRadius]) hζ hζ1
    (by norm_num : (0:ℝ) < 1/1000000000000)
  obtain ⟨good,hm,hp,ht⟩ := population_outcome hN hε hcap G hG
  refine ⟨ε,hε,hcap,good,hm,?_,ht⟩
  norm_num only [show (2:ℝ)*10=20 from by norm_num] at hbill
  linarith

end
end MindFormal.A617Market.Prepared
