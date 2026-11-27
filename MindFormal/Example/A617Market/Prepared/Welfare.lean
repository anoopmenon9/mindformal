import MindFormal.Example.A617Market.Prepared.Native
import MindFormal.Example.A617Market.Acquired.Welfare

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market.Prepared
noncomputable section
open Set MeasureTheory ReceiptTiming
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} {hε : 0 < ε}
  {G : EquationGround Ω Source} {hG : CompletedEquationGround G} {ω : Ω}

/-- Every other represented good uses the same alternative coefficient;
the margin therefore covers the entire unit-good menu. -/
theorem ControlTube.all_good_margin (T : ControlTube hε 0 G hG ω)
    (hε1 : ε ≤ 1/1000000000000) {N : ℕ} (i j : Fin N) (hj : j≠i) :
    (68/100:ℝ) < Acquired.weight (controlState hε 0 G hG ω 10) i i-
      Acquired.weight (controlState hε 0 G hG ω 10) i j := by
  rw [Acquired.weight_gap _ _ _ hj]
  exact T.prepared_approval hε1

theorem ControlTube.endpoint_regular (T : ControlTube hε 0 G hG ω)
    (hε1 : ε ≤ 1/1000000000000) {N : ℕ} (i : Fin N) :
    let w := Acquired.weight (controlState hε 0 G hG ω 10) i
    (∀ j,0 < w j) ∧ wholeBudgetMaximum w (fun _ ↦ 1) i ∧
    Continuous (linearJudgment w) ∧
    (∀ c,Convex ℝ {z | z ∈ nonnegativeBundles ∧ c ≤ linearJudgment w z}) ∧
    MarketComparisonMath.LocallyNonsatiated (linearOrder w) nonnegativeBundles := by
  let s := controlState hε 0 G hG ω 10
  have hb0 := abs_le.mp (T.value (t:=10) (by norm_num) b 0)
  have hb1 := abs_le.mp (T.value (t:=10) (by norm_num) b 1)
  have hr0 : mindValue (reference (controlReward 0) 10) b 0 ()=1 := by
    norm_num [reference,ReceiptTiming.heldState,referenceState,mindValue,a,b]
  have hr1 : mindValue (reference (controlReward 0) 10) b 1 ()=0 := by
    norm_num [reference,ReceiptTiming.heldState,referenceState,mindValue,a,b]
  rw [hr0] at hb0
  rw [hr1] at hb1
  have herr := (prepared_error_small hε1).1
  have he : 0 ≤ valueError ε noiseRadius := by
    dsimp only [valueError,presenceError,noiseRadius]
    positivity
  have hother : 0 < mindValue s b 0 ()-mindValue s b 1 () := by
    dsimp only [s]
    linarith
  have happ := T.prepared_approval hε1
  have hown : 0 < mindValue s a 0 ()-mindValue s a 1 () := by
    dsimp only [Acquired.approval] at happ
    dsimp only [s]
    linarith
  have hpos (j : Fin N) : 0 < Acquired.weight s i j := by
    dsimp only [Acquired.weight]
    split_ifs <;> assumption
  have hdom (j : Fin N) : Acquired.weight s i j ≤ Acquired.weight s i i := by
    by_cases hj : j=i
    · rw [hj]
    have hg := T.all_good_margin hε1 i j hj
    change Acquired.weight s i j ≤ Acquired.weight s i i
    linarith
  exact ⟨hpos,equal_price_support _ i (hpos i).le hdom,
    linearJudgment_continuous _,linearJudgment_convex _,
    linearJudgment_nonsatiated _ i (hpos i)⟩

def equalPrices {N : ℕ} (hN : 0 < N) : MarketComparisonMath.ResourcePrices (Fin N) where
  quote _ := 1
  nonnegative _ := by norm_num
  nonzero := ⟨⟨0,hN⟩,by norm_num⟩

/-- An actual competitive certificate on all nonnegative real bundles.
The owned allocation clears every good with equality. -/
theorem endpoint_certificate {N : ℕ} (hN : 2 ≤ N)
    (G : EquationGround Ω (Fin N × Source)) (hG : CompletedEquationGround G)
    (hε1 : ε ≤ 1/1000000000000)
    (T : ∀ i : Fin N,ControlTube hε 0 (personGround G i) hG ω) :
    MarketComparisonMath.PriceCertificate (fun _ : Fin N ↦ nonnegativeBundles)
      (fun i ↦ unitBundle i) (equalPrices (by omega : 0 < N))
      (fun i ↦ linearOrder (Acquired.weight (controlState hε 0 (personGround G i) hG ω 10) i))
      (permutationAllocation (Equiv.refl (Fin N))) := by
  apply MarketComparisonMath.textbook_price_certificate
  · intro i
    have hh := ((T i).endpoint_regular hε1 i).2.1
    refine ⟨?_,le_rfl,?_⟩
    · intro j
      dsimp [permutationAllocation,unitBundle]
      split_ifs <;> norm_num
    · intro z hz hb
      change linearJudgment _ z ≤ linearJudgment _ (unitBundle i)
      rw [linearJudgment_unit]
      apply hh z hz
      simpa [MarketComparisonMath.resourceCost,equalPrices,linearJudgment,unitBundle] using hb
  · intro i
    exact ((T i).endpoint_regular hε1 i).2.2.2.2

theorem entering_cycle {N : ℕ} (hN : 2 ≤ N) :
    (∀ i : Fin N,Acquired.weight initial.val i (finRotate N i)-
      Acquired.weight initial.val i i=1/5) ∧
    (∀ g : Fin N,(∑ i,unitBundle (finRotate N i) g)=∑ i,unitBundle i g) ∧
    (∀ i : Fin N,(linearOrder (Acquired.weight initial.val i)).strict
      (unitBundle (finRotate N i)) (unitBundle i)) := by
  have hg (i : Fin N) : Acquired.weight initial.val i (finRotate N i)-
      Acquired.weight initial.val i i=1/5 := by
    simp only [Acquired.weight,cycle_has_no_fixed hN i,ite_false,ite_true]
    norm_num [initial,ReceiptTiming.heldState,
      referenceState,mindValue,a,b,mainStart]
  have hp := cycle_pareto (fun i : Fin N ↦ Acquired.weight initial.val i) (finRotate N)
    (fun i ↦ by linarith [hg i])
  exact ⟨hg,hp⟩

end
end MindFormal.A617Market.Prepared
