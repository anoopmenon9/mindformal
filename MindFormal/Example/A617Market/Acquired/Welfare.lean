import MindFormal.Example.A617Market.Acquired.NativeEndpoint
import MindFormal.Tools.A617Market.Regular

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.A617Market.Acquired
noncomputable section
open Set MeasureTheory MindFormal.ReceiptTiming
attribute [local instance] Classical.decEq Classical.propDecidable

def weight {N : ℕ} (s : MindState Content 2 Unit Unit) (i j : Fin N) : ℝ :=
  if j=i then mindValue s a 0 ()-mindValue s a 1 ()
  else mindValue s b 0 ()-mindValue s b 1 ()

theorem weight_gap {N : ℕ} (s : MindState Content 2 Unit Unit) (i j : Fin N) (hj : j≠i) :
    weight s i i-weight s i j=approval s := by simp [weight,hj,approval]

theorem weight_error {N : ℕ} (s r : MindState Content 2 Unit Unit) (i j : Fin N) :
    |weight s i j-weight r i j| ≤ 2*‖s-r‖ := by
  have h (c : Content) :
      |(mindValue s c 0 ()-mindValue s c 1 ())-
        (mindValue r c 0 ()-mindValue r c 1 ())| ≤ 2*‖s-r‖ := by
    have hp := abs_le.mp (coordinate_error s r (.inr (.inr (.inl (c,0,())))))
    have hn := abs_le.mp (coordinate_error s r (.inr (.inr (.inl (c,1,())))))
    apply abs_le.mpr
    dsimp [mindValue] at *
    constructor <;> linarith
  dsimp [weight]
  split_ifs <;> exact h _

variable {Ω : Type*} [MeasurableSpace Ω]
variable {F : ReceiptFamily} {arm : Arm} {G : EquationGround Ω Source}
  {hG : CompletedEquationGround G} {ω : Ω}

theorem NativeArmTube.entering_bound (T : NativeArmTube F arm G hG ω) :
    ‖((F.E arm G hG).supportHistory ω).state F.A.P.S-enteringState‖ < 2*F.e := by
  calc
    _ ≤ ‖((F.E arm G hG).supportHistory ω).state F.A.P.S-
        preparationState F.A.P.Hb F.A.P.Hw F.A.v F.A.P.S‖+
        ‖preparationState F.A.P.Hb F.A.P.Hw F.A.v F.A.P.S-enteringState‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le
        (((F.E arm G hG).supportHistory ω).state F.A.P.S-
          preparationState F.A.P.Hb F.A.P.Hw F.A.v F.A.P.S)
        (preparationState F.A.P.Hb F.A.P.Hw F.A.v F.A.P.S-enteringState)
    _ < F.e+F.e := add_lt_add (T.preparation _ ⟨F.A.P.S_positive.le,le_rfl⟩) F.A.endpoint
    _ = _ := by ring

/-- Actual acquired weights, on the entire quantity-linear bundle domain. -/
theorem NativeArmTube.entry_equilibrium (T : NativeArmTube F arm G hG ω)
    {N : ℕ} (i : Fin N) :
    (∀ j,0 < weight (((F.E arm G hG).supportHistory ω).state F.A.P.S) i j) ∧
    wholeBudgetMaximum (weight (((F.E arm G hG).supportHistory ω).state F.A.P.S) i)
      (fun _ ↦ 1) i ∧
    Continuous (linearJudgment (weight (((F.E arm G hG).supportHistory ω).state F.A.P.S) i)) ∧
    (∀ c,Convex ℝ {z | z ∈ nonnegativeBundles ∧
      c ≤ linearJudgment (weight (((F.E arm G hG).supportHistory ω).state F.A.P.S) i) z}) ∧
    MarketComparisonMath.LocallyNonsatiated
      (linearOrder (weight (((F.E arm G hG).supportHistory ω).state F.A.P.S) i))
        nonnegativeBundles := by
  let s := ((F.E arm G hG).supportHistory ω).state F.A.P.S
  have hc := T.entering_bound
  have he := F.e_small
  have hw (j : Fin N) := abs_le.mp (weight_error s enteringState i j)
  have href (j : Fin N) : weight enteringState i j=if j=i then 2 else 1 := by
    simp [weight,enteringState,referenceState,mindValue,a,b]
  have hpos (j : Fin N) : 0 < weight s i j := by
    have h := hw j
    rw [href] at h
    split_ifs at h <;> linarith
  have hdom (j : Fin N) : weight s i j ≤ weight s i i := by
    by_cases hj : j=i
    · rw [hj]
    have hi := hw i
    have hh := hw j
    rw [href,ite_eq_left rfl] at hi
    rw [href,ite_eq_right hj] at hh
    linarith
  exact ⟨hpos,equal_price_support _ i (hpos i).le hdom,
    linearJudgment_continuous _,linearJudgment_convex _,linearJudgment_nonsatiated _ i (hpos i)⟩

theorem NativeArmTube.endpoint_weights_positive (T : NativeArmTube F arm G hG ω)
    {N : ℕ} (i j : Fin N) :
    0 < weight (((F.E arm G hG).supportHistory ω).state (F.A.P.S+10)) i j := by
  let s := ((F.E arm G hG).supportHistory ω).state (F.A.P.S+10)
  let r := ReceiptTiming.heldState (F.reference arm).v 10
  have hc := T.main 10 (by norm_num)
  have hw := abs_le.mp (weight_error s r i j)
  have ha := acquired_reference_bounds
  have href : weight r i j=if j=i then 1+acquiredReferenceApproval else 1 := by
    dsimp [weight,r]
    split_ifs
    · have he := (F.reference arm).endpoint
      norm_num [ReceiptTiming.heldState,referenceState,mindValue,a,b] at he ⊢
      linarith
    · norm_num [ReceiptTiming.heldState,referenceState,mindValue,a,b]
  rw [href] at hw
  split_ifs at hw <;> linarith

theorem NativeArmTube.endpoint_cycle (T : NativeArmTube F arm G hG ω)
    {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    (53/100:ℝ) <
      weight (((F.E arm G hG).supportHistory ω).state (F.A.P.S+10)) i (finRotate N i)-
        weight (((F.E arm G hG).supportHistory ω).state (F.A.P.S+10)) i i := by
  rw [← neg_sub,weight_gap _ _ _ (cycle_has_no_fixed hN i)]
  exact T.cyclic_gain.1

/-- All individual native requests implement one resource-conserving
permutation of durable units; no goods are created by the comparison. -/
theorem population_cycle_feasible {N : ℕ} :
    ∀ g : Fin N,(∑ i,unitBundle (finRotate N i) g)=∑ i,unitBundle i g := by
  intro g
  exact Equiv.sum_comp (finRotate N) (fun i ↦ unitBundle i g)

end
end MindFormal.A617Market.Acquired
