import MindFormal.Run.A605Feature.Dynamics
import MindFormal.Tools.GroupsWorld.InitialRowAgreement
set_option linter.style.header false
set_option linter.unusedFintypeInType false
set_option backward.isDefEq.respectTransparency false

/-! The bracket after localization removal is the square of the literal
native loading difference on every original source, including cross terms. -/
namespace MindFormal.A605Feature
noncomputable section
attribute [local instance] Classical.propDecidable
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators Topology
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω A J I : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype I]
  [Fintype J] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : History (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))
  (a b : A) (left : I → Fin (N a)) (right : I → Fin (N b))

def nativeLoadingDifference (t : ℝ≥0) (ω : Ω) (i : I) (j : J) : ℝ :=
  (E.observed.member a).amplitude
    (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
    (.inr (.inl (left i))) j -
  (E.observed.member b).amplitude
    (E.observed.path b t ω, E.observed.input t ω b, E.observed.rawMode t ω b)
    (.inr (.inl (right i))) j

def nativeBracket (H : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i, ∫ s in Ioc 0 H, ∑ j, (nativeLoadingDifference E a b left right s ω i j)^2 ∂timeMeasure

private theorem localRow_ae (k : ℕ) {H : ℝ≥0} (hH : H ≤ k) (R : ℝ≥0) (i : I) :
    let X := horizonDifference E a b left right k H
    ∀ᵐ z ∂predMeasure ℱ μ H, ∀ j,
      stateLocalizedRow H X (horizonDifference_adapted E a b left right k H)
        (horizonDifference_continuous E a b left right k H) R
        (horizonRows E a b left right k hH i) j z =
      if z.2 ∈ stateInitialBall X R ∧ (z.1 : WithTop ℝ≥0) ≤ exitTime X R z.2
      then (horizonRows E a b left right k hH i) j z else 0 := by
  dsimp only
  let X := horizonDifference E a b left right k H
  let f := horizonRows E a b left right k hH i
  let hτ := isStoppingTime_exitTime (horizonDifference_adapted E a b left right k H)
    (horizonDifference_continuous E a b left right k H) R
  filter_upwards [initialRow_ae H (stateInitialBall X R)
    (measurableSet_stateInitialBall (horizonDifference_adapted E a b left right k H) R)
    (restrictRow H (stopSet (exitTime X R)) (measurableSet_stopSet hτ) f),
    ae_all_iff.mpr fun j ↦ coeFn_indicatorCLM
      (stopSet (exitTime X R)) (measurableSet_stopSet hτ) (f j)] with z hi hr j
  change initialRow H _ _ _ j z = _
  rw [hi j]
  change _ = if z.2 ∈ stateInitialBall X R ∧ (z.1 : WithTop ℝ≥0) ≤ exitTime X R z.2
    then f j z else 0
  by_cases hω : z.2 ∈ stateInitialBall X R
  · rw [indicator_of_mem hω]
    change restrictPred _ _ (f j) z = _
    rw [hr j]
    simp [stopSet, Set.indicator_apply, hω]
  · simp only [indicator_of_notMem hω, hω, false_and, ite_false]

/-- The local row agrees, on a native prefix before the actual state exit,
with the original amplitude difference. No independence is introduced. -/
theorem native_loading (k : ℕ) {H : ℝ≥0} (hH : H ≤ k) (R : ℝ≥0) :
    let X := horizonDifference E a b left right k H
    ∀ᵐ ω ∂μ, H ≤ (E.equations.window k).time ω →
      ω ∈ stateInitialBall X R → (H : WithTop ℝ≥0) < exitTime X R ω →
      ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 H), ∀ i j,
        stateLocalizedRow H X (horizonDifference_adapted E a b left right k H)
          (horizonDifference_continuous E a b left right k H) R
          (horizonRows E a b left right k hH i) j (s,ω) =
        nativeLoadingDifference E a b left right s ω i j := by
  dsimp only
  have hlocal := ae_all_iff.mpr fun i ↦ localRow_ae E a b left right k hH R i
  have hhorizon : ∀ᵐ z ∂predMeasure ℱ μ H, ∀ i j,
      horizonRows E a b left right k hH i j z =
        (E.equations.window k).rows a (.inr (.inl (left i))) j z -
          (E.equations.window k).rows b (.inr (.inl (right i))) j z := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    have hs := ae_mono (predMeasure_mono (ℱ := ℱ) (μ := μ) hH)
      (Lp.coeFn_sub ((E.equations.window k).rows a (.inr (.inl (left i))) j)
        ((E.equations.window k).rows b (.inr (.inl (right i))) j))
    filter_upwards [horizonRestrict_ae hH (differenceRow E a b left right k i j), hs]
      with z hh hs
    change horizonRestrict hH (differenceRow E a b left right k i j) z = _
    rw [hh]
    exact hs
  have hprod := ae_of_ae_trim ℱ.predictable_le_prod (hlocal.and hhorizon)
  have hsections := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod)
  filter_upwards [hsections, (E.equations.window k).rows_native] with ω hsec hn hwin hball hexit
  filter_upwards [hsec, ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hH) hn,
    ae_restrict_mem measurableSet_Ioc] with s hs hn hst i j
  have hstop : (s : WithTop ℝ≥0) ≤
      exitTime (horizonDifference E a b left right k H) R ω :=
    (WithTop.coe_le_coe.mpr hst.2).trans hexit.le
  dsimp only [Prod.swap] at hs
  rw [hs.1 i j, ite_eq_left ⟨hball,hstop⟩, hs.2 i j,
    hn a _ j, hn b _ j]
  simp only [ite_eq_left (hst.2.trans hwin)]
  rfl

/-- True difference quadratic variation on the native horizon, rather
than the sum of two marginal variances with its covariance omitted. -/
theorem native_bracket (k : ℕ) {H : ℝ≥0} (hH : H ≤ k) (R : ℝ≥0) :
    let X := horizonDifference E a b left right k H
    ∀ᵐ ω ∂μ, H ≤ (E.equations.window k).time ω →
      ω ∈ stateInitialBall X R → (H : WithTop ℝ≥0) < exitTime X R ω →
      (∑ i, rowCovPath
        (stateLocalizedRow H X (horizonDifference_adapted E a b left right k H)
          (horizonDifference_continuous E a b left right k H) R
          (horizonRows E a b left right k hH i))
        (stateLocalizedRow H X (horizonDifference_adapted E a b left right k H)
          (horizonDifference_continuous E a b left right k H) R
          (horizonRows E a b left right k hH i)) H ω) = nativeBracket E a b left right H ω := by
  dsimp only
  filter_upwards [native_loading E a b left right k hH R] with ω hl hw hb he
  unfold nativeBracket
  apply Finset.sum_congr rfl
  intro i _
  change (∫ s in Ioc 0 (min H H), ∑' j, _ ∂timeMeasure) = _
  rw [min_self]
  apply integral_congr_ae
  filter_upwards [hl hw hb he] with s hs
  simp only [hs i, tsum_fintype, sq]

theorem nativeBracket_nonneg (H : ℝ≥0) (ω : Ω) : 0 ≤ nativeBracket E a b left right H ω := by
  apply Finset.sum_nonneg
  intro i _
  exact integral_nonneg fun s ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _

end
end MindFormal.A605Feature
