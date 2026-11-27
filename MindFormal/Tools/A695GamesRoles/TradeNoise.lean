import MindFormal.Tools.A695GamesRoles.StoppedHoldings
import MindFormal.Tools.A695GamesRoles.RightGrid

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology GroupsWorld ItoFiltration
open MathFin.QuadraticVariationL2 MathFin.ItoIntegralBrownian
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ}

def afterStop (τ : Ω → WithTop ℝ≥0) (Z : Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if τ ω < (t : WithTop ℝ≥0) then Z ω else 0

/-- The coefficient is known when the trade occurs. The past selected
coefficient is required, rather than an allocation selected at the end. -/
def KnownAtStop (τ : Ω → WithTop ℝ≥0) (Z : Ω → ℝ) : Prop :=
  ∀ t : ℝ≥0, Measurable[ℱ t] ({ω | τ ω ≤ (t : WithTop ℝ≥0)}.indicator Z)

omit mΩ in
theorem afterStop_left (τ : Ω → WithTop ℝ≥0) (Z : Ω → ℝ) (ω : Ω) (t : ℝ≥0) :
    ContinuousWithinAt (fun s ↦ afterStop τ Z s ω) (Iic t) t := by
  have h := continuousWithinAt_Iio_iff_Iic.mp
    (continuousWithinAt_indicator_coe_le (τ ω) (Z ω) t)
  have he : (fun s ↦ afterStop τ Z s ω) =
      fun s ↦ Z ω-{s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω}.indicator (fun _ ↦ Z ω) s := by
    funext s
    simp only [afterStop,indicator_apply,mem_ofPred_eq]
    split_ifs <;> simp_all only [not_lt,not_le,sub_self,sub_zero]
    order
  rw [he]
  exact continuousWithinAt_const.sub h

theorem afterStop_predictable {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {Z : Ω → ℝ} (known : KnownAtStop (ℱ := ℱ) τ Z) :
    IsStronglyPredictable ℱ (afterStop τ Z) := by
  refine StronglyAdapted.isStronglyPredictable_of_leftContinuous (fun t ↦ ?_)
    (fun ω t ↦ (afterStop_left τ Z ω t).mono Iio_subset_Iic_self)
  have hm := (known t).indicator (hτ.measurableSet_lt t)
  convert hm.stronglyMeasurable using 1
  funext ω
  by_cases h : τ ω < (t : WithTop ℝ≥0)
  · simp only [afterStop,indicator_apply,mem_ofPred_eq,ite_eq_left h,ite_eq_left h.le]
  · simp only [afterStop,indicator_apply,mem_ofPred_eq,ite_eq_right h]

omit mΩ in
theorem afterStop_bound {τ : Ω → WithTop ℝ≥0} {Z : Ω → ℝ} {C : ℝ}
    (hC : ∀ ω, |Z ω| ≤ C) : ∀ t ω, |afterStop τ Z t ω| ≤ C := by
  intro t ω
  by_cases h : τ ω < (t : WithTop ℝ≥0)
  · simpa only [afterStop,ite_eq_left h] using hC ω
  · simpa only [afterStop,ite_eq_right h,abs_zero] using (abs_nonneg (Z ω)).trans (hC ω)

omit mΩ in
/-- A finite stochastic sum past a trade telescopes at the first grid
point strictly after its time; the limit does not anticipate the trade. -/
theorem afterStop_sum (X : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (Z : Ω → ℝ)
    (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    rowRiemannSum X (afterStop τ Z) T (n+1) ω = Z ω*(X T ω-
      X ((closedGridCount (T/((n+1:ℕ):ℝ≥0)) (n+1) (τ ω):ℝ≥0)*(T/((n+1:ℕ):ℝ≥0))) ω) := by
  have hgrid (k : ℕ) : unifPart T (n+1) k = (k:ℝ≥0)*(T/((n+1:ℕ):ℝ≥0)) := by
    simp only [unifPart]
    push_cast
    ring
  have hsum := (sum_closed_grid_telescope (fun s ↦ X s ω) (τ ω) (T/((n+1:ℕ):ℝ≥0)) (n+1)).1
  have hall := Finset.sum_range_sub (fun k ↦ X ((k:ℝ≥0)*(T/((n+1:ℕ):ℝ≥0))) ω) (n+1)
  have htop : ((n+1:ℕ):ℝ≥0)*(T/((n+1:ℕ):ℝ≥0)) = T := by
    push_cast
    exact mul_div_cancel₀ _ (by positivity)
  rw [htop] at hall
  simp only [Nat.cast_zero,zero_mul] at hall
  unfold rowRiemannSum
  simp only [hgrid,afterStop]
  have he (k : ℕ) :
      (if τ ω < ((((k:ℝ≥0)*(T/((n+1:ℕ):ℝ≥0))):ℝ≥0):WithTop ℝ≥0) then Z ω else 0)*
        (X (((k+1:ℕ):ℝ≥0)*(T/((n+1:ℕ):ℝ≥0))) ω-X ((k:ℝ≥0)*(T/((n+1:ℕ):ℝ≥0))) ω) =
      Z ω*((X (((k+1:ℕ):ℝ≥0)*(T/((n+1:ℕ):ℝ≥0))) ω-X ((k:ℝ≥0)*(T/((n+1:ℕ):ℝ≥0))) ω)-
        (if ((((k:ℝ≥0)*(T/((n+1:ℕ):ℝ≥0))):ℝ≥0):WithTop ℝ≥0) ≤ τ ω then
          X (((k+1:ℕ):ℝ≥0)*(T/((n+1:ℕ):ℝ≥0))) ω-X ((k:ℝ≥0)*(T/((n+1:ℕ):ℝ≥0))) ω else 0)) := by
    split_ifs <;> simp_all only [not_lt,not_le,zero_mul,sub_self,sub_zero,mul_zero]
    order
  simp_rw [he]
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,hall]
  simp only [Nat.cast_add,Nat.cast_one] at hsum ⊢
  rw [hsum]
  ring

variable [IsProbabilityMeasure μ] {B : J → ℝ≥0 → Ω → ℝ}

theorem afterStop_integral (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {Z : Ω → ℝ}
    (known : KnownAtStop (ℱ := ℱ) τ Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C)
    (f : OriginalRow ℱ μ T J) :
    rowCont hB T (rowWeight T (afterStop τ Z) (afterStop_predictable hτ known)
      (afterStop_bound hC) f) T =ᵐ[μ]
      fun ω ↦ Z ω*(rowCont hB T f T ω-rowCont hB T f (min (τ ω) T).untopA ω) := by
  have h1 := (rowRiemannSum_tendsto_left hB T (afterStop τ Z)
    (afterStop_predictable hτ known) (afterStop_bound hC)
    (.of_forall fun ω t _ ↦ afterStop_left τ Z ω t) f)
  have h1' : TendstoInMeasure μ
      (fun n ↦ rowRiemannSum (rowCont hB T f) (afterStop τ Z) T (n+1)) atTop
      (rowCont hB T (rowWeight T (afterStop τ Z) (afterStop_predictable hτ known)
        (afterStop_bound hC) f) T) :=
    fun ε hε ↦ (h1 ε hε).comp (tendsto_add_atTop_nat 1)
  have hc := rowCont_continuous hB T f
  have h2 : TendstoInMeasure μ
      (fun n ↦ rowRiemannSum (rowCont hB T f) (afterStop τ Z) T (n+1)) atTop
      (fun ω ↦ Z ω*(rowCont hB T f T ω-rowCont hB T f (min (τ ω) T).untopA ω)) := by
    refine tendstoInMeasure_of_tendsto_ae (fun n ↦ ?_) ?_
    · exact (Lp.aestronglyMeasurable _).congr
        (rowIntegral_step hB T (afterStop τ Z)
          (afterStop_predictable hτ known).stronglyAdapted (afterStop_bound hC) f (n+1))
    · filter_upwards [hc] with ω hc
      simp_rw [afterStop_sum]
      exact tendsto_const_nhds.mul (tendsto_const_nhds.sub
        (hc.tendsto _ |>.comp (by simpa only [Nat.cast_add,Nat.cast_one] using tendsto_closedGridCount T (τ ω))))
  exact (tendstoInMeasure_ae_unique h1' h2)

end
end MindFormal.A695GamesRoles
