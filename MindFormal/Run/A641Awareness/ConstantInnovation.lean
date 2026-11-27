import MindFormal.Run.CountableScopeRepair.CompleteProjection
import MindFormal.Tools.ConstantIntegral
import MindFormal.Tools.GroupsWorld.RowStopping
import MindFormal.Tools.GroupsWorld.RowLinearity

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open CountableScopeRepair
open scoped NNReal ENNReal BigOperators
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

def constantOriginalRow (H : ℝ≥0) (a : J → ℝ) : OriginalRow ℱ μ H J :=
  ⟨fun j ↦ constRow H (a j),
    @Memℓp.all J (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ μ H)) 2
      (fun _ ↦ inferInstance) inferInstance (fun j ↦ constRow H (a j))⟩

/-- Constant actual loadings identify the original stopped equation rows;
coverage then removes the stopping at every finite time. -/
theorem windows_constant {H : ℝ≥0} {X : ℝ≥0 → Ω → ℝ}
    {loading : ℝ≥0×Ω → J → ℝ}
    (w : ℕ → OriginalWindows.Window hB H X loading)
    (covers : ∀ᵐ ω ∂μ,∃ k,(w k).time ω=H)
    (a : J → ℝ) (ha : ∀ z j,loading z j=a j) :
    ∀ᵐ ω ∂μ,∀ t≤H,X t ω=∑ j,a j*(B j t ω-B j 0 ω) := by
  let R := constantOriginalRow (ℱ:=ℱ) (μ:=μ) H a
  have he (k) : (w k).row=restrictRow H
      (stopSet (fun ω ↦ ((w k).time ω:WithTop ℝ≥0)))
      (measurableSet_stopSet (w k).stopping) R := by
    let cut := restrictRow H (stopSet (fun ω ↦ ((w k).time ω:WithTop ℝ≥0)))
      (measurableSet_stopSet (w k).stopping) R
    have hc := ae_time_of_pred (ae_all_iff.mpr fun j ↦
      coeFn_indicatorCLM (stopSet (fun ω ↦ ((w k).time ω:WithTop ℝ≥0)))
        (measurableSet_stopSet (w k).stopping) (R j))
    have hr := ae_time_of_pred (ae_all_iff.mpr fun j ↦
      coeFn_constRow (ℱ:=ℱ) (μ:=μ) H (a j))
    have hh : ∀ᵐ ω ∂μ,∀ᵐ t ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 H),
        ∀ j,(w k).row j (t,ω)=cut j (t,ω) := by
      filter_upwards [(w k).row_native,hc,hr] with ω hn hc hr
      filter_upwards [hn,hc,hr] with t hn hc hr j
      rw [hn j]
      change (if t≤(w k).time ω then loading (t,ω) j else 0)=
        (indicatorCLM _ _ (R j)) (t,ω)
      rw [hc j]
      change (if t≤(w k).time ω then loading (t,ω) j else 0)=
        (stopSet (fun ω ↦ ((w k).time ω:WithTop ℝ≥0))).indicator (R j) (t,ω)
      have hm : (t,ω)∈stopSet (fun ω ↦ ((w k).time ω:WithTop ℝ≥0)) ↔ t≤(w k).time ω :=
        WithTop.coe_le_coe
      by_cases ht : t≤(w k).time ω
      · rw [ite_eq_left ht,indicator_of_mem (hm.mpr ht)]
        change loading (t,ω) j=constRow H (a j) (t,ω)
        rw [hr j,ha]
      · rw [ite_eq_right ht,indicator_of_notMem (hm.not.mpr ht)]
    have hp := ae_pred_of_time (ℱ:=ℱ) (H:=H)
      (P:=fun z ↦ ∀ j,(w k).row j z=cut j z) (by
        let : MeasurableSpace (ℝ≥0×Ω) := ℱ.predictable
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun j ↦
          (Lp.stronglyMeasurable ((w k).row j)).measurableSet_eq_fun
            (Lp.stronglyMeasurable (cut j))) hh
    apply Subtype.ext
    funext j
    exact Lp.ext (hp.mono fun _ h ↦ h j)
  have hw (k) := (w k).path_native
  have hs (k) := rowCont_stopSet hB H R (w k).stopping
  have hf := rowCont_finite hB H R
  have hc := itoVecCont_constRow hB H a
  filter_upwards [covers,ae_all_iff.mpr hw,ae_all_iff.mpr hs,hf,hc]
    with ω ⟨k,hk⟩ hw hs hf hc t ht
  have hh := hw k t ht
  rw [he] at hh
  rw [hs k t] at hh
  have hstop : stopTime ((w k).time ω) t=t := by
    apply WithTop.coe_injective
    rw [coe_stopTime]
    apply min_eq_left
    apply WithTop.coe_le_coe.mpr
    rw [hk]
    exact ht
  change rowCont hB H R (stopTime ((w k).time ω) t) ω =
    X (min t ((w k).time ω)) ω at hh
  rw [hstop,hf] at hh
  change itoVecCont B H (fun j ↦ constRow H (a j)) t ω =
    X (min t ((w k).time ω)) ω at hh
  rw [hc,min_eq_left ht,hk,min_eq_left ht] at hh
  exact hh.symm

end
end MindFormal.A641Awareness
