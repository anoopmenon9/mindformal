import MindFormal.Example.A640SharedReports.PairProbability

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source.Pair
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω:Type*} [mΩ:MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
  {ℱ:Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {B:(Fin 2×Sources)→ℝ≥0→Ω→ℝ} {epsilon noise:ℝ}
  {he:0<epsilon} {hn:0<noise} {hB:BrownianFiltration μ ℱ B}

/-- Only the two selected fixed-slot labels are the forecast alphabet. -/
def channel {floors:Fin 2→Bool} {P Q:Bool} (F:Family floors P Q he hn hB) (ω:Ω):Bool×Bool:=
  (sentP (r:=F.run) ω 0,sentQ (r:=F.run) ω 1)

def idealChannel (k:Fin 3) (P Q:Bool):Bool×Bool:=
  ((if configuration k 0 then false else P),(if configuration k 1 then Q else true))

theorem channel_coupled {floors:Fin 2→Bool} {P Q:Bool}
    (F:Family floors P Q he hn hB) {ω:Ω} (hw:ω∈F.good):
    channel F ω=((if floors 0 then false else P),(if floors 1 then Q else true)):=by
  exact Prod.ext ((F.reports ω hw 0).1) ((F.reports ω hw 1).2)

def forecastRisk (F:Bundle he hn hB) (k:Fin 3) (f:Bool×Bool→ℝ):ℝ:=
  (∑ P,∑ Q,∫ ω,(conjunction P Q-f (channel (F k P Q) ω))^2 ∂μ)/4

theorem forecast_transfer (F:Bundle he hn hB) (k:Fin 3) (f:Bool×Bool→ℝ)
    (bf:∀ w,f w∈Icc (0:ℝ) 1):
    |forecastRisk F k f-loss4 conjunction (fun P Q ↦ f (idealChannel k P Q))| ≤ 1/256:=by
  have hc:∀ P Q,|(∫ ω,(conjunction P Q-f (channel (F k P Q) ω))^2 ∂μ)-
      (conjunction P Q-f (idealChannel k P Q))^2| ≤ 1/256:=by
    intro P Q
    apply (F k P Q).bounded_transfer (conjunction P Q)
      (by cases P <;> cases Q <;> norm_num [conjunction,bit]) _
      ((measurable_of_finite f).comp ((measurable_sentP (F k P Q) 0).prodMk
        (measurable_sentQ (F k P Q) 1))) (fun _ ↦ bf _) _ (bf _)
    intro ω hw
    change f (channel (F k P Q) ω)=f (idealChannel k P Q)
    rw [channel_coupled (F k P Q) hw]
    rfl
  have h00:=abs_le.mp (hc false false)
  have h01:=abs_le.mp (hc false true)
  have h10:=abs_le.mp (hc true false)
  have h11:=abs_le.mp (hc true true)
  unfold forecastRisk loss4
  simp only [Fintype.sum_bool]
  rw [abs_le]
  constructor <;> linarith [h00.1,h00.2,h01.1,h01.2,h10.1,h10.2,h11.1,h11.2]

/-- Any bounded rule on the prescribed label channel retains the missing
bit floor. Primitive noise independence has not been promoted to report
independence; this is the joint coupling already proved for each case. -/
theorem homogeneous_forecast_floor (F:Bundle he hn hB) (f:Bool×Bool→ℝ)
    (bf:∀ w,f w∈Icc (0:ℝ) 1):
    1/8-1/256 ≤ forecastRisk F 0 f ∧ 1/8-1/256 ≤ forecastRisk F 2 f:=by
  have hA:=abs_le.mp (forecast_transfer F 0 f bf)
  have hB:=abs_le.mp (forecast_transfer F 2 f bf)
  have ha:loss4 conjunction (fun P Q ↦ f (idealChannel 0 P Q))=
      loss4 conjunction (fun P _ ↦ f (P,true)):=by rfl
  have hb:loss4 conjunction (fun P Q ↦ f (idealChannel 2 P Q))=
      loss4 conjunction (fun _ Q ↦ f (false,Q)):=by rfl
  rw [ha] at hA
  rw [hb] at hB
  have ra:=(private_conjunction_risk (fun P ↦ f (P,true))).1
  have rb:=(private_conjunction_risk (fun Q ↦ f (false,Q))).2
  constructor <;> nlinarith [hA.1,hB.1,sq_nonneg (f (false,true)),
    sq_nonneg (f (true,true)-1/2),sq_nonneg (f (false,false)),sq_nonneg (f (false,true)-1/2)]

theorem conjunction_native_risks (F:Bundle he hn hB):
    nativeRisk F 1 conjunction ≤ 1/256 ∧
    1/4-1/256 ≤ nativeRisk F 0 conjunction ∧
    1/4-1/256 ≤ nativeRisk F 2 conjunction ∧
    nativeRisk F 1 conjunction<nativeRisk F 0 conjunction ∧
    nativeRisk F 1 conjunction<nativeRisk F 2 conjunction:=by
  have hz:∀ P Q,conjunction P Q∈Icc (0:ℝ) 1:=by
    intro P Q;cases P <;> cases Q <;> norm_num [conjunction,bit]
  have hA:=abs_le.mp (native_risk_transfer F 0 conjunction hz)
  have hM:=abs_le.mp (native_risk_transfer F 1 conjunction hz)
  have hB:=abs_le.mp (native_risk_transfer F 2 conjunction hz)
  have ra:loss4 conjunction (idealAnswer 0)=1/4:=by
    norm_num [loss4,idealAnswer,conjunction,bit]
  have rm:loss4 conjunction (idealAnswer 1)=0:=by
    norm_num [loss4,idealAnswer,conjunction,bit]
  have rb:loss4 conjunction (idealAnswer 2)=1/4:=by
    norm_num [loss4,idealAnswer,conjunction,bit]
  rw [ra] at hA
  rw [rm] at hM
  rw [rb] at hB
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

end
end MindFormal.A640SharedReports.Source.Pair
