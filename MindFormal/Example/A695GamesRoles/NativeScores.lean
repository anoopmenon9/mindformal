import MindFormal.Example.A695GamesRoles.NativeFocus
import MindFormal.Example.A695GamesRoles.PartnerNext

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld RetainedCalendar
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq

theorem relationForecast_bounds (z : State) : relationForecast z∈Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem relationForecast_measurable : Measurable relationForecast := by
  unfold relationForecast mindRelation
  fun_prop

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
    {B : Sources → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    {K : ℕ} {hK : 0 < K} {arm : Bool} {epsilon : ℝ} {he : 0 < epsilon}
    {r : PrimitiveGroup.NativeContinuation (group K hK arm he) hB}

def recordedForecast (r : PrimitiveGroup.NativeContinuation (group K hK arm he) hB)
    (ω : Ω) : ℝ := relationForecast (r.path 0 0 ω)

def binaryRead (mark : Fin 7⊕Unit) : ℝ := if mark=Sum.inl 0 then 1 else 0

def nativeLoss (L : r.Regulator) (j : Fin 4) (ω : Ω) : ℝ :=
  (recordedForecast r ω-binaryRead
    (((complete L).observed.records (nativeHorizon epsilon he) ω 1 false).val.val (3*j.val)).2)^2

def probeLoss (L : r.Regulator) : Ω→ℝ := nativeLoss L 0

def pathLoss (L : r.Regulator) (ω : Ω) : ℝ := (∑ j : Fin 4,nativeLoss L j ω)/4

variable (L : r.Regulator)

theorem nativeLoss_measurable (j : Fin 4) : Measurable (nativeLoss L j) := by
  have hforecast : Measurable (recordedForecast r) :=
    relationForecast_measurable.comp ((r.adapted 0 0).measurable.mono (ℱ.le 0) le_rfl)
  have hrecords := ((complete L).observed.measurable_records (nativeHorizon epsilon he)).mono
    (ℱ.le _) le_rfl
  have hslot : Measurable (fun ω ↦
      (((complete L).observed.records (nativeHorizon epsilon he) ω 1 false).val.val (3*j.val)).2) :=
    ((measurable_pi_apply (3*j.val)).comp (measurable_subtype_coe.comp
      (measurable_subtype_coe.comp ((measurable_pi_apply false).comp
        ((measurable_pi_apply 1).comp hrecords))))).snd
  exact (hforecast.sub ((measurable_of_countable binaryRead).comp hslot)).pow_const 2

theorem nativeLoss_bounds (j : Fin 4) (ω : Ω) : nativeLoss L j ω∈Icc (0:ℝ) 1 := by
  have hf := relationForecast_bounds (r.path 0 0 ω)
  unfold nativeLoss recordedForecast binaryRead
  split_ifs <;> constructor <;> nlinarith [hf.1,hf.2,sq_nonneg (relationForecast (r.path 0 0 ω))]

theorem pathLoss_measurable : Measurable (pathLoss L) :=
  (Finset.measurable_sum _ (fun j _ ↦ nativeLoss_measurable L j)).div_const 4

theorem pathLoss_bounds (ω : Ω) : pathLoss L ω∈Icc (0:ℝ) 1 := by
  have h0 := Finset.sum_nonneg (s:=Finset.univ) (fun j _ ↦ (nativeLoss_bounds L j ω).1)
  have h1 := Finset.sum_le_sum (s:=Finset.univ) (fun j _ ↦ (nativeLoss_bounds L j ω).2)
  norm_num only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h1
  constructor <;> dsimp [pathLoss] <;> linarith

theorem pathLoss_integrable : Integrable (pathLoss L) μ :=
  Integrable.of_bound (pathLoss_measurable L).aestronglyMeasurable 1 (.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs,abs_of_nonneg (pathLoss_bounds L ω).1]
    exact (pathLoss_bounds L ω).2)

theorem probeLoss_integrable : Integrable (probeLoss L) μ :=
  Integrable.of_bound (nativeLoss_measurable L 0).aestronglyMeasurable 1 (.of_forall fun ω ↦ by
    change ‖nativeLoss L 0 ω‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (nativeLoss_bounds L 0 ω).1]
    exact (nativeLoss_bounds L 0 ω).2)

variable {L} {ω : Ω}

theorem SamplePath.forecast (F : SamplePath L ω 0) : recordedForecast r ω=forecast arm := by
  change relationForecast ((complete L).observed.path 0 0 ω)=_
  have hs := F.state 0
  rw [Real.toNNReal_zero,F.initial] at hs
  rw [← hs]
  exact (prepared_forecast arm).1

theorem history_path_loss (F : SamplePath L ω 0)
    (hP : ∀ k : Fin 10,∃ t∈Icc (phaseTime epsilon k) (phaseTime epsilon k+epsilon/2),
      ((complete L).observed.records (nativeHorizon epsilon he) ω 1 false).val.val k.val=
        (t,Sum.inl (phaseWinner arm k))) :
    pathLoss L ω=if arm then 3/16 else 1/100 := by
  have hp : ∀ j : Fin 4,nativeLoss L j ω=
      (forecast arm-binaryRead (.inl (phaseWinner arm ⟨3*j.val,by omega⟩)))^2 := by
    intro j
    obtain ⟨t,_,hm⟩ := hP ⟨3*j.val,by omega⟩
    simp only [nativeLoss,F.forecast,hm]
  simp only [pathLoss,hp]
  cases arm <;> norm_num [phaseWinner,forecast,policyLabel,binaryRead,Fin.sum_univ_succ]

theorem probe_loss_exact : ∀ᵐ ω∂μ,probeLoss L ω=(forecast arm)^2 := by
  filter_upwards [sample_paths L (nativeHorizon epsilon he)] with ω hs
  let F := (hs 0).some
  let P := (hs 1).some
  have hp := partner_initial_mark P
  simp only [probeLoss,nativeLoss,F.forecast,Fin.val_zero,mul_zero,hp,binaryRead]
  norm_num

end
end MindFormal.A695GamesRoles.Learner
