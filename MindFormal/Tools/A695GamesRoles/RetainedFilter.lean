import MindFormal.Tools.A695GamesRoles.RetainedEligibility
import MindFormal.Tools.A617Judgment.EpisodeCalendarConvolution
import MindFormal.Tools.A617Judgment.EpisodeCoefficientIntegrals

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles.RetainedEligibility
noncomputable section
open Set MeasureTheory A617Judgment A617Judgment.Episodes
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def filterRate (rate : ℝ) (b : Fin 2) : ℝ := if b=0 then rate else 2*rate

def filtered (rate : ℝ) (kappa : ℝ → Fin 2 → ℝ) (t : ℝ) : Fin 7 → Fin 2 → ℝ :=
  fun i b ↦ if i=0 then expConv (filterRate rate b) (if b=0 then 3 else 0)
    (fun s ↦ 6*kappa s b) t else if i=1 ∧ b=0 then 4 else 0

theorem eligibility_projection (v : Fin 7 → ℝ) :
    (∑ j,eligibility j*v j)=v 0/6 := by
  norm_num [eligibility,Fin.sum_univ_succ]
  ring

theorem filtered_zero (rate : ℝ) (kappa : ℝ → Fin 2 → ℝ) :
    filtered rate kappa 0=retainedValue 3 := by
  funext i b
  fin_cases i <;> fin_cases b <;> norm_num [filtered,retainedValue,expConv_zero]

theorem filtered_continuous (rate : ℝ) (kappa : ℝ → Fin 2 → ℝ)
    (hi : ∀ b a t, IntervalIntegrable (fun s ↦ kappa s b) volume a t) :
    Continuous (filtered rate kappa) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro b
  by_cases hi0 : i=0
  · simp only [filtered,hi0,ite_true]
    exact convolution_continuous_calendar (filterRate rate b)
      (if b=0 then 3 else 0) (fun a t ↦ (hi b a t).const_mul 6)
  · simp only [filtered,hi0,ite_false]
    exact continuous_const

theorem filtered_bound {rate H : ℝ} (hr : 0 < rate) (kappa : ℝ → Fin 2 → ℝ)
    (hi : ∀ b a t, IntervalIntegrable (fun s ↦ kappa s b) volume a t)
    (hk : ∀ t ∈ Icc 0 H, ∀ b, kappa t b ∈ Icc (0 : ℝ) 28) :
    ∀ t ∈ Icc 0 H, ∀ i b, |filtered rate kappa t i b| ≤ 168 := by
  intro t ht i b
  have hν : 0 < filterRate rate b := by unfold filterRate; split_ifs <;> positivity
  have hs : 0 ≤ (if b=0 then (3:ℝ) else 0) := by split_ifs <;> norm_num
  have hh := expConv_bounds hν ht.1 hs ((hi b 0 t).const_mul 6)
    (fun s hs ↦ mul_nonneg (by norm_num) (hk s ⟨hs.1,hs.2.trans ht.2⟩ b).1)
    (M := 168) (fun s hs ↦ by linarith [(hk s ⟨hs.1,hs.2.trans ht.2⟩ b).2])
  by_cases hi0 : i=0
  · simp only [filtered,hi0,ite_true]
    rw [abs_of_nonneg hh.1]
    exact hh.2.trans (max_le (by split_ifs <;> norm_num) le_rfl)
  · simp only [filtered,hi0,ite_false]
    split_ifs <;> norm_num

def filteredWriter (rate : ℝ) (kappa : ℝ → Fin 2 → ℝ) (s : ℝ) : Fin 7 → Fin 2 → ℝ :=
  fun i b ↦ (if b=0 then 36*rate else 72*rate)*eligibility i*
    (kappa s b-∑ j,eligibility j*filtered rate kappa s j b)

theorem filteredWriter_integrable (rate : ℝ) (kappa : ℝ → Fin 2 → ℝ)
    (hi : ∀ b a t, IntervalIntegrable (fun s ↦ kappa s b) volume a t) (a t : ℝ) :
    IntervalIntegrable (filteredWriter rate kappa) volume a t := by
  have hc (i : Fin 7) (b : Fin 2) :
      IntervalIntegrable (fun s ↦ filteredWriter rate kappa s i b) volume a t :=
    ((hi b a t).sub ((continuous_finsetSum _ fun j _ ↦
      (((continuous_apply b).comp (continuous_apply j)).comp
        (filtered_continuous rate kappa hi)).const_mul (eligibility j)).intervalIntegrable a t)).const_mul _
  exact ⟨Integrable.of_eval fun i ↦ Integrable.of_eval fun b ↦ (hc i b).1,
    Integrable.of_eval fun i ↦ Integrable.of_eval fun b ↦ (hc i b).2⟩

/-- A nonzero entering bank and retained eligibility give a scalar filter
of the actual causal receipts. No reference history or successful label
is an argument. Both value-kind rates and all seven forecast entries are
present in the integral equation. -/
theorem filtered_integral (rate : ℝ) (kappa : ℝ → Fin 2 → ℝ)
    (hi : ∀ b a t, IntervalIntegrable (fun s ↦ kappa s b) volume a t)
    {t : ℝ} (ht : 0 ≤ t) :
    filtered rate kappa t-retainedValue 3=∫ s in (0:ℝ)..t, filteredWriter rate kappa s := by
  funext i b
  have hfi := filteredWriter_integrable rate kappa hi 0 t
  have hfj : IntervalIntegrable (fun s ↦ filteredWriter rate kappa s i) volume 0 t :=
    ⟨hfi.1.eval i,hfi.2.eval i⟩
  have heval : (∫ s in (0:ℝ)..t,filteredWriter rate kappa s) i=
      ∫ s in (0:ℝ)..t,filteredWriter rate kappa s i :=
    ((ContinuousLinearMap.proj (R := ℝ) i).intervalIntegral_comp_comm hfi).symm
  rw [heval,intervalIntegral_eval hfj]
  simp only [Pi.sub_apply,filteredWriter,eligibility_projection]
  fin_cases i
  · have hh := (expConv_integral (ν := filterRate rate b)
      (x₀ := if b=0 then (3:ℝ) else 0) ht ((hi b 0 t).const_mul 6)).2 0 t le_rfl ht le_rfl
    rw [expConv_zero] at hh
    fin_cases b <;> norm_num [filtered,retainedValue,eligibility,filterRate] at hh ⊢
    all_goals
      convert hh using 1
      simp only [← intervalIntegral.integral_const_mul]
      congr 1
      funext s
      ring
  all_goals
    fin_cases b <;> norm_num [filtered,retainedValue,eligibility]

theorem filtered_coordinate_integral (rate : ℝ) (kappa : ℝ → Fin 2 → ℝ)
    (hi : ∀ b a t, IntervalIntegrable (fun s ↦ kappa s b) volume a t)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin 7) (b : Fin 2) :
    filtered rate kappa t i b-retainedValue 3 i b=
      ∫ s in (0:ℝ)..t,filteredWriter rate kappa s i b := by
  have hh := congrFun (congrFun (filtered_integral rate kappa hi ht) i) b
  have hfi := filteredWriter_integrable rate kappa hi 0 t
  have hfj : IntervalIntegrable (fun s ↦ filteredWriter rate kappa s i) volume 0 t :=
    ⟨hfi.1.eval i,hfi.2.eval i⟩
  have heval : (∫ s in (0:ℝ)..t,filteredWriter rate kappa s) i=
      ∫ s in (0:ℝ)..t,filteredWriter rate kappa s i :=
    ((ContinuousLinearMap.proj (R := ℝ) i).intervalIntegral_comp_comm hfi).symm
  simpa only [Pi.sub_apply,heval,intervalIntegral_eval hfj] using hh

end
end MindFormal.A695GamesRoles.RetainedEligibility
