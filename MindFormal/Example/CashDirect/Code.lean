import MindFormal.Example.CashDirect.Values

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CashDirect
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- Independently fixed probability literacy for this prepared gain code.
Only p=.1, high=1, low=0 is used by the worked circuit. -/
def probabilityRead (p : ℝ) : ℝ := 33*p/(13+20*p)

theorem probability_code : probabilityRead 0=0 ∧ probabilityRead 1=1 ∧
    probabilityRead (1/10)=11/50 ∧
    prospectRead=probabilityRead (1/10)*amountRead 1+
      (1-probabilityRead (1/10))*amountRead 0 ∧
    meanAmount=(1/10:ℝ)*1+(9/10)*0 := by
  norm_num [probabilityRead,prospectRead,amountRead,meanAmount]

theorem local_read_mono : StrictMonoOn localRead (Ici 0) := by
  intro a ha b hb hab
  have h := amount_mono ha hb hab
  unfold localRead
  have hs : (0 : ℝ) < scale := by norm_num [scale]
  linarith [mul_lt_mul_of_pos_left h hs]

/-- The single amount code is valid on an interval, independently of which
finite grid answers occur. It is not fitted anew to each answer. -/
theorem amount_time_mem {m : ℝ} (hm : m ∈ Icc meanAmount (queryAmount 1)) :
    amountTime m ∈ Icc (0:ℝ) horizon := by
  have hm0 : (0 : ℝ) ≤ m := le_trans (by norm_num [meanAmount]) hm.1
  have hmean : (0 : ℝ) ≤ meanAmount := by norm_num [meanAmount]
  have hhigh : 0≤queryAmount 1 := by norm_num [queryAmount]
  have hlo := local_read_mono.monotoneOn hmean hm0 hm.1
  have hhi := local_read_mono.monotoneOn hm0 hhigh hm.2
  have hloc0 : 0<localRead meanAmount := by
    norm_num [localRead,baseline,scale,amountRead,meanAmount]
  have hloc : 0<localRead m := hloc0.trans_le hlo
  have htop : 0<localRead (queryAmount 1) := hloc.trans_le hhi
  constructor
  · exact Real.log_nonneg ((one_le_div hloc).mpr hhi)
  · have hdiv : localRead (queryAmount 1)/localRead m ≤
        localRead (queryAmount 1)/localRead meanAmount :=
      div_le_div_of_nonneg_left htop.le hloc0 hlo
    have hlog := Real.log_le_log (div_pos htop hloc) hdiv
    have he : amountTime meanAmount=queryStart 2 := by
      simp [queryStart,queryMoney]
    change amountTime m≤(horizon:ℝ)
    change amountTime m≤amountTime meanAmount at hlog
    rw [he] at hlog
    exact hlog.trans (calendar_gaps.2.2.le.trans (by norm_num [horizon]))

theorem prepared_code :
    mindValue start.val 0 0 ()=baseline+scale*prospectRead ∧
    mindValue start.val 1 0 ()=localRead (queryAmount 1) ∧
    (∀ i, mindValue start.val i 1 ()=0) ∧
    (∀ m≥0, referenceValue 1 0 (amountTime m)=localRead m) := by
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [start,data,mindValue,baseline,scale,prospectRead]
  · norm_num [start,data,mindValue,localRead,baseline,scale,amountRead,queryAmount]
  · intro i
    norm_num [start,data,mindValue]
  · intro m hm
    simpa [referenceValue] using amount_time_read hm

variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
  (changed : Bool) (ω : Ω)
local notation "R" => StateExperiment.supportHistory (experiment G hG changed) ω

/-- Retention of the entire independently given amount interval, through
both original III banks and all intervening writes, is derived on the same
original-noise event as the finite native comparisons. -/
theorem retained_code (hω : GoodRun G hG changed ω) {m : ℝ}
    (hm : m ∈ Icc meanAmount (queryAmount 1)) :
    |(mindValue ((R).state (amountTime m)) 1 0 ()-
        mindValue ((R).state (amountTime m)) 1 1 ())-localRead m| ≤
      1/500000000000 := by
  have htime := amount_time_mem hm
  have h0 := value_retention G hG changed ω hω htime 1 0
  have h1 := value_retention G hG changed ω hω htime 1 1
  have hm0 : (0 : ℝ) ≤ m := le_trans (by norm_num [meanAmount]) hm.1
  rw [prepared_code.2.2.2 m hm0] at h0
  have hz : referenceValue 1 1 (amountTime m)=0 := by simp [referenceValue]
  rw [hz,sub_zero] at h1
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h0).1,(abs_le.mp h1).2],
    by linarith [(abs_le.mp h0).2,(abs_le.mp h1).1]⟩

end
end MindFormal.CashDirect
