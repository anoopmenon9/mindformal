import MindFormal.Example.A695GamesRoles.PartnerNext
import MindFormal.Example.A695GamesRoles.TrainingReceipts

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair RetainedCalendar
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
    {B : Sources → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    {K : ℕ} {hK : 0 < K} {arm : Bool} {epsilon : ℝ} {he : 0 < epsilon}
    {r : PrimitiveGroup.NativeContinuation (group K hK arm he) hB}
    {L : r.Regulator} {ω : Ω}

/-- Strong induction through the literal ten native commitments. The
training value on each next query is calculated from earlier actual
records in the same strict-past causal world. -/
theorem partner_native_history (S : Scale epsilon)
    (F : SamplePath L ω 0) (P : SamplePath L ω 1)
    (hnF : ∀ t∈Icc 0 (horizon epsilon),∀ c,|F.sharp.driver t.toNNReal c| ≤ epsilon^11)
    (hnP : ∀ t∈Icc 0 (horizon epsilon),∀ c,|P.sharp.driver t.toNNReal c| ≤ epsilon^11)
    (hcarrier : 28/(K:ℝ) ≤ 1/1000000000) :
    ∀ k : Fin 10,∃ t∈Icc (phaseTime epsilon k) (phaseTime epsilon k+epsilon/2),
      ((complete L).observed.records (nativeHorizon epsilon he) ω 1 false).val.val k.val=
        (t,Sum.inl (phaseWinner arm k)) := by
  let H := nativeHorizon epsilon he
  obtain ⟨f0,hf0,hF⟩ := F.focal_history S hnF
  have hU := focal_upper_small S.unit S.half.2
  have hstep : ∀ (n : ℕ) (hn : n<10),∃ t∈Icc (phaseTime epsilon ⟨n,hn⟩)
      (phaseTime epsilon ⟨n,hn⟩+epsilon/2),
      ((complete L).observed.records H ω 1 false).val.val n=
        (t,Sum.inl (phaseWinner arm ⟨n,hn⟩)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hn0 : n=0
      · subst n
        refine ⟨0,?_,?_⟩
        · norm_num [phaseTime,freeTime]
          exact div_nonneg he.le (by norm_num)
        · simpa [phaseWinner] using partner_initial_mark P
      · have hnpos : 0<n := by omega
        obtain ⟨prev,hprev,hm⟩ := ih (n-1) (by omega) (by omega)
        apply partner_next_mark S P hnP hcarrier ⟨n,hn⟩ hnpos hprev hm
        intro t ht
        have hcount : n/3 ≤ 3 := by omega
        have htrain : ∀ j<n/3,∀ s∈trainingReceipt epsilon j,
            reward K (P.sharp.input s) 0=RetainedEligibility.trainingReward arm := by
          intro j hj s hs
          have hj3 : j<3 := by omega
          have hylt : 3*j+1<n := by omega
          have hrlt : 3*j+2<n := by omega
          obtain ⟨y,hy,hym⟩ := ih (3*j+1) hylt (by omega)
          obtain ⟨r',hr,hrm⟩ := ih (3*j+2) hrlt (by omega)
          have hf := hF j (by omega)
          have hym' : ((complete L).observed.records H ω 1 false).val.val (3*j+1)=
              (y,Sum.inl 0) := by
            simpa [phaseWinner,Nat.add_mod,Nat.mul_mod] using hym
          have hrm' : ((complete L).observed.records H ω 1 false).val.val (3*j+2)=
              (r',Sum.inl 1) := by
            simpa [phaseWinner,Nat.add_mod,Nat.mul_mod] using hrm
          have hyt : y≤freeTime epsilon j+2+epsilon/2 := by
            simpa [phaseTime,Nat.add_div,Nat.add_mod,Nat.mul_div_left] using hy.2
          have hrt : r'≤freeTime epsilon j+4+epsilon/2 := by
            convert hr.2 using 1
            norm_num [phaseTime,Nat.add_div,Nat.add_mod,Nat.mul_div_left]
          have hst : s∈Icc 0 (horizon epsilon) := by
            constructor
            · have hft : 0 ≤ freeTime epsilon j :=
                mul_nonneg (Nat.cast_nonneg _) (by linarith [period_gt he])
              linarith [hs.1]
            · have hh := training_end_before he (show j<3 by omega)
              dsimp [horizon]
              linarith [hs.2]
          rw [P.stream H hst,word_reward K hK]
          have hh := actual_pair_receipts S.half arm
            (fun a ↦ ((complete L).observed.records H ω a false).val) ⟨j,hj3⟩ hf hym' hrm'
            (by linarith [hf0.2]) hyt hrt hs
          rw [Real.coe_toNNReal s hst.1]
          exact hh.1
        exact partner_prefix_value P.sharp S.unit S.eleventh hnP P.data P.initial
          (fun s _ b ↦ P.reward_bound s b) (P.reward_integrable) P.partner_cost S.partner
          (n/3) hcount htrain
          ⟨ht.1,ht.2.trans (phase_deadline S.half ⟨n,hn⟩)⟩
          (ht.2.trans (phase_prefix S.half.2 ⟨n,hn⟩))
  intro k
  exact hstep k.val k.isLt

end
end MindFormal.A695GamesRoles.Learner
