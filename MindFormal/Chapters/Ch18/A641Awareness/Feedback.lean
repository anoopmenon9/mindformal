import MindTag
import MindFormal.Run.A641Awareness.FeedbackCredit
import MindFormal.Run.GivenHistoryRecords.Windows

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory Set
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)

omit [Finite J] in
/-- Returned-response learning and the later native message choice.
The full III exposure integral includes all early and late signed writes,
actual primary returns, moving presence, every forecast and horizon.
The quantitative dose surplus dominates the original value innovation.
The receiver reply and the sender's later choice are derived from complete
all-rival score and retained-clock conditions; no winner is an input.
No desirability sign or universal response-to-reward direction is asserted. -/
@[clause "21.11" 3]
theorem result_21_11_3_L645
    (lower : ∀ a i b v,(E.normal.range a).lower (.inr (.inr (.inl (i,b,v))))=none)
    (upper : ∀ a i b v,(E.normal.range a).upper (.inr (.inr (.inl (i,b,v))))=none)
    (H K : ℝ≥0) (sender receiver : A) (credited : Fin (N sender))
    (b : Fin (n sender)) (v : V sender)
    (words : Fin 2 → Fin (N sender)) (reply : Fin (N receiver))
    (sc sr sp : Fin 2 → ℝ) (rc rr rp : Fin 1 → ℝ)
    (firstThenReply : sc 0+sr 0 < rc 0-rr 0)
    (replyBeforeCredit : rc 0+rr 0 ≤ H)
    (creditBeforeChoice : (H : ℝ) ≤ sc 1-sr 1) :
    ∀ᵐ ω ∂μ,
      GivenHistoryRecords.WindowTests E.observed K sender ω words sc sr sp →
      GivenHistoryRecords.WindowTests E.observed K receiver ω
        (fun _ : Fin 1 ↦ reply) rc rr rp →
      ∀ (dose noiseAllowance : ℝ),
      dose ≤ (∫ t in (0 : ℝ)..(H : ℝ), valueResponse E sender ω credited b v t) →
      noiseAllowance < (E.observed.member sender).η b*dose →
      (∀ k, H ≤ (E.equations.window k).time ω →
        -noiseAllowance ≤ innovation E k sender (.inr (.inr (.inl (credited,b,v)))) ω H) →
      0 < mindValue (E.observed.path sender H ω) credited b v -
        mindValue (E.observed.path sender 0 ω) credited b v ∧
      ∃ first response later,
        (E.observed.records K ω sender false).val.val 0 = (first,Sum.inl (words 0)) ∧
        (E.observed.records K ω receiver false).val.val 0 = (response,Sum.inl reply) ∧
        (E.observed.records K ω sender false).val.val 1 = (later,Sum.inl (words 1)) ∧
        first < response ∧ response ≤ H ∧ (H : ℝ) ≤ later ∧
        (∀ t, E.observed.input t ω = E.receipts.emit t
          (fun a ↦ actionPast t (E.observed.records ⌈t⌉₊ ω a false).val) ω) := by
  filter_upwards [value_credit E lower upper] with ω he ts tr dose allowance hDose hSurplus hNoise
  obtain ⟨k,hk,he⟩ := he H
  have hη := ((E.admitted sender).learning_positive b).le
  have hp := mul_le_mul_of_nonneg_left hDose hη
  have hpos : 0 < mindValue (E.observed.path sender H ω) credited b v-
      mindValue (E.observed.path sender 0 ω) credited b v := by
    rw [he sender credited b v]
    linarith [hNoise k hk]
  obtain ⟨first,hfe,hfr,hft⟩ := GivenHistoryRecords.windows_of_tests E.observed K sender ω
    words sc sr sp ts 0
  obtain ⟨response,hre,hrr,hrt⟩ := GivenHistoryRecords.windows_of_tests E.observed K receiver ω
    (fun _ : Fin 1 ↦ reply) rc rr rp tr 0
  obtain ⟨later,hle,hlr,hlt⟩ := GivenHistoryRecords.windows_of_tests E.observed K sender ω
    words sc sr sp ts 1
  have hf := abs_le.mp hft
  have hr := abs_le.mp hrt
  have hl := abs_le.mp hlt
  refine ⟨hpos,first,response,later,hfr,hrr,hlr,?_,?_,?_,fun t ↦ E.receipts.actual t ω⟩ <;> linarith

end
end MindFormal.A641Awareness
