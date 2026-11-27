import MindFormal.Example.CompanionExchange.Initial
import MindFormal.Example.CompanionExchange.Enclosure

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionExchange
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ReceiptTiming A617Market.Prepared
open scoped NNReal

def trialDelivery (K : ℝ) (t : ℝ) : Fin 2 → ℝ :=
  if t = 0 then 0 else A617Market.Acquired.comparisonDelivery K t

theorem trialDelivery_bounds {K : ℝ} (hK : K ∈ Icc (0 : ℝ) 1) (t : ℝ) (d : Fin 2) :
    trialDelivery K t d ∈ Icc (0 : ℝ) 1 := by
  by_cases hz : t = 0
  · simp [trialDelivery, hz]
  · simp only [trialDelivery, hz, ite_false, A617Market.Acquired.comparisonDelivery]
    by_cases hd : d = 0
    · simpa only [hd, ite_true] using hK
    · norm_num [hd]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {ε : ℝ} {K : Fin 2 → ℝ} {hε : 0 < ε} {hε1 : ε ≤ 1}
  {hK : ∀ j, K j ∈ Icc (0 : ℝ) 1}
  {B : PairSource → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {r : PrimitiveGroup.NativeContinuation (exchangeGroup hε hε1 hK) hB}
  {L : r.Regulator} {ω : Ω}

theorem trial_input (P : ∀ j, NativeSample L ω j) (j : Fin 2)
    {t : ℝ} (ht : t ∈ Icc 0 (10 : ℝ)) :
    (P j).sharp.input t = factoredInput ε (trialDelivery (K j) t) (singleCue a) := by
  rw [(P j).stream ⟨ht.1, by linarith [ht.2]⟩]
  by_cases hz : t = 0
  · subst t
    ext i
    fin_cases i <;> norm_num [exchangeWord, factoredInput, trialDelivery, singleCue, a]
  · have hp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hz)
    have htn : t.toNNReal ≠ 0 := by
      intro he
      have hc := congrArg (fun s : ℝ≥0 ↦ (s : ℝ)) he
      exact hz (by simpa only [Real.coe_toNNReal t ht.1, NNReal.coe_zero] using hc)
    have ha := trial_allocation P ⟨hp, ht.2⟩
    ext i
    fin_cases i <;>
      simp [exchangeWord, htn, ha, trialDelivery, hz, factoredInput, singleCue,
        A617Market.Acquired.comparisonDelivery, a]
    ring

/-- The native clock and joint causal world discharge the entire packet
contract used by the deterministic full-writer enclosure. -/
def trialPath (P : ∀ j, NativeSample L ω j) (j : Fin 2) : ExchangePath ε (K j) where
  sharp := (P j).sharp
  data := (P j).data
  initial := (P j).initial
  delivery := trialDelivery (K j)
  delivery_bounds := trialDelivery_bounds (hK j)
  delivery_fixed := fun t ht ↦ by
    rw [trialDelivery, ite_eq_right (ne_of_gt ht.1)]
  input := fun _ ht ↦ trial_input P j ht
  noise := (P j).noise
  noise_id := (P j).noise_id

end
end MindFormal.CompanionExchange
