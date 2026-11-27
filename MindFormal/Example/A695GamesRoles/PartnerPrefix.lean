import MindFormal.Example.A695GamesRoles.ScaleControls

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set MeasureTheory CountableContinuationRepair RetainedCalendar RetainedEligibility

/-- A value read before a native query uses only the already fixed
training commitments. Every short free-return and idle discrepancy is
charged by the prefix price rather than silently averaged away. -/
theorem partner_prefix_value (G : SharpPath 7 2 Unit Unit) {K : ℕ} {epsilon : ℝ} {arm : Bool}
    (he : epsilon ∈ Ioc (0:ℝ) 1)
    (hn11 : epsilon^11 ≤ tiny)
    (hn : ∀ t ∈ Icc 0 (horizon epsilon),∀ c,|G.driver t.toNNReal c| ≤ epsilon^11)
    (hd : G.data=nativeData 1 K epsilon he.1) (hs : G.state 0=start arm 1)
    (hk : ∀ t ∈ Icc 0 (horizon epsilon),∀ b,reward K (G.input t) b ∈ Icc (0:ℝ) 28)
    (hi : ∀ b s t,IntervalIntegrable (fun r ↦ reward K (G.input r) b) volume s t)
    (hcost : ∀ s,reward K (G.input s) 1=0)
    (hp : partnerPrice epsilon ≤ 1/1000)
    (count : ℕ) (hc : count ≤ 3)
    (htrain : ∀ j < count,∀ s ∈ trainingReceipt epsilon j,
      reward K (G.input s) 0=trainingReward arm)
    {t : ℝ} (ht : t ∈ Icc 0 (horizon epsilon)) (hbefore : t ≤ freeTime epsilon count+5) :
    ∀ i b,|mindValue (G.state t) i b ()-value arm 3 epsilon t i b| ≤ 1/1000 := by
  have hft : freeTime epsilon count ≤ horizon epsilon := by
    have hh := freeTime_mono he.1 hc
    dsimp [horizon]
    linarith
  have htmax : max t (freeTime epsilon count) ≤ horizon epsilon := max_le ht.2 hft
  have hq : trainingReward arm ∈ Icc (0:ℝ) 1 := by cases arm <;> norm_num [trainingReward]
  have hprice := prefix_price_until he.1 count hc ht.1 hbefore hq (fun s t ↦ hi 0 s t)
    (fun s hs ↦ hk s ⟨hs.1,hs.2.trans htmax⟩ 0) htrain
  have hfilter := uniform_partner_filter G he hn11 hn hd hs hk hi t ht
  intro i b
  have hcst := filtered_constant_all he.1 ht.1 (by norm_num : (0:ℝ) ≤ 1000)
    arm (fun s b ↦ reward K (G.input s) b) (hi 0 0 t) hcost hprice i b
  have hh := (abs_sub_le (mindValue (G.state t) i b ())
    (filtered epsilon (fun s b ↦ reward K (G.input s) b) t i b)
    (value arm 3 epsilon t i b)).trans (add_le_add (hfilter i b) hcst)
  linarith

/-- Complete benefit and cost read bounds; the two value rates remain
strictly positive and unequal in the native system. -/
theorem partner_bank_bounds (z : State) {arm : Bool} {epsilon t : ℝ}
    (he : 0 ≤ epsilon) (ht : 0 ≤ t)
    (hb : ∀ i b,|mindValue z i b ()-value arm 3 epsilon t i b| ≤ 1/1000) :
    ∀ i, mindValue z i 0 ()-mindValue z i 1 () ∈ Icc (-1/500:ℝ) (3001/500) := by
  intro i
  have h0 := abs_le.mp (hb i 0)
  have h1 := abs_le.mp (hb i 1)
  have hv := reference_value_bounds he ht arm i 0
  have hz : value arm 3 epsilon t i 1=0 := by simp [value]
  rw [hz] at h1
  constructor <;> linarith [h0.1,h0.2,h1.1,h1.2,hv.1,hv.2]

theorem partner_learned_contrast (z : State) {arm : Bool} {epsilon t : ℝ}
    (he : 0 < epsilon) (ht : period epsilon ≤ t)
    (hb : ∀ i b,|mindValue z i b ()-value arm 3 epsilon t i b| ≤ 1/1000) :
    (49/100:ℝ) ≤ (if arm then 1 else -1)*
      ((mindValue z 0 0 ()-mindValue z 0 1 ())-
        (mindValue z 1 0 ()-mindValue z 1 1 ())) := by
  have h00 := abs_le.mp (hb 0 0)
  have h01 := abs_le.mp (hb 0 1)
  have h10 := abs_le.mp (hb 1 0)
  have h11 := abs_le.mp (hb 1 1)
  have hz0 : value arm 3 epsilon t 0 1=0 := by simp [value]
  have hz1 : value arm 3 epsilon t 1 1=0 := by simp [value]
  rw [hz0] at h01
  rw [hz1] at h11
  cases arm
  · have hc := reference_safe_contrast epsilon t
    norm_num
    linarith [h00.1,h00.2,h01.1,h01.2,h10.1,h10.2,h11.1,h11.2]
  · have hc := reference_high_contrast he ht
    norm_num
    linarith [h00.1,h00.2,h01.1,h01.2,h10.1,h10.2,h11.1,h11.2]

end
end MindFormal.A695GamesRoles.Learner
