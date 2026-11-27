import MindFormal.Example.A695GamesRoles.PartnerCalendar
import MindFormal.Run.A695GamesRoles.ActivityPairWindow

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set MeasureTheory CountableContinuationRepair

variable (G : SharpPath 7 2 Unit Unit) {epsilon H : ℝ}
    (he : epsilon ∈ Ioc (0 : ℝ) (1/2))
    (hn : ∀ t ∈ Icc 0 H,∀ c,|G.driver t.toNNReal c| ≤ tiny)
    (hx : ∀ t ∈ Icc 0 H,∀ i,mindActivity (G.state t) i ∈ Icc (0 : ℝ) 2)
    (hT : ∀ t ∈ Icc 0 H,∀ kind,offers epsilon t 1=partnerOffer kind →
      ∀ i,|G.target i t-partnerTarget kind i| ≤ 1/1000000)
    (hfast : Real.exp (-G.data.activity.ν*(1/4)) ≤ 1/100000000)
    (honfast : Real.exp (-G.data.activity.ν*(epsilon/2)) ≤ 1/100000000)

include he hn hx hT hfast in
/-- Before the next offer every activity is small. This follows from an
actual quiet-input quarter interval; focus pulses are included in hT. -/
theorem partner_off_activity (k : Fin 10) (hk : 0 < k.val) {t : ℝ}
    (htH : t ∈ Icc 0 H)
    (ht : t ∈ Icc (phaseTime epsilon ⟨k.val-1,by omega⟩+3/4) (phaseTime epsilon k)) :
    ∀ i,mindActivity (G.state t) i ≤ 1/100000 := by
  have hp := phaseTime_nonnegative he.1 (⟨k.val-1,by omega⟩:Fin 10)
  have hS : 0 ≤ t-1/4 := by linarith [ht.1]
  have hst : t-1/4+(1/4:ℝ)=t := by ring
  intro i
  have hinit : |mindActivity (G.state (t-1/4)) i-(0:ℝ)| ≤ 2 := by
    rw [sub_zero,abs_of_nonneg ((G.physical _).1 i)]
    exact (hx _ ⟨hS,by linarith [htH.2]⟩ i).2
  have hh := activity_constant_window_open G i hS (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num [tiny] : 0 ≤ tiny) (by norm_num : (0:ℝ) ≤ 1/1000000)
    (fun s hs ↦ hn s (by rw [hst] at hs; exact ⟨hs.1,hs.2.trans htH.2⟩) _) hinit
    (fun s hs ↦ by
      have hst' : s ∈ Icc 0 H := ⟨hS.trans hs.1.le,by linarith [hs.2,htH.2]⟩
      have ho := offers_off_gap he.1 k hk (t:=s) (by linarith [hs.1,ht.1,he.2])
        (by linarith [hs.2,ht.2])
      simpa only [partnerTarget_values.1 i] using hT s hst' 0 ho i)
  rw [hst,sub_zero,abs_of_nonneg ((G.physical t).1 i)] at hh
  norm_num [tiny] at hh hfast
  linarith

include he hn hx hT honfast in
/-- Each offered action crosses well above the bar inside its actual
positive-width offered interval. -/
theorem partner_on_large (k : Fin 10) {i : Fin 7}
    (hlarge : (49/100:ℝ) ≤ partnerTarget (phaseKind k) i)
    (hH : phaseTime epsilon k+epsilon/2 ≤ H) :
    (48/100 : ℝ) ≤ mindActivity (G.state (phaseTime epsilon k+epsilon/2)) i := by
  have hS := phaseTime_nonnegative he.1 k
  have ht : phaseTime epsilon k+epsilon/2 ∈ Icc 0 H := ⟨add_nonneg hS (div_nonneg he.1.le (by norm_num)),hH⟩
  have hq : partnerTarget (phaseKind k) i ∈ Icc (0:ℝ) 1 := by
    fin_cases k <;> fin_cases i <;> norm_num [phaseKind,partnerTarget,partnerOffer,Fin.sum_univ_succ]
  have hinit : |mindActivity (G.state (phaseTime epsilon k)) i-partnerTarget (phaseKind k) i| ≤ 2 := by
    rw [abs_le]
    have hb := hx _ ⟨hS,by linarith [he.1]⟩ i
    constructor <;> linarith [hb.1,hb.2,hq.1,hq.2]
  have hh := activity_constant_window G i hS (div_nonneg he.1.le (by norm_num))
    (by norm_num [tiny] : 0 ≤ tiny) (by norm_num : (0:ℝ) ≤ 1/1000000)
    (fun s hs ↦ hn s ⟨hs.1,hs.2.trans hH⟩ _) hinit
    (fun s hs ↦ hT s ⟨hS.trans hs.1,hs.2.trans hH⟩ (phaseKind k)
      (offers_on_phase he k ⟨hs.1,by linarith [hs.2,he.1]⟩) i)
  have hb := (abs_le.mp hh).1
  norm_num [tiny] at hb honfast
  linarith

include he hn hT in
theorem partner_on_small (k : Fin 10) {i : Fin 7}
    (hzero : partnerTarget (phaseKind k) i=0)
    (hinit : mindActivity (G.state (phaseTime epsilon k)) i ≤ 1/100000)
    {t : ℝ} (ht : t ∈ Icc (phaseTime epsilon k) (phaseTime epsilon k+epsilon/2))
    (htH : t ≤ H) : mindActivity (G.state t) i ≤ 1/50000 := by
  have hS := phaseTime_nonnegative he.1 k
  have hh := activity_window_error G i (S:=phaseTime epsilon k) (ell:=t-phaseTime epsilon k)
    (q:=0) hS (by linarith [ht.1]) (by norm_num [tiny] : 0 ≤ tiny)
    (by norm_num : (0:ℝ) ≤ 1/1000000)
    (fun s hs ↦ hn s ⟨hs.1,by linarith [hs.2,htH]⟩ _)
    (by simpa only [sub_zero,abs_of_nonneg ((G.physical _).1 i)] using hinit)
    (fun s hs ↦ by
      have hstH : s ∈ Icc 0 H := ⟨hS.trans hs.1,by linarith [hs.2,htH]⟩
      simpa only [hzero] using hT s hstH (phaseKind k)
        (offers_on_phase he k ⟨hs.1,by linarith [hs.2,ht.2,he.1]⟩) i)
  rw [show phaseTime epsilon k+(t-phaseTime epsilon k)=t by ring,
    sub_zero,abs_of_nonneg ((G.physical t).1 i)] at hh
  norm_num [tiny] at hh
  linarith

include he hn hT in
theorem partner_free_activity_gap (k : Fin 10) (hkind : phaseKind k=1)
    (hinit : ∀ i,mindActivity (G.state (phaseTime epsilon k)) i ≤ 1/100000)
    {t : ℝ} (ht : t ∈ Icc (phaseTime epsilon k) (phaseTime epsilon k+epsilon/2))
    (htH : t ≤ H) :
    |mindActivity (G.state t) 0-mindActivity (G.state t) 1| ≤ 1/40000 := by
  have hS := phaseTime_nonnegative he.1 k
  have hh := activity_pair_window G 0 1 (S:=phaseTime epsilon k) (ell:=t-phaseTime epsilon k)
    hS (by linarith [ht.1]) (by norm_num [tiny] : 0 ≤ tiny)
    (by norm_num : (0:ℝ) ≤ 2/1000000)
    (fun s hs i ↦ hn s ⟨hs.1,by linarith [hs.2,htH]⟩ _)
    (show |mindActivity (G.state (phaseTime epsilon k)) 0-
      mindActivity (G.state (phaseTime epsilon k)) 1| ≤ 1/50000 by
      rw [abs_le]; constructor <;> linarith [hinit 0,hinit 1,(G.physical (phaseTime epsilon k)).1 0,(G.physical (phaseTime epsilon k)).1 1])
    (fun s hs ↦ by
      have hstH : s ∈ Icc 0 H := ⟨hS.trans hs.1,by linarith [hs.2,htH]⟩
      have ho := offers_on_phase he k ⟨hs.1,by linarith [hs.2,ht.2,he.1]⟩
      have h0 := hT s hstH (phaseKind k) ho 0
      have h1 := hT s hstH (phaseKind k) ho 1
      rw [hkind] at h0 h1
      rw [partnerTarget_values.2.1] at h0
      have hh := abs_sub_le (G.target 0 s) (partnerTarget 1 0) (G.target 1 s)
      rw [partnerTarget_values.2.1,abs_sub_comm (partnerTarget 1 1)] at hh
      linarith)
  rw [show phaseTime epsilon k+(t-phaseTime epsilon k)=t by ring] at hh
  norm_num [tiny] at hh
  linarith

end
end MindFormal.A695GamesRoles.Learner
