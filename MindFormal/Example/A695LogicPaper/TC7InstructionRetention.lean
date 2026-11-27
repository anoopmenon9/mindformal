import MindFormal.Example.A695LogicPaper.TC7PlanBills
import MindFormal.Example.A695LogicPaper.TC7ReferenceRows
import MindFormal.Run.A695LogicPaper.TC7QuietPhaseBill
import MindFormal.Run.A695LogicPaper.TC7DrivenBill

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MindFormal.OmissionTests

def examinationCut (continued : Bool) : ℝ := if continued then 1 else 0

/-- Both actual instruction arms retain the response cue gains. The
instruction receiver's auxiliary row pays its own drive and entering
loss; all full rows remain bounded on the original native run. -/
theorem native_instruction_retention {ε noise : ℝ}
    (hε : 0<ε) (P : FiniteReadPlan ε) (G : PhysicalGlobalData 6 1 Unit Unit)
    (hd : G.data=(smallInstance P.hν P.hlam ε hε noise).drift)
    (continued : Bool) (hstart : G.state 0=smallState 0)
    (hcut : ∀ i j,|G.W (examinationCut continued) i j-
      mindRelation (smallState (examinationCut continued)) i j| ≤ readStep)
    (hinput : ∀ t∈Icc (0 : ℝ) (11/10),G.input t=
      protocolInput continued (instructionLoad ε) (cueLoad ε (phaseTolerance ε))
        ε (P.ν : ℝ) (11/10+P.τ) t)
    (hnoise : ∀ t∈Icc (0 : ℝ) (11/10),∀ c,|G.driver t.toNNReal c| ≤ P.b) :
    (∀ i : Fin 6,i.val<3 → ∀ j : Fin 6,j.val<3 →
      |G.W (11/10) i j-armRow continued i j| ≤ 2*readStep) ∧
    (∀ i : Fin 6,3 ≤ i.val → ∀ j : Fin 6,j.val<3 →
      |G.W (11/10) i j-mindRelation
        (smallState (examinationCut continued)) i j| ≤ readStep+1/1000) ∧
    (∀ i j,|G.W (11/10) i j| ≤ instructionRowCap ε) ∧
    (∀ i : Fin 6,i.val<3 → ∀ j,|G.W (11/10) i j| ≤ 7) := by
  let a := examinationCut continued
  have ha : 0 ≤ a := by cases continued <;> norm_num [a,examinationCut]
  have haA : a ≤ (11/10 : ℝ) := by cases continued <;> norm_num [a,examinationCut]
  have ht : (11/10 : ℝ)-a∈Icc (0 : ℝ) (11/10) := ⟨by linarith,by linarith⟩
  have hb0 := P.b_pos.le
  have hb1 : P.b ≤ (1/1000 : ℝ) := P.b_small.trans (min_le_left _ _)
  obtain ⟨hx,hr,hW,hWr,hquiet⟩ := native_instruction_phase P.hν P.hlam hε G hd
    continued hstart hinput (fun t ht c ↦ (hnoise t ht c).trans hb1)
  obtain ⟨hνeq,hlamEq,_,_,hβ,hgain,hpresence,_,he,_⟩ :=
    small_fields P.hν P.hlam ε hε noise G hd
  have hm : 0 ≤ (writeGain : ℝ) := by norm_num [writeGain]
  have hd0 : 0 ≤ (focusDrive : ℝ) := by norm_num [focusDrive]
  have hrate : 0<G.data.rate () := by rw [hlamEq]; exact_mod_cast P.hlam
  have hMc : 0 ≤ instructionRowCap ε := quenchMatrixCap_nonneg hm
    (by norm_num) (by norm_num) (add_nonneg (instruction_load_nonneg ε) hd0)
  have hWa (i j : Fin 6) : |G.W a i j| ≤ 3 := by
    have h := abs_sub_le (G.W a i j) (mindRelation (smallState a) i j) 0
    simp only [sub_zero] at h
    have hr := small_state_matrix_bound ha i j
    have hc := hcut i j
    change |G.W a i j-mindRelation (smallState a) i j| ≤ readStep at hc
    linarith [read_step_bounds.1.2]
  have hpulse (t : ℝ) (i : Fin 6) :
      0 ≤ G.pulse t i*(focusDrive : ℝ) ∧
        G.pulse t i*(focusDrive : ℝ) ≤ (focusDrive : ℝ) := by
    rcases G.pulse_mem t i with h | h <;> rw [h] <;> norm_num [focusDrive]
  have hdrive (s : ℝ) (hs : s∈Icc (0 : ℝ) (11/10)) (i : Fin 6) :
      |G.data.drive (G.input s i) (G.pulse s i) (mindValue (G.state s) i)| ≤
        instructionLoad ε+(focusDrive : ℝ) := by
    rw [he,hinput s hs]
    have hu := protocol_before_instruction_end continued (instruction_load_nonneg ε)
      (cueLoad ε (phaseTolerance ε)) ε (P.ν : ℝ) (11/10+P.τ) hs.2 i
    rw [abs_of_nonneg (add_nonneg hu.1 (hpulse s i).1)]
    linarith [hu.2.1,(hpulse s i).2]
  have hdriveQuiet (s : ℝ) (hs : s∈Icc (0 : ℝ) (11/10)) (i : Fin 6)
      (hi : i.val<3) :
      |G.data.drive (G.input s i) (G.pulse s i) (mindValue (G.state s) i)| ≤
        (focusDrive : ℝ) := by
    have hi4 : i≠4 := by intro h; subst i; norm_num at hi
    rw [he,hinput s hs,
      (protocol_before_instruction_end continued (instruction_load_nonneg ε)
        (cueLoad ε (phaseTolerance ε)) ε (P.ν : ℝ) (11/10+P.τ) hs.2 i).2.2 hi4,
      zero_add,abs_of_nonneg (hpulse s i).1]
    exact (hpulse s i).2
  have hquiet' (i : Fin 6) (hi : i.val<3) (s : ℝ) (hs : s∈Ioc a (11/10)) :
      G.target i s=0 := by
    exact hquiet s hs i (by intro h; subst i; norm_num at hi)
  have hwindow (s : ℝ) (hs : s∈Icc a (a+(11/10-a))) : s∈Icc (0 : ℝ) (11/10) :=
    ⟨ha.trans hs.1,by linarith [hs.2]⟩
  have hqmove (i j : Fin 6) (hi : i.val<3) (hj : j.val<3) :
      |G.W (11/10) i j-G.W a i j| ≤ readStep := by
    have h := native_quiet_phase_bill G i j (a:=a) (t:=11/10-a)
      (m:=(writeGain : ℝ)) (M:=7) (E:=(focusDrive : ℝ)) (b:=P.b)
      ha ht.1 hm (by norm_num) hb0 hd0 hrate
      hβ hgain (hpresence j) (fun s hs ↦ hx s (hwindow s hs))
      (hr a ⟨ha,haA⟩ j)
      (fun s hs k ↦ hWr s (hwindow s hs) i (by intro h; subst i; norm_num at hi) k)
      (fun s hs ↦ hdriveQuiet s (hwindow s hs) i hi)
      (fun s hs c ↦ hnoise s ⟨hs.1,by linarith [hs.2]⟩ c)
      (fun s hs ↦ hquiet' j hj s ⟨hs.1,by linarith [hs.2]⟩)
      (fun s hs ↦ hquiet' i hi s ⟨hs.1,by linarith [hs.2]⟩)
    rw [add_sub_cancel,hνeq,hlamEq] at h
    have hpaid := quiet_bill_paid P ht (hWa i j)
    nlinarith
  have hamove (i j : Fin 6) (hj : j.val<3) :
      |G.W (11/10) i j-G.W a i j| ≤ (1/1000 : ℝ) := by
    have h := native_driven_quiet_source_bill G i j (a:=a) (t:=11/10-a)
      (m:=(writeGain : ℝ)) (M:=instructionRowCap ε)
      (E:=instructionLoad ε+(focusDrive : ℝ)) (b:=P.b) (K:=3) ha ht.1 hm hMc hb0
      (add_nonneg (instruction_load_nonneg ε) hd0) hrate hβ hgain (hpresence j)
      (fun s hs ↦ hx s (hwindow s hs)) (hr a ⟨ha,haA⟩ j) (hWa i j)
      (fun s hs ↦ hW s (hwindow s hs) i) (fun s hs ↦ hdrive s (hwindow s hs) i)
      (fun s hs c ↦ hnoise s ⟨hs.1,by linarith [hs.2]⟩ c)
      (fun s hs ↦ hquiet' j hj s ⟨hs.1,by linarith [hs.2]⟩)
    rw [add_sub_cancel,hνeq,hlamEq] at h
    have hpaid := auxiliary_bill_paid P hε ht
    nlinarith
  refine ⟨?_,?_,hW (11/10) ⟨by norm_num,le_rfl⟩,?_⟩
  · intro i hi j hj
    have hRef : mindRelation (smallState a) i j=armRow continued i j := by
      cases continued
      · simp [a,examinationCut,armRow]
      · exact small_reference_active i j hj
    have htri := abs_sub_le (G.W (11/10) i j) (G.W a i j) (armRow continued i j)
    have hc := hcut i j
    change |G.W a i j-mindRelation (smallState a) i j| ≤ readStep at hc
    rw [hRef] at hc
    linarith [hqmove i j hi hj]
  · intro i _ j hj
    have htri := abs_sub_le (G.W (11/10) i j) (G.W a i j)
      (mindRelation (smallState a) i j)
    linarith [hamove i j hj,hcut i j]
  · intro i hi j
    exact hWr (11/10) ⟨by norm_num,le_rfl⟩ i (by intro h; subst i; norm_num at hi) j

end
end MindFormal.A695LogicPaper.TC7
