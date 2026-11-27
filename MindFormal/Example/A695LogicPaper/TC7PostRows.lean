import MindFormal.Example.A695LogicPaper.TC7InstructionRetention
import MindFormal.Run.A695LogicPaper.TC7ShortRow

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MindFormal.OmissionTests

theorem protocol_control_bound (continued : Bool) {Q4 Q2 ε ν : ℝ}
    (h4 : 0 ≤ Q4) (h42 : Q4 ≤ Q2) (hε : ε∈Ioc (0 : ℝ) (1/100))
    (hν : 0 ≤ ν) (p t : ℝ) (i : Fin 6) :
    protocolInput continued Q4 Q2 ε ν p t i ≤ Q2+9/ε+24 := by
  have h2 : 0 ≤ Q2 := h4.trans h42
  have h9 : 0<9/ε := div_pos (by norm_num) hε.1
  unfold protocolInput
  split_ifs
  all_goals first | linarith | linarith [(calibrated_read_bounds hε hν p t i).1]

/-- The two short native phases retain every active coefficient needed
by the common read. Both full writers and the original row drivers are
charged; the auxiliary instruction row keeps its actual finite bound. -/
theorem native_post_instruction_rows {ε noise : ℝ}
    (hε : ε∈Ioc (0 : ℝ) (1/10000000000)) (P : FiniteReadPlan ε)
    (G : PhysicalGlobalData 6 1 Unit Unit)
    (hd : G.data=(smallInstance P.hν P.hlam ε hε.1 noise).drift)
    (continued : Bool) (hstart : G.state 0=smallState 0)
    (hcut : ∀ i j,|G.W (examinationCut continued) i j-
      mindRelation (smallState (examinationCut continued)) i j| ≤ readStep)
    (hinput : ∀ t∈Icc (0 : ℝ) (11/10+P.τ+P.L),G.input t=
      protocolInput continued (instructionLoad ε) (cueLoad ε (phaseTolerance ε))
        ε (P.ν : ℝ) (11/10+P.τ) t)
    (hnoise : ∀ t∈Icc (0 : ℝ) (11/10+P.τ+P.L),∀ c,
      |G.driver t.toNNReal c| ≤ P.b) :
    ∀ t∈Icc (11/10+P.τ) (11/10+P.τ+P.L),
      (∀ i : Fin 6,i.val<3 → ∀ j,|G.W t i j| ≤ 8) ∧
      (∀ i : Fin 6,i.val<3 → ∀ j : Fin 6,j.val<3 →
        |G.W t i j-armRow continued i j| ≤ 4*readStep) ∧
      (∀ i : Fin 6,3 ≤ i.val →
        G.W t i 0 ≤ 13/100 ∧ G.W t i 1 ≤ 13/100 ∧ G.W t i 2 ≤ -(3/4 : ℝ)) ∧
      (∀ i j,|G.W t i j| ≤ instructionRowCap ε+2) := by
  let p := (11/10 : ℝ)+P.τ
  let H := p+P.L
  have hp : (11/10 : ℝ) ≤ p := by dsimp only [p]; linarith [P.τ_bounds.1]
  have hpH : p ≤ H := by dsimp only [H]; linarith [P.L_bounds.1]
  have hAH : (11/10 : ℝ) ≤ H := hp.trans hpH
  have hinA (s : ℝ) (hs : s∈Icc (0 : ℝ) (11/10)) : s∈Icc (0 : ℝ) H :=
    ⟨hs.1,hs.2.trans hAH⟩
  obtain ⟨hAr,hAa,hAW,hA7⟩ := native_instruction_retention hε.1 P G hd continued
    hstart hcut (fun s hs ↦ hinput s (hinA s hs))
    (fun s hs ↦ hnoise s (hinA s hs))
  obtain ⟨_,hlamEq,_,_,hβ,hgain,hpresence,_,he,_⟩ :=
    small_fields P.hν P.hlam ε hε.1 noise G hd
  have hb := P.b_pos.le
  have hb1 : P.b ≤ (1/1000 : ℝ) := P.b_small.trans (min_le_left _ _)
  have hM : 0 ≤ instructionRowCap ε := quenchMatrixCap_nonneg
    (by norm_num [writeGain]) (by norm_num) (by norm_num)
    (add_nonneg (instruction_load_nonneg ε) (by norm_num [focusDrive]))
  have htol := (phase_tolerance_bounds hε).1.1
  obtain ⟨hQ,h42,_⟩ := cue_load_budget hε.1 htol
  have hs := read_step_bounds.1
  have hstartx (i : Fin 6) : mindActivity (G.state 0) i ≤ 1 := by
    rw [hstart]
    change tc7Levels i ≤ 1
    fin_cases i <;> norm_num [tc7Levels]
  have hstartr (i : Fin 6) (l : Unit) : mindTrace (G.state 0) i l ≤ 2 := by
    rw [hstart]
    cases l
    change tc7Levels i ≤ 2
    fin_cases i <;> norm_num [tc7Levels]
  have hx := native_activity_box G hb (by linarith) hstartx
    (fun s hs i ↦ hnoise s hs (.inr (.inl i)))
  have hr := native_trace_box G (fun l ↦ by cases l; rw [hlamEq]; exact_mod_cast P.hlam)
    hstartr hx
  have hpulse (s : ℝ) (i : Fin 6) :
      0 ≤ G.pulse s i*(focusDrive : ℝ) ∧
        G.pulse s i*(focusDrive : ℝ) ≤ (focusDrive : ℝ) := by
    rcases G.pulse_mem s i with h | h <;> rw [h] <;> norm_num [focusDrive]
  have hdriveCue (s : ℝ) (hsp : s ≤ p) (hsH : s∈Icc (0 : ℝ) H) (i : Fin 6) :
      |G.data.drive (G.input s i) (G.pulse s i) (mindValue (G.state s) i)| ≤
        cueLoad ε (phaseTolerance ε)+(focusDrive : ℝ) := by
    rw [he,hinput s hsH]
    have hu := protocol_before_read continued (instruction_load_nonneg ε) h42
      ε (P.ν : ℝ) hsp i
    rw [abs_of_nonneg (add_nonneg hu.1 (hpulse s i).1)]
    linarith [hu.2.1,(hpulse s i).2]
  have hcue (i j : Fin 6) (s : ℝ) (hs : s∈Icc (11/10 : ℝ) p) :
      |G.W s i j-G.W (11/10) i j|<readStep := by
    have h := native_short_row_tube G i (a:=11/10) (H:=P.τ)
      (m:=(writeGain : ℝ)) (M:=instructionRowCap ε)
      (E:=cueLoad ε (phaseTolerance ε)+(focusDrive : ℝ)) (b:=P.b) (ρ:=readStep)
      (by norm_num) P.τ_bounds.1.le (by norm_num [writeGain]) hM
      (add_nonneg hQ (by norm_num [focusDrive])) read_step_bounds.1.1
      P.cue_write_paid hβ hgain hpresence (hAW i)
      (fun z hz k ↦ hx z ⟨by linarith [hz.1],hz.2.trans hpH⟩ k)
      (fun z hz k ↦ hr z ⟨by linarith [hz.1],hz.2.trans hpH⟩ k ())
      (fun z hz ↦ hdriveCue z hz.2 ⟨by linarith [hz.1],hz.2.trans hpH⟩ i)
      (fun z hz k ↦ hnoise z ⟨hz.1,hz.2.trans hpH⟩ (.inl (i,k)))
      (s-11/10) ⟨by linarith [hs.1],by dsimp only [p] at hs; linarith [hs.2]⟩ j
    simpa only [add_sub_cancel] using h
  have hWp (i j : Fin 6) : |G.W p i j| ≤ instructionRowCap ε+1 := by
    have h := abs_sub_le (G.W p i j) (G.W (11/10) i j) 0
    simp only [sub_zero] at h
    linarith [hcue i j p ⟨hp,le_rfl⟩,hAW i j,hs.2]
  have hdriveRead (s : ℝ) (hsH : s∈Icc (0 : ℝ) H) (i : Fin 6) :
      |G.data.drive (G.input s i) (G.pulse s i) (mindValue (G.state s) i)| ≤
        cueLoad ε (phaseTolerance ε)+9/ε+24+(focusDrive : ℝ) := by
    rw [he,hinput s hsH]
    have hu := protocol_nonnegative continued (instruction_load_nonneg ε) hQ
      ε (P.ν : ℝ) p s i
    rw [abs_of_nonneg (add_nonneg hu (hpulse s i).1)]
    have h := protocol_control_bound continued (instruction_load_nonneg ε) h42
      ⟨hε.1,by linarith [hε.2]⟩ (Rat.cast_pos.mpr P.hν).le p s i
    linarith [(hpulse s i).2]
  have hread (i j : Fin 6) (s : ℝ) (hsr : s∈Icc p H) :
      |G.W s i j-G.W p i j|<readStep := by
    have h := native_short_row_tube G i (a:=p) (H:=P.L)
      (m:=(writeGain : ℝ)) (M:=instructionRowCap ε+1)
      (E:=cueLoad ε (phaseTolerance ε)+9/ε+24+(focusDrive : ℝ))
      (b:=P.b) (ρ:=readStep) (by linarith) P.L_bounds.1.le
      (by norm_num [writeGain]) (by positivity)
      (by positivity [hε.1,show 0 ≤ (focusDrive : ℝ) by norm_num [focusDrive]])
      hs.1 P.read_write_paid hβ hgain hpresence (hWp i)
      (fun z hz k ↦ hx z ⟨by linarith [hz.1],hz.2⟩ k)
      (fun z hz k ↦ hr z ⟨by linarith [hz.1],hz.2⟩ k ())
      (fun z hz ↦ hdriveRead z ⟨by linarith [hz.1],hz.2⟩ i)
      (fun z hz k ↦ hnoise z hz (.inl (i,k)))
      (s-p) ⟨by linarith [hsr.1],by dsimp only [H] at hsr; linarith [hsr.2]⟩ j
    simpa only [add_sub_cancel] using h
  intro t ht
  have hmove (i j : Fin 6) : |G.W t i j-G.W (11/10) i j|<2*readStep := by
    have h := abs_sub_le (G.W t i j) (G.W p i j) (G.W (11/10) i j)
    linarith [hread i j t ht,hcue i j p ⟨hp,le_rfl⟩]
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi j
    have h := abs_sub_le (G.W t i j) (G.W (11/10) i j) 0
    simp only [sub_zero] at h
    linarith [hmove i j,hA7 i hi j,hs.2]
  · intro i hi j hj
    have h := abs_sub_le (G.W t i j) (G.W (11/10) i j) (armRow continued i j)
    linarith [hmove i j,hAr i hi j hj]
  · intro i hi
    have href : mindRelation (smallState (examinationCut continued)) i 0 ≤ 3/25 ∧
        mindRelation (smallState (examinationCut continued)) i 1 ≤ 3/25 ∧
        mindRelation (smallState (examinationCut continued)) i 2 ≤
          -(4/5 : ℝ)+(writeGain : ℝ) := by
      cases continued
      · simpa only [examinationCut,Bool.false_eq_true,ite_false] using
          (show mindRelation (smallState 0) i 0 ≤ 3/25 ∧
            mindRelation (smallState 0) i 1 ≤ 3/25 ∧
            mindRelation (smallState 0) i 2 ≤ -(4/5 : ℝ)+(writeGain : ℝ) from
            ⟨(auxiliary_start_coefficients i hi).1,
              (auxiliary_start_coefficients i hi).2.1,by
                linarith [(auxiliary_start_coefficients i hi).2.2,
                  show 0 ≤ (writeGain : ℝ) by norm_num [writeGain]]⟩)
      · simpa only [examinationCut,ite_true] using reference_auxiliary_active i hi
    have hc (j : Fin 6) (hj : j.val<3) :
        G.W t i j-mindRelation (smallState (examinationCut continued)) i j ≤
          3*readStep+1/1000 := by
      have htri := abs_sub_le (G.W t i j) (G.W (11/10) i j)
        (mindRelation (smallState (examinationCut continued)) i j)
      have hab := le_abs_self (G.W t i j-
        mindRelation (smallState (examinationCut continued)) i j)
      linarith [hmove i j,hAa i hi j hj]
    refine ⟨by linarith [hc 0 (by decide),href.1,hs.2],
      by linarith [hc 1 (by decide),href.2.1,hs.2],?_⟩
    have hm : (writeGain : ℝ) ≤ 1/1000 := by norm_num [writeGain]
    linarith [hc 2 (by decide),href.2.2,hs.2]
  · intro i j
    have h := abs_sub_le (G.W t i j) (G.W (11/10) i j) 0
    simp only [sub_zero] at h
    linarith [hmove i j,hAW i j,hs.2]

end
end MindFormal.A695LogicPaper.TC7
