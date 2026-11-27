import MindFormal.Example.A695LogicPaper.TC7PostRows
import MindFormal.Example.A695LogicPaper.TC7ReadTrace
import MindFormal.Example.A695LogicPaper.TC7ReadNative
import MindFormal.Run.A695LogicPaper.TC7CueEndpoint
import MindFormal.Run.A695LogicPaper.TC7ReadArrival

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MindFormal.OmissionTests

/-- Primitive protocol input, the original finite driver bound and the
proved examination error imply the opposite native read outcomes. All
trace preparation, coefficient retention and full-pool margins are
conclusions on the same physical run. -/
theorem native_prepared_read {ε noise : ℝ}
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
    if continued then
      3/20 ≤ G.x (11/10+P.τ+P.L) 0 ∧
        ∀ s∈Icc (11/10+P.τ) (11/10+P.τ+P.L),G.x s 1<3/20
    else
      3/20 ≤ G.x (11/10+P.τ+P.L) 1 ∧
        ∀ s∈Icc (11/10+P.τ) (11/10+P.τ+P.L),G.x s 0<3/20 := by
  let p := (11/10 : ℝ)+P.τ
  let H := p+P.L
  let D := ε*cueGain 0
  have hp : (11/10 : ℝ) ≤ p := by dsimp only [p]; linarith [P.τ_bounds.1]
  have hpH : p ≤ H := by dsimp only [H]; linarith [P.L_bounds.1]
  have hp0 : 0 ≤ p := by linarith
  have hb := P.b_pos.le
  have hb1 : P.b ≤ (1/1000 : ℝ) := P.b_small.trans (min_le_left _ _)
  have hbD : P.b ≤ D/100000000 :=
    P.b_small.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htol := (phase_tolerance_bounds hε).1
  have hD := (phase_tolerance_bounds hε).2
  obtain ⟨hνeq,hlamEq,_,hg,_,_,_,_,_,_⟩ :=
    small_fields P.hν P.hlam ε hε.1 noise G hd
  have hrate : 0<G.data.rate () := by rw [hlamEq]; exact_mod_cast P.hlam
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
  have hr := native_trace_box G (fun l ↦ by cases l; exact hrate) hstartr hx
  have hTcue := native_cue_phase P.hν P.hlam hε.1
    ⟨htol.1,by linarith [htol.2]⟩
    ⟨hp,by dsimp only [p]; linarith [P.τ_bounds.2]⟩ G hd continued hstart
    (fun s hs ↦ hinput s ⟨hs.1,hs.2.trans hpH⟩)
    (fun s hs c ↦ (hnoise s ⟨hs.1,hs.2.trans hpH⟩ c).trans hb1)
  obtain ⟨hentry,hcue,hother⟩ := native_cue_endpoint G 2 (a:=11/10) (τ:=P.τ)
    (η:=phaseTolerance ε) (δ:=phaseTolerance ε) (b:=P.b)
    (by norm_num) P.τ_bounds.1.le ⟨htol.1.le,by linarith [htol.2]⟩
    ⟨htol.1.le,htol.2⟩ ⟨hb,hb1⟩ hg hrate
    (fun s hs i ↦ ⟨hx s ⟨by linarith [hs.1],hs.2.trans hpH⟩ i,
      hr s ⟨by linarith [hs.1],hs.2.trans hpH⟩ i ()⟩)
    (fun s hs i ↦ hnoise s ⟨hs.1,hs.2.trans hpH⟩ (.inr (.inl i)))
    (fun s hs ↦ ⟨by linarith [(hTcue s hs).1],(hTcue s hs).2⟩)
    (by rw [hνeq]; exact P.fast_activity)
    (by rw [hlamEq]; exact P.fast_trace)
  have hentry' (i : Fin 6) : |G.x p i-readInitial i| ≤ D/10 := by
    have h := hentry i
    change |G.x p i-readInitial i| ≤ phaseTolerance ε+2*phaseTolerance ε+4*P.b at h
    dsimp only [phaseTolerance] at h
    linarith
  have hother' (i : Fin 6) (hi : i≠2) : mindTrace (G.state p) i () ≤ 1/1000 := by
    have h := hother i hi
    dsimp only [phaseTolerance] at h
    linarith [hD.2]
  have hres := native_read_residue_zero P.hν P.hlam hε.1 G hd hp0
    (by rw [hlamEq]; exact P.short_read) hcue hother'
    (fun s hs i ↦ hx s ⟨hp0.trans hs.1,hs.2⟩ i)
  have hrows := native_post_instruction_rows hε P G hd continued hstart hcut hinput hnoise
  have hM : 0 ≤ instructionRowCap ε+2 := by
    have h : 0 ≤ instructionRowCap ε := quenchMatrixCap_nonneg
      (by norm_num [writeGain])
      (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1/1000)
      (add_nonneg (instruction_load_nonneg ε) (by norm_num [focusDrive]))
    linarith
  obtain ⟨_,htarget⟩ := native_common_read_tube P.hν P.hlam hε G hd continued hp0
    (b:=P.b) (ρ:=4*readStep) (M:=instructionRowCap ε+2)
    ⟨hb,by linarith [hD.1]⟩
    ⟨by positivity [read_step_bounds.1.1],read_step_bounds.2⟩ hM
    (scaled_instruction_row_cost hε).2 hentry'
    (fun s hs ↦ (hinput s ⟨hp0.trans hs.1.le,hs.2⟩).trans
      (protocol_read continued _ _ _ _ hp hs.1))
    (fun s hs ↦ hres s ⟨hs.1.le,hs.2⟩)
    (fun s hs i ↦ hx s ⟨hp0.trans hs.1,hs.2⟩ i)
    (fun s hs i ↦ hnoise s hs (.inr (.inl i)))
    (fun s hs ↦ (hrows s ⟨hs.1.le,hs.2⟩).1)
    (fun s hs ↦ (hrows s ⟨hs.1.le,hs.2⟩).2.1)
    (fun s hs i hi ↦ ⟨((hrows s ⟨hs.1.le,hs.2⟩).2.2.1 i hi).1,
      ((hrows s ⟨hs.1.le,hs.2⟩).2.2.1 i hi).2.1,
      (by simpa only [neg_div] using ((hrows s ⟨hs.1.le,hs.2⟩).2.2.1 i hi).2.2),
      fun j _ ↦ (hrows s ⟨hs.1.le,hs.2⟩).2.2.2 i j⟩)
  have hloser (i : Fin 6) (hi : i≠2) : G.x p i ≤ D/10 := by
    have h := (abs_le.mp (hentry' i)).2
    simpa only [readInitial,ite_eq_right hi,sub_zero] using h
  have harrival : Real.exp (-G.data.activity.ν*P.L) ≤ D/1000000 := by
    rw [hνeq]
    exact P.arrival
  cases continued
  · exact native_read_arrival G 1 0 hp0 P.L_bounds.1.le hD ⟨hb,hbD⟩
      (hloser 0 (by decide)) (fun s hs i ↦ hnoise s hs (.inr (.inl i)))
      (fun s hs ↦ htarget s hs) harrival
  · exact native_read_arrival G 0 1 hp0 P.L_bounds.1.le hD ⟨hb,hbD⟩
      (hloser 1 (by decide)) (fun s hs i ↦ hnoise s hs (.inr (.inl i)))
      (fun s hs ↦ htarget s hs) harrival

end
end MindFormal.A695LogicPaper.TC7
