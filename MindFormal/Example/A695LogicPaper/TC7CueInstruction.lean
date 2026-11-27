import MindFormal.Example.A695LogicPaper.TC7Instruction

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MindFormal.OmissionTests

def cueLoad (ε η : ℝ) : ℝ := precisionLoad 2 (1/1000) (focusDrive : ℝ)
  (residueBound ε) (instructionRowCap ε) (instructionLoad ε) ε η

theorem cue_load_budget {ε η : ℝ} (hε : 0<ε) (hη : 0<η) :
    0 ≤ cueLoad ε η ∧ instructionLoad ε ≤ cueLoad ε η ∧
      1+6*ε*((focusDrive : ℝ)+residueBound ε+12*instructionRowCap ε) ≤
        η*ε*(cueLoad ε η-residueBound ε-
          12*quenchMatrixCap (writeGain : ℝ) 2 (1/1000)
            (cueLoad ε η+(focusDrive : ℝ))) := by
  have hMc : 0 ≤ instructionRowCap ε := quenchMatrixCap_nonneg
    (by norm_num [writeGain]) (by norm_num) (by norm_num)
    (add_nonneg (instruction_load_nonneg ε) (by norm_num [focusDrive]))
  exact precisionLoad_budget (by norm_num [writeGain]) (by norm_num) (by norm_num)
    (by norm_num [focusDrive]) (residue_bound_nonneg ε) hMc
    (instruction_load_nonneg ε) hε hη

theorem protocol_cue (continued : Bool) (Q4 Q2 ε ν : ℝ)
    {p t : ℝ} (ht : t∈Ioc (11/10 : ℝ) p) :
    protocolInput continued Q4 Q2 ε ν p t=(fun i ↦ if i=2 then Q2 else 0) := by
  funext i
  have ht0 : ¬t ≤ 0 := by linarith [ht.1]
  have ht1 : ¬t ≤ 1 := by linarith [ht.1]
  simp [protocolInput,ht0,ht1,not_le.mpr ht.1,ht.2]

theorem protocol_before_read (continued : Bool) {Q4 Q2 : ℝ}
    (h4 : 0 ≤ Q4) (h42 : Q4 ≤ Q2) (ε ν : ℝ)
    {p t : ℝ} (ht : t ≤ p) (i : Fin 6) :
    0 ≤ protocolInput continued Q4 Q2 ε ν p t i ∧
      protocolInput continued Q4 Q2 ε ν p t i ≤ Q2 ∧
      (i≠2 → protocolInput continued Q4 Q2 ε ν p t i ≤ Q4) := by
  simp only [protocolInput,ht,ite_true]
  split_ifs <;> simp_all
  all_goals linarith

/-- A precise cue instruction follows from its finite paid load on the
same native run, with the prior instruction row retained as a rival. -/
theorem native_cue_phase {ν lam : ℚ} (hν : 0<ν) (hlam : 0<lam)
    {ε noise η p : ℝ} (hε : 0<ε) (hη : η∈Ioc (0 : ℝ) (1/100))
    (hp : p∈Icc (11/10 : ℝ) 2) (G : PhysicalGlobalData 6 1 Unit Unit)
    (hd : G.data=(smallInstance hν hlam ε hε noise).drift)
    (continued : Bool) (hstart : G.state 0=smallState 0)
    (hinput : ∀ t∈Icc (0 : ℝ) p,G.input t=
      protocolInput continued (instructionLoad ε) (cueLoad ε η) ε (ν : ℝ) p t)
    (hnoise : ∀ t∈Icc (0 : ℝ) p,∀ c,|G.driver t.toNNReal c| ≤ 1/1000) :
    ∀ t∈Ioc (11/10 : ℝ) p,1-(1/100 : ℝ)-η ≤ G.target 2 t ∧
      ∀ i,i≠2 → G.target i t=0 := by
  obtain ⟨_,hlamEq,hσ,hg,hβ,hgain,hpresence,hψ,he,hres⟩ :=
    small_fields hν hlam ε hε noise G hd
  obtain ⟨hQ,h42,hpaid⟩ := cue_load_budget hε hη.1
  have hm : (writeGain : ℝ)∈Icc (0 : ℝ) (1/1000000) := by norm_num [writeGain]
  have hd0 : 0 ≤ (focusDrive : ℝ) := by norm_num [focusDrive]
  have hrate : 0<G.data.rate () := by rw [hlamEq]; exact_mod_cast hlam
  have hstartx (i : Fin 6) : mindActivity (G.state 0) i ≤ 1 := by
    rw [hstart]
    change tc7Levels i ≤ 1
    fin_cases i <;> norm_num [tc7Levels]
  have hstartr (i : Fin 6) : mindTrace (G.state 0) i () ≤ 2 := by
    rw [hstart]
    change tc7Levels i ≤ 2
    fin_cases i <;> norm_num [tc7Levels]
  have hstartW (i j : Fin 6) : |mindRelation (G.state 0) i j| ≤ 2 := by
    rw [hstart]
    exact small_state_matrix_bound (le_refl (0 : ℝ)) i j
  have hpulse (t : ℝ) (i : Fin 6) :
      0 ≤ G.pulse t i*(focusDrive : ℝ) ∧
        G.pulse t i*(focusDrive : ℝ) ≤ (focusDrive : ℝ) := by
    rcases G.pulse_mem t i with h | h <;> rw [h] <;> norm_num [focusDrive]
  have heb (t : ℝ) (ht : t∈Icc (0 : ℝ) p) (i : Fin 6) :
      |G.data.drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i)| ≤
        cueLoad ε η+(focusDrive : ℝ) := by
    rw [he,hinput t ht]
    have hu := protocol_before_read continued (instruction_load_nonneg ε) h42
      ε (ν : ℝ) ht.2 i
    rw [abs_of_nonneg (add_nonneg hu.1 (hpulse t i).1)]
    linarith [hu.2.1,(hpulse t i).2]
  have hex (t : ℝ) (ht : t∈Icc (0 : ℝ) p) (i : Fin 6) (hi : i≠2) :
      |G.data.drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i)| ≤
        instructionLoad ε+(focusDrive : ℝ) := by
    rw [he,hinput t ht]
    have hu := protocol_before_read continued (instruction_load_nonneg ε) h42
      ε (ν : ℝ) ht.2 i
    rw [abs_of_nonneg (add_nonneg hu.1 (hpulse t i).1)]
    linarith [hu.2.2 hi,(hpulse t i).2]
  intro t ht
  have ht0 : 0 ≤ t := by linarith [ht.1]
  apply native_selective_quench G 2 ⟨by linarith [hp.1],hp.2⟩ ht0
    (by norm_num) hm (by norm_num) hQ
    (add_nonneg (instruction_load_nonneg ε) hd0) hd0 (residue_bound_nonneg ε)
    hε ⟨hη.1.le,hη.2⟩ hstartx hstartr hstartW hnoise hrate hβ hgain hpresence
    hσ hg hψ (fun s _ j ↦ by rw [hres]; exact (controlledResidue_spec ε).2.2.2.2.1 _)
    heb hex
    (fun s hs ↦ by
      rw [he,hinput s ⟨ht0.trans hs.1,hs.2⟩,
        protocol_cue continued _ _ _ _ ⟨ht.1.trans_le hs.1,hs.2⟩]
      simp only [ite_true]
      linarith [(hpulse s 2).1])
    (fun s hs i hi ↦ by
      rw [he,hinput s ⟨ht0.trans hs.1,hs.2⟩,
        protocol_cue continued _ _ _ _ ⟨ht.1.trans_le hs.1,hs.2⟩]
      simpa only [ite_eq_right hi,zero_add] using (hpulse s i).2)
    hpaid t ⟨le_rfl,ht.2⟩

end
end MindFormal.A695LogicPaper.TC7
