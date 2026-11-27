import MindFormal.Example.A695LogicPaper.TC7Protocol
import MindFormal.Example.A695LogicPaper.TC7NativeFields
import MindFormal.Run.A695LogicPaper.TC7NativeSelective

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MindFormal.OmissionTests
open scoped BigOperators

def residueBound (ε : ℝ) : ℝ :=
  ∑ i,|tc7ResidueLevels 1 (1/100) ε (1/2) tc7Levels examinationDrives i|

def instructionLoad (ε : ℝ) : ℝ :=
  10000*(residueBound ε+2+1/1000+(focusDrive : ℝ)+1)

def instructionRowCap (ε : ℝ) : ℝ :=
  quenchMatrixCap (writeGain : ℝ) 2 (1/1000) (instructionLoad ε+(focusDrive : ℝ))

theorem residue_bound_nonneg (ε : ℝ) : 0 ≤ residueBound ε :=
  Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)

theorem instruction_load_nonneg (ε : ℝ) : 0 ≤ instructionLoad ε := by
  unfold instructionLoad
  positivity [residue_bound_nonneg ε,show (0 : ℝ) ≤ (focusDrive : ℝ) by
    norm_num [focusDrive]]

theorem protocol_instruction (continued : Bool) (Q4 Q2 ε ν p : ℝ)
    {t : ℝ} (ht0 : 0<t) (htA : t ≤ 11/10)
    (hct : continued=true → 1<t) :
    protocolInput continued Q4 Q2 ε ν p t=(fun i ↦ if i=4 then Q4 else 0) := by
  funext i
  cases continued <;> simp_all [protocolInput,not_le.mpr ht0,not_le]

theorem protocol_before_instruction_end (continued : Bool) {Q4 : ℝ}
    (h4 : 0 ≤ Q4) (Q2 ε ν p : ℝ) {t : ℝ} (ht : t ≤ 11/10) (i : Fin 6) :
    0 ≤ protocolInput continued Q4 Q2 ε ν p t i ∧
      protocolInput continued Q4 Q2 ε ν p t i ≤ Q4 ∧
      (i≠4 → protocolInput continued Q4 Q2 ε ν p t i=0) := by
  simp only [protocolInput,ht,ite_true]
  split_ifs <;> simp_all

/-- The known instruction makes all other targets quiet. Complete row,
activity and trace enclosures follow from the original native dynamics;
the large instruction load is charged only to its receiving row. -/
theorem native_instruction_phase {ν lam : ℚ} (hν : 0<ν) (hlam : 0<lam)
    {ε noise Q2 p : ℝ} (hε : 0<ε)
    (G : PhysicalGlobalData 6 1 Unit Unit)
    (hd : G.data=(smallInstance hν hlam ε hε noise).drift)
    (continued : Bool)
    (hstart : G.state 0=smallState 0)
    (hinput : ∀ t∈Icc (0 : ℝ) (11/10),
      G.input t=protocolInput continued (instructionLoad ε) Q2 ε (ν : ℝ) p t)
    (hnoise : ∀ t∈Icc (0 : ℝ) (11/10),∀ c,|G.driver t.toNNReal c| ≤ 1/1000) :
    (∀ t∈Icc (0 : ℝ) (11/10),∀ i,G.x t i ≤ 2) ∧
    (∀ t∈Icc (0 : ℝ) (11/10),∀ i,mindTrace (G.state t) i () ≤ 2) ∧
    (∀ t∈Icc (0 : ℝ) (11/10),∀ i j,|G.W t i j| ≤ instructionRowCap ε) ∧
    (∀ t∈Icc (0 : ℝ) (11/10),∀ i,i≠4 → ∀ j,|G.W t i j| ≤ 7) ∧
    (∀ t∈Ioc (if continued then 1 else 0) (11/10),∀ i,i≠4 → G.target i t=0) := by
  obtain ⟨_,hlamEq,hσ,hg,hβ,hgain,hpresence,hψ,he,hres⟩ :=
    small_fields hν hlam ε hε noise G hd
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
  have heb (t : ℝ) (ht : t∈Icc (0 : ℝ) (11/10)) (i : Fin 6) :
      |G.data.drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i)| ≤
        instructionLoad ε+(focusDrive : ℝ) := by
    rw [he,hinput t ht]
    have hu := protocol_before_instruction_end continued (instruction_load_nonneg ε)
      Q2 ε (ν : ℝ) p ht.2 i
    rw [abs_of_nonneg (add_nonneg hu.1 (hpulse t i).1)]
    linarith [hu.2.1,(hpulse t i).2]
  have hex (t : ℝ) (ht : t∈Icc (0 : ℝ) (11/10)) (i : Fin 6) (hi : i≠4) :
      |G.data.drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i)| ≤
        (focusDrive : ℝ) := by
    rw [he,hinput t ht,
      (protocol_before_instruction_end continued (instruction_load_nonneg ε)
        Q2 ε (ν : ℝ) p ht.2 i).2.2 hi,zero_add,
      abs_of_nonneg (hpulse t i).1]
    exact (hpulse t i).2
  obtain ⟨hx,hr,hW⟩ := native_quench_matrix_box G (by norm_num) (by norm_num) hm
    (by norm_num) (add_nonneg (instruction_load_nonneg ε) hd0)
    hstartx hstartr hstartW hnoise hrate hβ hgain hpresence heb
  refine ⟨hx,hr,hW,?_,?_⟩
  · intro t ht i hi j
    have h := native_quench_row_box G i (by norm_num) (by norm_num) hm
      (by norm_num) hd0 (hstartW i) (fun s hs k ↦ hnoise s hs (.inl (i,k)))
      hβ hgain hpresence hx hr (fun s hs ↦ hex s hs i hi) t ht j
    exact h.trans (by norm_num [quenchMatrixCap,writeGain,focusDrive])
  · intro t ht i hi
    have ht0 : 0 ≤ t := by cases continued <;> norm_num at ht <;> linarith [ht.1]
    apply native_quench_targets G (by norm_num) ht0 (by norm_num) hm (by norm_num)
      hd0 (residue_bound_nonneg ε) hε 4 hstartx hstartr hstartW hnoise
      hrate hβ hgain hpresence hσ hg hψ
      (fun s _ j ↦ by rw [hres]; exact (controlledResidue_spec ε).2.2.2.2.1 _)
      heb
      (fun s hs ↦ by
        rw [he,hinput s ⟨ht0.trans hs.1,hs.2⟩,
          protocol_instruction continued _ _ _ _ _ (by
            cases continued <;> norm_num at ht <;> linarith [ht.1,hs.1]) hs.2
            (by intro hc; subst continued; norm_num at ht; linarith [ht.1,hs.1])]
        simp only [ite_true]
        change instructionLoad ε ≤ instructionLoad ε+G.pulse s 4*(focusDrive : ℝ)
        linarith [(hpulse s 4).1])
      (fun s hs j hj ↦ by
        have h := hex s ⟨ht0.trans hs.1,hs.2⟩ j hj
        exact (le_abs_self _).trans h)
      t ⟨le_rfl,ht.2⟩ i hi

end
end MindFormal.A695LogicPaper.TC7
