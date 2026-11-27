import MindFormal.Example.A695LogicPaper.TC7InstructionRetention
import MindFormal.Run.A695LogicPaper.TC7QuietOutput

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MindFormal.OmissionTests

/-- The actual released response search has no output before the common
read. Examination closeness is converted to strict output exclusions;
the two native instructions then keep both response targets quiet. -/
theorem native_before_read {ε noise : ℝ}
    (hε : ε∈Ioc (0 : ℝ) (1/10000000000)) (P : FiniteReadPlan ε)
    (G : PhysicalGlobalData 6 1 Unit Unit)
    (hd : G.data=(smallInstance P.hν P.hlam ε hε.1 noise).drift)
    (continued : Bool) (hstart : G.state 0=smallState 0)
    (hexam : ∀ s∈Icc (0 : ℝ) (examinationCut continued),∀ i,
      |G.x s i-tc7Levels i| ≤ 1/1000)
    (hinput : ∀ t∈Icc (0 : ℝ) (11/10+P.τ),G.input t=
      protocolInput continued (instructionLoad ε) (cueLoad ε (phaseTolerance ε))
        ε (P.ν : ℝ) (11/10+P.τ) t)
    (hnoise : ∀ t∈Icc (0 : ℝ) (11/10+P.τ),∀ c,
      |G.driver t.toNNReal c| ≤ P.b) :
    ∀ s∈Ico (0 : ℝ) (11/10+P.τ),∀ i : Fin 6,i.val<2 → G.x s i<3/20 := by
  let a := examinationCut continued
  let p := (11/10 : ℝ)+P.τ
  have ha : 0 ≤ a := by cases continued <;> norm_num [a,examinationCut]
  have haA : a ≤ (11/10 : ℝ) := by cases continued <;> norm_num [a,examinationCut]
  have hp : (11/10 : ℝ) ≤ p := by dsimp only [p]; linarith [P.τ_bounds.1]
  have hp2 : p ≤ 2 := by dsimp only [p]; linarith [P.τ_bounds.2]
  have hb1 : P.b ≤ (1/1000 : ℝ) := P.b_small.trans (min_le_left _ _)
  have htol := (phase_tolerance_bounds hε).1
  obtain ⟨_,_,_,_,hquiet⟩ := native_instruction_phase P.hν P.hlam hε.1 G hd
    continued hstart (fun s hs ↦ hinput s ⟨hs.1,hs.2.trans hp⟩)
    (fun s hs c ↦ (hnoise s ⟨hs.1,hs.2.trans hp⟩ c).trans hb1)
  have hcue := native_cue_phase P.hν P.hlam hε.1
    ⟨htol.1,by linarith [htol.2]⟩ ⟨hp,hp2⟩ G hd continued hstart hinput
    (fun s hs c ↦ (hnoise s hs c).trans hb1)
  have hT (i : Fin 6) (hi : i.val<2) (s : ℝ) (hs : s∈Ioc a p) : G.target i s=0 := by
    by_cases hsA : s ≤ 11/10
    · exact hquiet s ⟨hs.1,hsA⟩ i (by intro h; subst i; norm_num at hi)
    · exact (hcue s ⟨lt_of_not_ge hsA,hs.2⟩).2 i
        (by intro h; subst i; norm_num at hi)
  have hlevels (i : Fin 6) : tc7Levels i ≤ 3/25 := by
    fin_cases i <;> norm_num [tc7Levels]
  intro s hs i hi
  by_cases hsa : s ≤ a
  · have h := (abs_le.mp (hexam s ⟨hs.1,hsa⟩ i)).2
    linarith [hlevels i]
  · have h := native_quiet_output_bound G i ha P.b_pos.le (hT i hi)
      (fun z hz ↦ hnoise z hz (.inr (.inl i))) s ⟨le_of_lt (lt_of_not_ge hsa),hs.2.le⟩
    have hentry := (abs_le.mp (hexam a ⟨ha,le_rfl⟩ i)).2
    linarith [hlevels i]

end
end MindFormal.A695LogicPaper.TC7
