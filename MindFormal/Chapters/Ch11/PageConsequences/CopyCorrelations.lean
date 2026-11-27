import MindFormal.Example.PageBankResult
import MindFormal.Chapters.Ch11.PageConsequences.ChainNumbers
set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.PageConsequences
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- Two 00 gates write different marks, neither of which is a later operand.
Their actual acts still advance the bank and its sensory amplitude. -/
def copyProgram : PageBank.Program 4 2 where
  initial := fun _ ↦ false
  gates := fun j ↦ (0,1,if j=0 then 2 else 3)

def alterLabels (error : Fin 3 → Bool) (l : Fin 3 → Fin 3 ⊕ Unit) (j : Fin 3) : Fin 3 ⊕ Unit :=
  match l j with
  | .inr u => .inr u
  | .inl i => .inl (if error j then (if i=2 then 0 else 2) else i)

/-- These are literal world-copy errors: changing a written result changes
no operand of this program. The strict-past router, including missing acts,
therefore offers exactly the same input for every finite history. -/
theorem copying_input_invariant (error : Fin 3 → Bool) (l : Fin 3 → Fin 3 ⊕ Unit) :
    PageBank.mode copyProgram (alterLabels error l)=PageBank.mode copyProgram l := by
  have hlist : List.finRange 2=[0,1] := rfl
  cases h0 : l 0 with
  | inr u => simp [PageBank.mode,alterLabels,h0]
  | inl i =>
    cases h1 : l 1 with
    | inr u => simp [PageBank.mode,alterLabels,h0,hlist,PageBank.route,h1,copyProgram]
    | inl j =>
      cases h2 : l 2 with
      | inr u => simp [PageBank.mode,alterLabels,h0,hlist,PageBank.route,h1,h2,copyProgram]
      | inl k => simp [PageBank.mode,alterLabels,h0,hlist,PageBank.route,h1,h2,copyProgram]

theorem uniform_copy_event {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (z : Ω → Fin 4 × Fin 4) (hz : Measurable z)
    (law : ∀ a, μ.real {ω | z ω=a}=1/16) (S : Finset (Fin 4 × Fin 4)) :
    μ.real {ω | z ω ∈ S}=(S.card : ℝ)/16 := by
  classical
  have he : {ω | z ω ∈ S}=⋃ a : S, {ω | z ω=a.val} := by ext ω; simp
  rw [he,measureReal_iUnion_fintype]
  · simp [law]; ring
  · intro a b hab
    apply Set.disjoint_left.mpr
    intro ω ha hb
    exact hab (Subtype.ext (ha.symm.trans hb))
  · intro a
    exact measurableSet_eq_fun hz measurable_const

/-- Agreement on the proved native-correct event transfers any world-copy
event at cost at most the original bank error; no independence is used. -/
theorem copy_event_error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (good A B : Set Ω) (ε : ℝ)
    (bad : μ.real goodᶜ < ε) (agree : ∀ ω ∈ good, ω ∈ A ↔ ω ∈ B) :
    μ.real B-ε < μ.real A ∧ μ.real A < μ.real B+ε := by
  have ha : A ⊆ B ∪ goodᶜ := by
    intro ω hω; by_cases hg : ω ∈ good
    · exact Or.inl ((agree ω hg).mp hω)
    · exact Or.inr hg
  have hb : B ⊆ A ∪ goodᶜ := by
    intro ω hω; by_cases hg : ω ∈ good
    · exact Or.inl ((agree ω hg).mpr hω)
    · exact Or.inr hg
  have h1 := (measureReal_mono (μ := μ) ha).trans (measureReal_union_le _ _)
  have h2 := (measureReal_mono (μ := μ) hb).trans (measureReal_union_le _ _)
  constructor <;> linarith

/-- PG1.16/TR4's same-marginal counterexample uses the admitted all-on bank,
two finite native acts and actual literal copying. Shared and independent
quarter-error marks have separated complete-run success probabilities.
The primitive world draw is uniform; it need not be independent of the mind. -/
theorem native_copy_nonidentification {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (hH : (41/100 : ℝ) ≤ H)
    (z : Ω → Fin 4 × Fin 4) (hz : Measurable z)
    (law : ∀ a, G.μ.real {ω | z ω=a}=1/16)
    {p ε : ℝ} (hp : 0 < p) (hp1 : p < 1) (hε : 0 < ε) (hεsmall : ε < 3/32)
    (hsmall : p ≤ ε/6) :
    let s := PageBank.noiseScale p
    let hs := PageBank.noiseScale_pos hp hp1
    let E := PageBank.experiment copyProgram s hs G hG H
    let native := fun ω (j : Fin 2) ↦
      (((E.supportHistory ω).native H false).search (j.val+1)).event.elim false
        (fun ti ↦ ti.2 == 2)
    let shared := {ω | ∀ j : Fin 2, (native ω j != ((z ω).1==0))=true}
    let separate := {ω | (native ω 0 != ((z ω).1==0))=true ∧
      (native ω 1 != ((z ω).2==0))=true}
    (∀ _j : Fin 2, G.μ.real {ω | (z ω).1=0}=1/4) ∧
    G.μ.real {ω | (z ω).2=0}=1/4 ∧
    (3/4-ε < G.μ.real shared ∧ G.μ.real shared < 3/4+ε) ∧
    (9/16-ε < G.μ.real separate ∧ G.μ.real separate < 9/16+ε) ∧
    G.μ.real separate < G.μ.real shared ∧
    ∃ good : Set Ω, MeasurableSet good ∧ G.μ.real goodᶜ < ε ∧
      ∀ ω ∈ good, PageBank.programCorrect copyProgram s hs G hG H ω H := by
  have := G.probability
  intro s hs E native shared separate
  obtain ⟨good,hm,hbad,hcorrect⟩ := PageBank.accuracy copyProgram G hG H hp hp1 hε
    (by norm_num; exact hsmall) (by norm_num at *; exact hH)
  have bits : ∀ ω ∈ good, ∀ j : Fin 2, native ω j=true := by
    intro ω hω j
    obtain ⟨i,hi,hbit⟩ := ((hcorrect ω hω) j).1
    dsimp only [native,E]
    rw [hi]
    change (i==2)=true
    convert hbit using 1
    fin_cases j <;> norm_num [copyProgram,PageBank.idealMarks,Function.update]
  have first : G.μ.real {ω | (z ω).1=0}=1/4 := by
    have hh := uniform_copy_event G.μ z hz law (Finset.univ.filter (fun a ↦ a.1=0))
    have hc : (Finset.univ.filter (fun a : Fin 4 × Fin 4 ↦ a.1=0)).card=4 := by decide
    rw [hc] at hh
    norm_num at hh
    simpa using hh
  have second : G.μ.real {ω | (z ω).2=0}=1/4 := by
    have hh := uniform_copy_event G.μ z hz law (Finset.univ.filter (fun a ↦ a.2=0))
    have hc : (Finset.univ.filter (fun a : Fin 4 × Fin 4 ↦ a.2=0)).card=4 := by decide
    rw [hc] at hh
    norm_num at hh
    simpa using hh
  have sharedMass : G.μ.real {ω | (z ω).1 ≠ 0}=3/4 := by
    have hh := uniform_copy_event G.μ z hz law (Finset.univ.filter (fun a ↦ a.1 ≠ 0))
    have hc : (Finset.univ.filter (fun a : Fin 4 × Fin 4 ↦ a.1 ≠ 0)).card=12 := by decide
    rw [hc] at hh
    norm_num at hh
    simpa using hh
  have separateMass : G.μ.real {ω | (z ω).1 ≠ 0 ∧ (z ω).2 ≠ 0}=9/16 := by
    have hh := uniform_copy_event G.μ z hz law
      (Finset.univ.filter (fun a ↦ a.1 ≠ 0 ∧ a.2 ≠ 0))
    have hc : (Finset.univ.filter (fun a : Fin 4 × Fin 4 ↦ a.1 ≠ 0 ∧ a.2 ≠ 0)).card=9 := by decide
    rw [hc] at hh
    norm_num at hh
    simpa using hh
  have sh := copy_event_error G.μ good shared {ω | (z ω).1 ≠ 0} ε hbad (by
    intro ω hω
    simp [shared,bits ω hω])
  have sp := copy_event_error G.μ good separate {ω | (z ω).1 ≠ 0 ∧ (z ω).2 ≠ 0} ε hbad (by
    intro ω hω
    simp [separate,bits ω hω])
  rw [sharedMass] at sh
  rw [separateMass] at sp
  exact ⟨fun _ ↦ first,second,sh,sp,by linarith [sh.1,sp.2],good,hm,hbad,hcorrect⟩

end
end MindFormal.PageConsequences
