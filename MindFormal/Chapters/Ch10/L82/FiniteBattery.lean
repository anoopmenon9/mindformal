import MindFormal.Chapters.Ch10.L82.HistoryProbability
import MindFormal.Tools.SequentialEvents

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The finite word-mask and cached-pattern bills used by LM1.6.
All reads share their declared joint law. A repeated occurrence of a query
reads its cached mask; it never adds an independence hypothesis or a trial. -/
namespace MindFormal.Logic.L82
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {Ω B : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def bitMismatch (actual : Ω → B → Bool) (reference : B → Bool) (b : B) : Set Ω :=
  {ω | actual ω b ≠ reference b}

/-- Each distinct bit is charged once, even when a test mentions it
several times in different premises or conclusions. -/
theorem cached_bit_bill (s : Finset B)
    (actual : Ω → B → Bool) (reference : B → Bool) (ε : B → ℝ)
    (hε : ∀ b ∈ s,μ.real (bitMismatch actual reference b) ≤ ε b) :
    μ.real {ω | ∃ b ∈ s,actual ω b ≠ reference b} ≤ ∑ b ∈ s,ε b := by
  have he : {ω | ∃ b ∈ s,actual ω b ≠ reference b} =
      ⋃ b ∈ s,bitMismatch actual reference b := by
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion,bitMismatch]
    constructor <;> rintro ⟨b,hb,he⟩ <;> exact ⟨b,hb,he⟩
  rw [he]
  exact (measureReal_biUnion_finset_le s _).trans
    (Finset.sum_le_sum fun b hb ↦ hε b hb)

theorem repeated_occurrences_bill [DecidableEq B] (occurrences : List B)
    (actual : Ω → B → Bool) (reference : B → Bool) (ε : B → ℝ)
    (hε : ∀ b ∈ occurrences,μ.real (bitMismatch actual reference b) ≤ ε b) :
    μ.real {ω | ∃ b ∈ occurrences,actual ω b ≠ reference b} ≤
      ∑ b ∈ occurrences.toFinset,ε b := by
  simpa only [List.mem_toFinset] using
    cached_bit_bill occurrences.toFinset actual reference ε
      (fun b hb ↦ hε b (List.mem_toFinset.mp hb))

/-- A Boolean rule pattern may inspect the same cached input arbitrarily
many times. Agreement at its finite input set fixes the entire pattern. -/
theorem cached_pattern_bill [IsFiniteMeasure μ] (s : Finset B)
    (actual : Ω → B → Bool) (reference : B → Bool)
    (test : (B → Bool) → Bool)
    (locality : ∀ x y,(∀ b ∈ s,x b=y b) → test x=test y)
    (ε : B → ℝ)
    (hε : ∀ b ∈ s,μ.real (bitMismatch actual reference b) ≤ ε b) :
    μ.real {ω | test (actual ω) ≠ test reference} ≤ ∑ b ∈ s,ε b := by
  apply le_trans _ (cached_bit_bill s actual reference ε hε)
  refine measureReal_mono ?_
  intro ω hw
  change ∃ b ∈ s,actual ω b ≠ reference b
  by_contra hn
  push Not at hn
  exact hw (locality (actual ω) reference hn)

theorem reference_pattern_holds_bill [IsFiniteMeasure μ] (s : Finset B)
    (actual : Ω → B → Bool) (reference : B → Bool)
    (violation : (B → Bool) → Bool)
    (locality : ∀ x y,(∀ b ∈ s,x b=y b) → violation x=violation y)
    (hholds : violation reference=false) (ε : B → ℝ)
    (hε : ∀ b ∈ s,μ.real (bitMismatch actual reference b) ≤ ε b) :
    μ.real {ω | violation (actual ω)=true} ≤ ∑ b ∈ s,ε b := by
  apply le_trans _ (cached_pattern_bill s actual reference violation locality ε hε)
  refine measureReal_mono ?_
  intro ω hw heq
  rw [hholds,hw] at heq
  exact Bool.noConfusion heq

theorem reference_pattern_fails_bill [IsProbabilityMeasure μ]
    (s : Finset B) (actual : Ω → B → Bool) (reference : B → Bool)
    (violation : (B → Bool) → Bool)
    (locality : ∀ x y,(∀ b ∈ s,x b=y b) → violation x=violation y)
    (hfails : violation reference=true) (ε : B → ℝ)
    (hε : ∀ b ∈ s,μ.real (bitMismatch actual reference b) ≤ ε b) :
    1-∑ b ∈ s,ε b ≤ μ.real {ω | violation (actual ω)=true} := by
  apply probability_lower_of_complement
  apply le_trans _ (cached_pattern_bill s actual reference violation locality ε hε)
  refine measureReal_mono ?_
  intro ω hw heq
  exact hw (heq.trans hfails)

variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

def nativeMask (E : StateExperiment Ω N n T Λ J)
    (t : HorizonTime (E.horizon:ℝ)) (bar : ℝ) (ω : Ω) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i ↦ bar ≤ mindActivity ((ownGlobal E ω).state t) i)

def referenceMask (bar : ℝ) (r : Fin N → ℝ) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i ↦ bar ≤ r i)

theorem nativeMask_mem (E : StateExperiment Ω N n T Λ J)
    (t : HorizonTime (E.horizon:ℝ)) (bar : ℝ) (ω : Ω) (i : Fin N) :
    i ∈ nativeMask E t bar ω ↔ bar ≤ mindActivity ((ownGlobal E ω).state t) i := by
  classical
  simp only [nativeMask,Finset.mem_filter,Finset.mem_univ,true_and]

theorem referenceMask_mem (bar : ℝ) (r : Fin N → ℝ) (i : Fin N) :
    i ∈ referenceMask bar r ↔ bar ≤ r i := by
  classical
  simp only [referenceMask,Finset.mem_filter,Finset.mem_univ,true_and]

/-- Both conclusion bits of a word belong to one mask; this identity
does not factor their joint distribution. -/
theorem native_mask_mismatch (E : StateExperiment Ω N n T Λ J)
    (t : HorizonTime (E.horizon:ℝ)) (bar : ℝ) (r : Fin N → ℝ) :
    {ω | nativeMask E t bar ω ≠ referenceMask bar r} =
      ⋃ i,readDisagreement E i t bar (r i) := by
  classical
  ext ω
  simp only [mem_ofPred_eq,mem_iUnion,readDisagreement]
  change (¬ nativeMask E t bar ω = referenceMask bar r) ↔
    ∃ i,¬ (bar ≤ mindActivity ((ownGlobal E ω).state t) i ↔ bar ≤ r i)
  rw [Finset.ext_iff]
  simp only [nativeMask_mem,referenceMask_mem,not_forall]

theorem native_mask_bill (E : StateExperiment Ω N n T Λ J)
    (t : HorizonTime (E.horizon:ℝ)) (bar : ℝ) (r : Fin N → ℝ) (ε : Fin N → ℝ)
    (hε : ∀ i,μ.real (readDisagreement E i t bar (r i)) ≤ ε i) :
    μ.real {ω | nativeMask E t bar ω ≠ referenceMask bar r} ≤ ∑ i,ε i := by
  rw [native_mask_mismatch]
  exact (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ ↦ hε i)

/-- A finite family of whole masks is unioned by words. A per-word
certificate that already controls its whole mask is charged just once. -/
theorem native_word_battery_bill
    (words : Finset (List (Fin N)))
    (E : List (Fin N) → StateExperiment Ω N n T Λ J)
    (t : ∀ w,HorizonTime ((E w).horizon:ℝ)) (bar : ℝ)
    (r : List (Fin N) → Fin N → ℝ) (ε : List (Fin N) → ℝ)
    (hε : ∀ w ∈ words,μ.real
      {ω | nativeMask (E w) (t w) bar ω ≠ referenceMask bar (r w)} ≤ ε w) :
    μ.real {ω | ∃ w ∈ words,
      nativeMask (E w) (t w) bar ω ≠ referenceMask bar (r w)} ≤ ∑ w ∈ words,ε w := by
  have he : {ω | ∃ w ∈ words,
      nativeMask (E w) (t w) bar ω ≠ referenceMask bar (r w)} =
      ⋃ w ∈ words,{ω | nativeMask (E w) (t w) bar ω ≠ referenceMask bar (r w)} := by
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion]
    constructor <;> rintro ⟨w,hw,he⟩ <;> exact ⟨w,hw,he⟩
  rw [he]
  exact (measureReal_biUnion_finset_le words _).trans
    (Finset.sum_le_sum fun w hw ↦ hε w hw)

/-- An explicit measurable joint certificate, using the declared joint
draw without independence. No correct-table event is a field of the input;
the measurable event is constructed from the already bounded native errors. -/
theorem native_word_battery_event [IsProbabilityMeasure μ]
    (words : Finset (List (Fin N)))
    (E : List (Fin N) → StateExperiment Ω N n T Λ J)
    (t : ∀ w,HorizonTime ((E w).horizon:ℝ)) (bar : ℝ)
    (r : List (Fin N) → Fin N → ℝ) (ε : List (Fin N) → ℝ)
    (hε : ∀ w ∈ words,μ.real
      {ω | nativeMask (E w) (t w) bar ω ≠ referenceMask bar (r w)} ≤ ε w) :
    ∃ good : Set Ω,MeasurableSet good ∧
      1-min 1 (∑ w ∈ words,ε w) ≤ μ.real good ∧
      ∀ ω ∈ good,∀ w ∈ words,nativeMask (E w) (t w) bar ω=referenceMask bar (r w) := by
  let bad : Set Ω := {ω | ∃ w ∈ words,
    nativeMask (E w) (t w) bar ω ≠ referenceMask bar (r w)}
  let cover := toMeasurable μ bad
  have hcover : MeasurableSet cover := measurableSet_toMeasurable _ _
  have hprice : μ.real cover ≤ ∑ w ∈ words,ε w := by
    rw [measureReal_def,measure_toMeasurable,← measureReal_def]
    exact native_word_battery_bill words E t bar r ε hε
  refine ⟨coverᶜ,hcover.compl,?_,?_⟩
  · have hb : μ.real cover ≤ min 1 (∑ w ∈ words,ε w) :=
      le_min measureReal_le_one hprice
    have htot := probReal_add_probReal_compl (μ := μ) hcover
    linarith
  · intro ω hω w hw
    by_contra hbad
    exact hω (subset_toMeasurable μ bad ⟨w,hw,hbad⟩)

end
end MindFormal.Logic.L82
