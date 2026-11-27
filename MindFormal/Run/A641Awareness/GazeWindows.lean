import MindFormal.Run.A641Awareness.Population
import MindFormal.Run.GivenHistoryRecords.Windows

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)

def referenceLooks {K : ℕ} (label : Fin K → Fin (N a)) (gaze : Set (Fin (N a))) : ℝ := by
  classical
  exact ((Finset.univ.filter fun q ↦ label q ∈ gaze).card : ℝ)

def lastReleaseLower (a : A) (ω : Ω) {K : ℕ} (center radius : Fin K → ℝ) : ℝ :=
  if h : 0<K then center ⟨K-1,by omega⟩-radius ⟨K-1,by omega⟩+
    (E.observed.member a).pause false else E.observed.release a ω false

/-- Complete finite record tests, including the terminal score exclusion.
Only score/calendar inequalities are premises. -/
structure GazeRecordTests (H : ℝ≥0) (a : A) (ω : Ω) {K : ℕ}
    (label : Fin K → Fin (N a)) (center radius phase : Fin K → ℝ) : Prop where
  windows : GivenHistoryRecords.WindowTests E.observed H a ω label center radius phase
  terminal : ∀ t ∈ Icc (lastReleaseLower E a ω center radius) (H:ℝ),∀ j,
    (E.observed.member a).reads.outputs j=true →
    GivenHistoryRecords.score E.observed H a ω t j < (E.observed.member a).reads.actionBar

theorem gaze_record_tests (H : ℝ≥0) (a : A) (ω : Ω) {K : ℕ}
    (label : Fin K → Fin (N a)) (center radius phase : Fin K → ℝ)
    (h : GazeRecordTests E H a ω label center radius phase) :
    (∀ q,∃ t,(GivenHistoryRecords.search E.observed H a ω q.val).event=some (t,label q) ∧
      |t-center q| ≤ radius q) ∧
    (∀ k,K ≤ k → (GivenHistoryRecords.search E.observed H a ω k).event=none) ∧
    ∀ gaze : Set (Fin (N a)),gazeCount E H a gaze ω=referenceLooks label gaze := by
  classical
  have win := GivenHistoryRecords.windows_of_tests E.observed H a ω label center radius phase h.windows
  have lower : lastReleaseLower E a ω center radius ≤ GivenHistoryRecords.release E.observed H a ω K := by
    by_cases hp : 0<K
    · obtain ⟨t,he,_,ht⟩ := win ⟨K-1,by omega⟩
      have hr := GivenHistoryRecords.next_release E.observed H a ω he
      have hi : K-1+1=K := by omega
      rw [hi] at hr
      rw [hr]
      dsimp [lastReleaseLower]
      rw [dite_eq_left hp]
      linarith [(abs_le.mp ht).1]
    · have hK : K=0 := by omega
      subst K
      rw [GivenHistoryRecords.initial_release]
      simp [lastReleaseLower]
  have hn : (GivenHistoryRecords.search E.observed H a ω K).event=none := by
    cases he : (GivenHistoryRecords.search E.observed H a ω K).event with
    | none => rfl
    | some p =>
      have ha := (GivenHistoryRecords.search E.observed H a ω K).attained p.1 p.2 he
      have hg := ha.2.2
      rw [GivenHistoryRecords.guard_eq] at hg
      split_ifs at hg with ho
      · have hu := h.terminal p.1 ⟨lower.trans ha.1,ha.2.1⟩ p.2 ho
        linarith
      · norm_num at hg
  have terminal : ∀ k,K ≤ k → (GivenHistoryRecords.search E.observed H a ω k).event=none := by
    intro k hk
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction d with
    | zero => simpa using hn
    | succ d ih =>
      exact (GivenHistoryRecords.schedule E.observed H a ω).terminal (K+d) ih
  refine ⟨fun q ↦ by obtain ⟨t,he,_,ht⟩ := win q;exact ⟨t,he,ht⟩,terminal,?_⟩
  intro gaze
  let F := Finset.univ.filter fun q : Fin K ↦ label q ∈ gaze
  have hs : gazeSlots E H a ω gaze=Fin.val '' (F : Set (Fin K)) := by
    ext k
    constructor
    · rintro ⟨t,i,he,hg⟩
      have hk : k<K := by
        by_contra hh
        rw [terminal k (by omega)] at he
        contradiction
      obtain ⟨u,hu,_,_⟩ := win ⟨k,hk⟩
      have hi := congrArg (fun p : Option (ℝ × Fin (N a)) ↦ p.map Prod.snd) (he.symm.trans hu)
      have hi' : i=label ⟨k,hk⟩ := by simpa only [Option.map_some,Option.some.injEq] using hi
      exact ⟨⟨k,hk⟩,by simpa only [F,Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and,← hi'],rfl⟩
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨t,he,_,_⟩ := win q
      exact ⟨t,label q,he,(Finset.mem_filter.mp hq).2⟩
  dsimp only [gazeCount,referenceLooks]
  rw [hs,Set.ncard_image_of_injective _ Fin.val_injective]
  simp only [Set.ncard_coe_finset]
  rfl

end
end MindFormal.A641Awareness
