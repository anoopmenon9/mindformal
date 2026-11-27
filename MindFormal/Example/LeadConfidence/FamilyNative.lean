import MindFormal.Example.LeadConfidence.FamilyBounds
import MindFormal.Run.NativeWindow
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.LeadConfidence
noncomputable section
open Set
open scoped NNReal

/-- The prepared mind's focus is native and open at every focus release;
the action threshold continues to read activity alone. -/
theorem family_reads {υ ρ : ℚ} (hυ : 0<υ) (hρ : 0<ρ)
    (s : PhysicalState 6 2 Unit Unit) (i : Fin 6) :
    (familyMind hυ hρ).reads.scores false s i=mindActivity s.val i ∧
      (familyMind hυ hρ).reads.guards true s i=mindActivity s.val i ∧
      (familyMind hυ hρ).reads.guards false s i=
        if i=0 ∨ i=1 ∨ i=3 then mindActivity s.val i-2/5 else -1 := by
  simp [familyMind,nonlinearMind,RationalMind.toInstance,table,TaskPreparations.data,
    PhysicalNativeReads.scores,PhysicalNativeReads.guards,RationalMind.readMap,
    physicalReadState,linearRead,Bool.or_eq_true,or_assoc]

/-- Every available focus release has an actual event at that release.
The native maximizing rule, priority and subsequent pulse are unchanged. -/
theorem family_focus_at_release {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω LC) (hG : CompletedEquationGround G) (H : ℝ≥0)
    {υ ρ : ℚ} (hυ : 0<υ) (hρ : 0<ρ) (d : ℝ) (hd : |d|<3/5)
    (ω : Ω) (k : ℕ)
    (available : (((experiment G hG H hυ hρ d hd).supportHistory ω).native H true).release k ≤ H) :
    ∃ i, ((((experiment G hG H hυ hρ d hd).supportHistory ω).native H true).search k).event=
      some (((((experiment G hG H hυ hρ d hd).supportHistory ω).native H true).release k),i) := by
  let F := (experiment G hG H hυ hρ d hd).supportHistory ω
  let S := F.native H true
  obtain ⟨i,_,he⟩ := native_release_in_set (S.search k) univ available
    (show ∃ i ∈ (univ:Set (Fin 6)), 0 ≤ F.reads.guards true (F.realPath (S.release k)) i from
      ⟨0,mem_univ _,by
        change 0 ≤ (familyMind hυ hρ).reads.guards true _ 0
        rw [(family_reads hυ hρ _ 0).2.1]
        exact (F.realPath _).property.1 0⟩)
    (fun i hi ↦ False.elim (hi (mem_univ i)))
  exact ⟨i,he⟩

/-- The two answer guards use the exact source bar at every physical state. -/
theorem family_answer_guard {υ ρ : ℚ} (hυ : 0<υ) (hρ : 0<ρ)
    (s : PhysicalState 6 2 Unit Unit) (i : Fin 6) (hi : i ∈ ({0,1}:Set (Fin 6))) :
    0 ≤ (familyMind hυ hρ).reads.guards false s i ↔ 2/5 ≤ mindActivity s.val i := by
  rw [(family_reads hυ hρ s i).2.2]
  have hh : i=0 ∨ i=1 := by simpa using hi
  rw [ite_eq_left (hh.elim Or.inl (fun h ↦ Or.inr (Or.inl h)))]
  exact sub_nonneg

/-- The only nonanswer output is the returned rating prompt. Its target
and innovation cap exclude it during the decision; nonoutputs are masked. -/
theorem family_exclude {υ ρ : ℚ} (hυ : 0<υ) (hρ : 0<ρ)
    (s : PhysicalState 6 2 Unit Unit) {η r : ℝ} (margin : 7*η+2*r<2/5)
    (caps : ∀ i, i ∉ ({0,1}:Set (Fin 6)) → mindActivity s.val i ≤ 7*η+2*r)
    (i : Fin 6) (hi : i ∉ ({0,1}:Set (Fin 6))) :
    (familyMind hυ hρ).reads.guards false s i<0 := by
  rw [(family_reads hυ hρ s i).2.2]
  split_ifs
  · linarith [caps i hi]
  · norm_num

end
end MindFormal.LeadConfidence
