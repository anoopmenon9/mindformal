import MindFormal.Example.LeadConfidence.FamilyNative
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.LeadConfidence
noncomputable section
open Set
open scoped NNReal

/-- Both value kinds have unequal positive rates; presence, residue and all
auxiliary relation/value/nonanswer loadings stay positive in the neighborhood. -/
theorem family_live_parameters {υ ρ : ℚ} (hυ : 0<υ) (hρ : 0<ρ) :
    InstanceAdmission (familyMind hυ hρ) ∧
    (familyMind hυ hρ).η 0=(ρ:ℝ) ∧ (familyMind hυ hρ).η 1=2*(ρ:ℝ) ∧
    (familyMind hυ hρ).η 0 ≠ (familyMind hυ hρ).η 1 ∧
    (∀ i j : Fin 6, loading υ ρ (.inl (i,j)) (.inl (i,j))=ρ) ∧
    (∀ (i : Fin 6) (b : Fin 2), loading υ ρ (.inr (.inr (.inl (i,b,()))))
      (.inr (.inr (.inl (i,b,()))))=ρ) ∧
    (∀ i : Fin 6, i≠0 → i≠1 → loading υ ρ (.inr (.inl i)) (.inr (.inl i))=ρ) ∧
    (familyMind hυ hρ).drift.presence (fun _ ↦ 1)=(ρ:ℝ) ∧
    (familyMind hυ hρ).drift.residue (fun _ ↦ 1)=(ρ:ℝ) := by
  have ha : InstanceAdmission (familyMind hυ hρ) :=
    nonlinear_admission _ _ (by exact_mod_cast hρ) (by exact_mod_cast hρ) (by norm_num)
  have η₀ : (familyMind hυ hρ).η 0=(ρ:ℝ) := by
    norm_num [familyMind,nonlinearMind,RationalMind.toInstance,table,TaskPreparations.data]
  have η₁ : (familyMind hυ hρ).η 1=2*(ρ:ℝ) := by
    norm_num [familyMind,nonlinearMind,RationalMind.toInstance,table,TaskPreparations.data]
  refine ⟨ha,η₀,η₁,?_,?_,?_,?_,?_,?_⟩
  · rw [η₀,η₁]
    have hp : 0<(ρ:ℝ) := by exact_mod_cast hρ
    linarith
  · intro i j; simp [loading]
  · intro i b; simp [loading]
  · intro i h0 h1; simp [loading,h0,h1]
  · simpa using (family_presence hυ hρ (fun _ ↦ 1) (by intro l; norm_num)).1
  · simpa using (family_presence hυ hρ (fun _ ↦ 1) (by intro l; norm_num)).2.1

/-- The two primary ports vary strictly at the displayed times regardless
of the recorded return history; both remain positive at every time. -/
theorem family_primary_vary {ρ : ℝ} (hρ : 0<ρ) (d : ℝ) (h : FiniteActionHistory (Fin 6)) :
    (∀ t, 0< input d ρ t h 4 ∧ 0< input d ρ t h 5) ∧
    input d ρ 0 h 4< input d ρ (Real.pi/2) h 4 ∧
    input d ρ Real.pi h 5< input d ρ 0 h 5 := by
  have h4 (t : ℝ) : input d ρ t h 4=ρ*(3/2+Real.sin t/2) := by
    unfold input
    cases TaskPreparations.pulseMark (1/2) t h <;> norm_num [baseline,returnInput]
  have h5 (t : ℝ) : input d ρ t h 5=ρ*(3/2+Real.cos t/2) := by
    unfold input
    cases TaskPreparations.pulseMark (1/2) t h <;> norm_num [baseline,returnInput]
  refine ⟨fun t ↦ ?_,?_,?_⟩
  · rw [h4,h5]
    exact ⟨mul_pos hρ (by linarith [Real.neg_one_le_sin t]),
      mul_pos hρ (by linarith [Real.neg_one_le_cos t])⟩
  · rw [h4,h4]
    norm_num
    linarith
  · rw [h5,h5]
    norm_num
    linarith

end
end MindFormal.LeadConfidence
