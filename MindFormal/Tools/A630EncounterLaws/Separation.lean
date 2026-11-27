import MindFormal.Tools.A640Standards.NashModulus

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set A640Standards A640Standards.MenuGames
open Law
attribute [local instance] Classical.decEq Classical.propDecidable

variable {A : Type*} [Fintype A] [Nonempty A]
  {C : A → Type*} [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]

/-- The finite-game separation infimum is an attained positive minimum
when the away set is nonempty. If it is empty, its value is infinity.
Compactness includes the boundary of every player's own simplex. -/
theorem separation_minimum (u : A → ((i : A) → C i) → ℝ) {h : ℝ} (hh : 0 < h) :
    0 < regretModulus u h ∧
    ((∃ S : Law A C, ¬ S.nearNash u h) →
      ∃ S : Law A C, ¬ S.nearNash u h ∧
        regretModulus u h=ENNReal.ofReal (S.maxRegret u) ∧
        ∀ Q : Law A C, ¬ Q.nearNash u h → S.maxRegret u ≤ Q.maxRegret u) ∧
    ((¬ ∃ S : Law A C, ¬ S.nearNash u h) → regretModulus u h=⊤) := by
  refine ⟨regretModulus_positive u hh,?_,?_⟩
  · intro hex
    let : CompactSpace (ProbabilityVector (A:=A) (C:=C)) :=
      isCompact_iff_compactSpace.mp compact_probability_vectors
    have hc : IsClosed {p : ProbabilityVector (A:=A) (C:=C) |
        ¬ (vectorLaw p).nearNash u h} := by
      have he : {p : ProbabilityVector (A:=A) (C:=C) | ¬ (vectorLaw p).nearNash u h} =
          ⋂ Q : Law A C, ⋂ (_ : Q.Nash u),
            {p | h ≤ MarkError.tv (vectorLaw p).productJoint Q.joint} := by
        ext p
        simp only [nearNash,mem_ofPred_eq,not_exists,not_and,not_lt,mem_iInter]
      rw [he]
      exact isClosed_iInter fun Q ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const (vector_distance_continuous Q)
    have hn : {p : ProbabilityVector (A:=A) (C:=C) | ¬ (vectorLaw p).nearNash u h}.Nonempty := by
      obtain ⟨S,hS⟩ := hex
      exact ⟨⟨S.joint,S.probability⟩,hS⟩
    obtain ⟨p,hp,hmin⟩ := hc.isCompact.exists_isMinOn hn (vector_regret_continuous u).continuousOn
    refine ⟨vectorLaw p,hp,le_antisymm ?_ ?_,?_⟩
    · unfold regretModulus
      exact iInf₂_le (vectorLaw p) hp
    · unfold regretModulus
      apply le_iInf
      intro Q
      apply le_iInf
      intro hQ
      exact ENNReal.ofReal_le_ofReal (@hmin ⟨Q.joint,Q.probability⟩ hQ)
    · intro Q hQ
      exact @hmin ⟨Q.joint,Q.probability⟩ hQ
  · intro he
    apply top_unique
    unfold regretModulus
    apply le_iInf
    intro S
    apply le_iInf
    intro hS
    exact False.elim (he ⟨S,hS⟩)

end
end MindFormal.A630EncounterLaws
