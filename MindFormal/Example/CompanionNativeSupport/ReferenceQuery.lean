import MindFormal.Example.CompanionNativeSupport.NativeFirstHit
set_option linter.style.header false

namespace MindFormal.CompanionNativeSupport.ReleaseDeadline
noncomputable section
open Set MeasureTheory

/-- The second native event of the observed copy is read inclusively at
the reference copy's first native event plus the original pause. -/
def referenceReleaseQuery (R₀ R₁ : PhysicalGlobalData 6 2 Unit Unit) (race : Bool) : Prop :=
  ∃ t i, ((R₀.native horizon race).search 0).event = some (t,i) ∧
    ∃ s j, ((R₁.native horizon race).search 1).event = some (s,j) ∧ s ≤ t+1/5

theorem reference_query_iff (R₀ R₁ : PhysicalGlobalData 6 2 Unit Unit) (race : Bool)
    (t s : ℝ) (h₀ : ((R₀.native horizon race).search 0).event = some (t, 2))
    (h₁ : ((R₁.native horizon race).search 1).event = some (s + 1 / 5, 2)) :
    referenceReleaseQuery R₀ R₁ race ↔ s ≤ t := by
  constructor
  · rintro ⟨u,i,hu,v,j,hv,hle⟩
    have ht := congrArg Prod.fst (Option.some.inj (hu.symm.trans h₀))
    have hs := congrArg Prod.fst (Option.some.inj (hv.symm.trans h₁))
    dsimp only at ht hs
    linarith
  · intro h
    exact ⟨t,2,h₀,s+1/5,2,h₁,by linarith⟩

theorem reference_disagreement_iff (R₀ R₁ : PhysicalGlobalData 6 2 Unit Unit) (race : Bool)
    (t s : ℝ) (h₀ : ((R₀.native horizon race).search 0).event = some (t, 2))
    (h₀' : ((R₀.native horizon race).search 1).event = some (t + 1 / 5, 2))
    (h₁ : ((R₁.native horizon race).search 1).event = some (s + 1 / 5, 2)) :
    ¬(referenceReleaseQuery R₀ R₀ race ↔ referenceReleaseQuery R₀ R₁ race) ↔ t < s := by
  rw [reference_query_iff R₀ R₀ race t t h₀ h₀',
    reference_query_iff R₀ R₁ race t s h₀ h₁]
  simp only [le_refl,true_iff,not_le]

end
end MindFormal.CompanionNativeSupport.ReleaseDeadline
