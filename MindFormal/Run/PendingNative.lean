import MindFormal.Run.NativeLocality
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set

/-- A pending first-act certificate with arbitrary accepted labels and the
qualified-release maximum rule. Every test stops at the original next act. -/
theorem NativeSearch.pending_answers {N : ℕ} {g f : ℝ → Fin N → ℝ}
    {r H L U : ℝ} (S : NativeSearch g f r H) (C : Set (Fin N)) (a : Fin N)
    (hL : r ≤ L) (hLU : L ≤ U) (hUH : U ≤ H)
    (hbefore : ∀ t ∈ Ico r L,
      (∀ s i, S.event = some (s,i) → t ≤ s) → ∀ j,g t j < 0)
    (hready : (∀ s i,S.event = some (s,i) → U ≤ s) → 0 ≤ g U a)
    (houtside : ∀ t ∈ Icc L U,
      (∀ s i,S.event = some (s,i) → t ≤ s) →
      ∀ i,i ∉ C → 0 ≤ g t i → ∃ w,0 ≤ g t w ∧ f t i < f t w) :
    ∃ t ∈ Icc L U, ∃ i ∈ C,S.event = some (t,i) := by
  have hex : ∃ t i,S.event = some (t,i) ∧ t ≤ U := by
    by_contra hn
    have hp : ∀ s i,S.event = some (s,i) → U ≤ s := by
      intro s i hs
      exact le_of_not_gt fun h ↦ hn ⟨s,i,hs,h.le⟩
    obtain ⟨t,i,he,ht⟩ := native_qualified_by S ⟨hL.trans hLU,hUH⟩ a (hready hp)
    exact hn ⟨t,i,he,ht⟩
  obtain ⟨t,i,he,htu⟩ := hex
  have hat := S.attained t i he
  have hp : ∀ s j,S.event = some (s,j) → t ≤ s := by
    intro s j hs
    exact le_of_eq (congrArg Prod.fst (Option.some.inj (he.symm.trans hs)))
  have hlt : L ≤ t := le_of_not_gt fun hn ↦
    (not_lt_of_ge hat.2.2) (hbefore t ⟨hat.1,hn⟩ hp i)
  have hi : i ∈ C := by
    by_contra hn
    obtain ⟨w,hw,hstrict⟩ := houtside t ⟨hlt,htu⟩ hp i hn hat.2.2
    exact (not_lt_of_ge (S.maximal t i he w hw)) hstrict
  exact ⟨t,⟨hlt,htu⟩,i,hi,he⟩

end
end MindFormal
