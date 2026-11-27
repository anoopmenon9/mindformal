import MindTag
import MindFormal.Tools.A641Awareness.HeldWrites

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open scoped BigOperators

/-- MC1.10. P: a finite relation bank and a separate vector value bank
for every kind and horizon. H: activity, traced presence, word drive,
primary delivery and gain are held fixed, response is identity, and the
comparison omits innovations and holds the input/attention calendar.
C: every row and every separate-rate value bank is its explicit scalar
exponential map, including zero activity, zero overlap and zero presence.
A prescribed finite calendar composes the maps in physical order, with
the full entering banks carried through. These are comparison paths,
not an asserted all-moving noise-free native mind. -/
@[clause "21.11" 25]
theorem result_21_11_25_L645 {I B T : Type*} [Fintype I]
    (C X e : I → ℝ) (m β : ℝ) (hm : 0 < m) (hβ : 0 < β) (hβ₁ : β < 1)
    (hC : ∀ j,0 ≤ C j) (hX : ∀ j,0 ≤ X j)
    (w₀ : I → I → ℝ) (w : I → ℝ → I → ℝ)
    (hw₀ : ∀ i,w i 0=w₀ i)
    (hw : ∀ i t,HasDerivAt (w i)
      (fun j ↦ m*((1-β)*C j*(e i-prediction X (w i t))+
        β*X i*(C j-w i t j))) t)
    (η : B → ℝ) (τ : T → ℝ) (hτ : ∀ t,0 < τ t) (primary : B → ℝ)
    (v₀ : B → T → I → ℝ) (v : B → T → ℝ → I → ℝ)
    (hv₀ : ∀ b t,v b t 0=v₀ b t)
    (hv : ∀ b t s,HasDerivAt (v b t)
      (fun j ↦ η b*C j*(primary b-prediction C (v b t s)/τ t)) s) :
    (∀ i,w i=if X i=0 then heldZeroRowMap (m*(1-β)) (e i) C X (w₀ i)
      else heldRowMap (m*β*X i) (m*(1-β)) (e i) C X (w₀ i)) ∧
    (∀ b t,v b t=heldValueMap (η b) (τ t) (primary b) C (v₀ b t)) ∧
    (∀ b t,C=0 → v b t=fun _ ↦ v₀ b t) ∧
    (∀ b s j,heldZeroRowMap (m*(1-β)) (e j) C X (w₀ j) s b=
      if overlap C X=0 then w₀ j b+m*(1-β)*C b*(e j-prediction X (w₀ j))*s
      else w₀ j b+C b/overlap C X*(e j-prediction X (w₀ j))*
        (1-Real.exp (-(m*(1-β))*overlap C X*s))) ∧
    (∀ (left right : List ((I → I → ℝ) → (I → I → ℝ))),
      calendarMap (left++right) w₀=calendarMap right (calendarMap left w₀)) := by
  have hS : 0 ≤ overlap C X := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hC j) (hX j)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    by_cases hi : X i=0
    · rw [ite_eq_left hi]
      apply heldZeroRowMap_unique _ _ _ _ _ (w i) _ (hw₀ i)
      intro t
      convert hw i t using 1
      ext j
      simp [rowWriter,hi]
      ring
    · rw [ite_eq_right hi]
      apply heldRowMap_unique _ _ _ _ _ _ _ (w i) _ (hw₀ i)
      · have hp : 0 < m*β*X i := mul_pos (mul_pos hm hβ) (lt_of_le_of_ne (hX i) (Ne.symm hi))
        have hn : 0 ≤ m*(1-β)*overlap C X := mul_nonneg (mul_nonneg hm.le (by linarith)) hS
        exact ne_of_gt (by linarith)
      · intro t
        convert hw i t using 1
        ext j
        unfold rowWriter
        ring
  · intro b t
    exact heldValueMap_unique _ _ _ (ne_of_gt (hτ t)) _ _ _ (hv b t) (hv₀ b t)
  · intro b t hz
    rw [heldValueMap_unique _ _ _ (ne_of_gt (hτ t)) _ _ _ (hv b t) (hv₀ b t)]
    subst C
    funext s j
    simp [heldValueMap,overlap]
  · intro b s j
    exact heldZeroRowMap_branches _ _ _ _ _ _ _
  · intro left right
    exact calendarMap_append left right w₀

end
end MindFormal.A641Awareness
