import MindFormal.Example.LeadConfidence.NativeContact
import MindFormal.Tools.ScalarExit.RaceSandwich
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- OC1.15's sufficient and necessary boundary events refer to the winner
of the original native search, with eligibility and simultaneous contact
handled by that search. No winner or probability bound is assumed. -/
theorem native_sandwich (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (fav riv : Fin N) {a S L e t sm sp : ℝ} {w : Fin N}
    (hL : L=2*a-S) (hLp : 0<L) (hsm : 0 ≤ sm) (hsp : 0 ≤ sp)
    (Z : ℝ → ℝ)
    (read : ∀ s ∈ Icc (0:ℝ) H, ∀ i ∈ ({fav,riv}:Set (Fin N)),
      0 ≤ G.reads.guards false (G.realPath s) i ↔ a ≤ mindActivity (G.state s) i)
    (others : ∀ s ∈ Icc (0:ℝ) t, ∀ i, i ∉ ({fav,riv}:Set (Fin N)) →
      G.reads.guards false (G.realPath s) i<0)
    (start : ∀ i ∈ ({fav,riv}:Set (Fin N)), mindActivity (G.state 0) i<a)
    (event : ((G.native H false).search 0).event=some (t,w))
    (tube : ∀ s ∈ Icc (0:ℝ) t,
      |mindActivity (G.state s) fav-(S+Z s)/2|≤e ∧
      |mindActivity (G.state s) riv-(S-Z s)/2|≤e)
    (lowerBefore : ∀ s ∈ Ico (0:ℝ) sm, -L+2*e<Z s)
    (upperBefore : ∀ s ∈ Ico (0:ℝ) sp, Z s<L-2*e)
    (upperHit : Z sp= -L-2*e ∨ Z sp=L-2*e) :
    (Z sm=L+2*e → w=fav) ∧ (w=fav → Z sp=L-2*e) := by
  have hat := ((G.native H false).search 0).attained t w event
  rw [(G.native H false).initial_release] at hat
  have hb : ∀ s ∈ Ico (0:ℝ) t,
      mindActivity (G.state s) fav<a ∧ mindActivity (G.state s) riv<a := by
    intro s hs
    have hh (i : Fin N) (hi : i ∈ ({fav,riv}:Set (Fin N))) : mindActivity (G.state s) i<a := by
      apply lt_of_not_ge
      intro hx
      exact (not_le_of_gt (((G.native H false).search 0).earliest t w event s
        (by rw [(G.native H false).initial_release]; exact hs.1) hs.2 i))
        ((read s ⟨hs.1,hs.2.le.trans hat.2.1⟩ i hi).mpr hx)
    exact ⟨hh fav (by simp),hh riv (by simp)⟩
  have hc := native_pair_contact G H fav riv a read others start event
  constructor
  · intro hh
    have hwrong := ScalarExit.sufficient_upper_exit hL hLp hat.1 hsm
      (fun s ↦ mindActivity (G.state s) fav) (fun s ↦ mindActivity (G.state s) riv)
      Z tube hb lowerBefore hh
    rcases hc.1 with hw | hw
    · exact hw
    · have hw' : w=riv := hw
      rw [hw'] at hc
      exact False.elim (hwrong hc.2.1)
  · intro hw
    rw [hw] at hc
    exact ScalarExit.necessary_upper_exit hL hLp hat.1 hsp
      (fun s ↦ mindActivity (G.state s) fav) (fun s ↦ mindActivity (G.state s) riv)
      Z tube hb upperBefore upperHit hc.2.1

end
end MindFormal.LeadConfidence
