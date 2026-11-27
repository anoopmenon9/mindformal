import MindFormal.Example.LeadConfidence.NativeContact
import MindFormal.Tools.ContinuousLevelHit
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The exact held race reaches its native first answer at the upper scalar
boundary. The proof uses every output guard and the actual open release. -/
theorem native_upper_boundary (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (fav riv : Fin N) {a S L r : ℝ}
    (hL : L=2*a-S) (hLp : 0 < L) (hr : r ∈ Icc (0:ℝ) H)
    (Z : ℝ → ℝ)
    (read : ∀ t ∈ Icc (0:ℝ) H, ∀ i ∈ ({fav,riv}:Set (Fin N)),
      0 ≤ G.reads.guards false (G.realPath t) i ↔ a ≤ mindActivity (G.state t) i)
    (others : ∀ t ∈ Icc (0:ℝ) r, ∀ i, i ∉ ({fav,riv}:Set (Fin N)) →
      G.reads.guards false (G.realPath t) i < 0)
    (matchFav : ∀ t ∈ Icc (0:ℝ) r, mindActivity (G.state t) fav=(S+Z t)/2)
    (matchRiv : ∀ t ∈ Icc (0:ℝ) r, mindActivity (G.state t) riv=(S-Z t)/2)
    (before : ∀ t ∈ Ico (0:ℝ) r, |Z t| < L) (hit : Z r=L) :
    ((G.native H false).search 0).event=some (r,fav) ∧
      mindActivity (G.state r) fav-mindActivity (G.state r) riv=L := by
  have hqual : 0 ≤ G.reads.guards false (G.realPath r) fav :=
    (read r hr fav (by simp)).mpr (by rw [matchFav r ⟨hr.1,le_rfl⟩,hit]; linarith)
  obtain ⟨t,ht,he⟩ := native_first_certificate ((G.native H false).search 0) fav
    (L := r) (U := r) (by rw [(G.native H false).initial_release]; exact hr.1) hr.2
    (fun s hs hsr i ↦ by
      rw [(G.native H false).initial_release] at hs
      have hsH : s ∈ Icc (0:ℝ) H := ⟨hs,hsr.le.trans hr.2⟩
      by_cases hi : i ∈ ({fav,riv}:Set (Fin N))
      · apply lt_of_not_ge
        intro hq
        have hx := (read s hsH i hi).mp hq
        have hz := abs_lt.mp (before s ⟨hs,hsr⟩)
        rcases hi with heq | heq
        · have hei : i=fav := heq
          subst i
          rw [matchFav s ⟨hs,hsr.le⟩] at hx
          linarith
        · have hei : i=riv := heq
          subst i
          rw [matchRiv s ⟨hs,hsr.le⟩] at hx
          linarith
      · exact others s ⟨hs,hsr.le⟩ i hi) hqual
    (fun s hs i hi hq ↦ by
      have hs' : s=r := le_antisymm hs.2 hs.1
      subst s
      have hir : i=riv := by
        by_contra hn
        have hnot : i ∉ ({fav,riv}:Set (Fin N)) := by simp [hi,hn]
        exact not_le_of_gt (others r ⟨hr.1,le_rfl⟩ i hnot) hq
      subst i
      have hx := (read r hr riv (by simp)).mp hq
      rw [matchRiv r ⟨hr.1,le_rfl⟩,hit] at hx
      exfalso
      linarith)
  have htr : t=r := le_antisymm ht.2 ht.1
  subst t
  refine ⟨he,?_⟩
  rw [matchFav r ⟨hr.1,le_rfl⟩,matchRiv r ⟨hr.1,le_rfl⟩,hit]
  ring

end
end MindFormal.LeadConfidence
