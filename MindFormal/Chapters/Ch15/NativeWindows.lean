import MindFormal.Chapters.Ch15.NativeMargins
set_option linter.style.header false

namespace MindFormal.Transactions
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators NNReal ENNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Release brackets calculated from the preceding reference window and the
native pause. The zero slot has the native initial release. -/
def windowRelease (edge : ℕ → ℝ) (pause : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => edge k + pause

/-- Local read moduli and reference margins determine an entire finite native
prefix. Releases are derived recursively from actual preceding marks. This
pathwise lemma is used below only after the full own-noise tube is proved. -/
theorem reference_native_prefix (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (y : ℝ → PhysicalState N n T Λ) (c : Bool) (K : ℕ)
    {error clearance : ℝ} (guardMod scoreMod : Fin N → ℝ)
    (_he : 0 ≤ error) (hgc : ∀ j, 0 ≤ guardMod j) (hsc : ∀ j, 0 ≤ scoreMod j)
    (hclose : error < clearance)
    (tube : ∀ t ∈ Icc (0 : ℝ) H, ‖(G.realPath t).val - (y t).val‖ ≤ error)
    (guardLip : ∀ t ∈ Icc (0 : ℝ) H, ∀ x : PhysicalState N n T Λ,
      ‖x.val - (y t).val‖ ≤ clearance → ∀ j,
      |G.reads.guards c x j - G.reads.guards c (y t) j| ≤
        guardMod j * ‖x.val - (y t).val‖)
    (scoreLip : ∀ t ∈ Icc (0 : ℝ) H, ∀ x : PhysicalState N n T Λ,
      ‖x.val - (y t).val‖ ≤ clearance → ∀ j,
      |G.reads.scores c x j - G.reads.scores c (y t) j| ≤
        scoreMod j * ‖x.val - (y t).val‖)
    (lo hi : ℕ → ℝ) (winner : ℕ → Fin N)
    (htimes : ∀ k ≤ K, 0 ≤ lo k ∧ lo k ≤ hi k ∧ hi k ≤ H)
    (hreleases : ∀ k ≤ K, windowRelease hi (G.pause c) k ≤ hi k)
    (before : ∀ k ≤ K, ∀ t ∈ Ico (windowRelease lo (G.pause c) k) (lo k), ∀ j,
      G.reads.guards c (y t) j + guardMod j * error < 0)
    (qualifies : ∀ k ≤ K, guardMod (winner k) * error ≤ G.reads.guards c (y (hi k)) (winner k))
    (dominates : ∀ k ≤ K, ∀ t ∈ Icc (lo k) (hi k), ∀ j, j ≠ winner k →
      guardMod (winner k) * error ≤ G.reads.guards c (y t) (winner k) ∧
      G.reads.scores c (y t) j + scoreMod j * error <
        G.reads.scores c (y t) (winner k) - scoreMod (winner k) * error) :
    ∀ k ≤ K, ∃ t ∈ Icc (lo k) (hi k), ((G.native H c).search k).event =
      some (t, winner k) := by
  let S := G.native H c
  have hstep (k : ℕ) (hk : k ≤ K)
      (hr : S.release k ∈ Icc (windowRelease lo (G.pause c) k)
        (windowRelease hi (G.pause c) k)) :
      ∃ t ∈ Icc (lo k) (hi k), (S.search k).event = some (t,winner k) := by
    have hd : 0 ≤ windowRelease lo (G.pause c) k := by
      cases k with
      | zero => exact le_rfl
      | succ k =>
        exact add_nonneg (htimes k (by omega)).1 (G.pause_pos c).le
    apply native_window_enclosure (S.search k)
      (fun t ↦ G.reads.guards c (y t)) (fun t ↦ G.reads.scores c (y t))
      (fun _ j ↦ guardMod j * error) (fun _ j ↦ scoreMod j * error)
      (winner k) hr.1 (htimes k hk).2.1
      (hr.2.trans (hreleases k hk)) (htimes k hk).2.2
    · intro t ht j
      have ht' : t ∈ Icc (0 : ℝ) H :=
        ⟨(le_min hd (htimes k hk).1).trans ht.1, ht.2.trans (htimes k hk).2.2⟩
      exact (guardLip t ht' (G.realPath t) ((tube t ht').trans hclose.le) j).trans
        (mul_le_mul_of_nonneg_left (tube t ht') (hgc j))
    · intro t ht j
      have ht' : t ∈ Icc (0 : ℝ) H :=
        ⟨(htimes k hk).1.trans ht.1, ht.2.trans (htimes k hk).2.2⟩
      exact (scoreLip t ht' (G.realPath t) ((tube t ht').trans hclose.le) j).trans
        (mul_le_mul_of_nonneg_left (tube t ht') (hsc j))
    · exact before k hk
    · exact qualifies k hk
    · exact dominates k hk
  intro k
  induction k with
  | zero =>
    intro hk
    exact hstep 0 hk (by simp [S, (G.native H c).initial_release, windowRelease])
  | succ k ih =>
    intro hk
    obtain ⟨t,ht,hevent⟩ := ih (by omega)
    apply hstep (k+1) hk
    rw [S.next_release k t (winner k) hevent]
    exact ⟨add_le_add ht.1 le_rfl, add_le_add ht.2 le_rfl⟩

end
end MindFormal.Transactions
