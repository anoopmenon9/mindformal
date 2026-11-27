import MindFormal.Run.A881AcquiredRoutes.GlobalQuery
import MindFormal.Run.A881AcquiredRoutes.ReadMargins
set_option linter.style.header false

/-! Activity-only read margins refer to the actual IV searches and their
actual refractory releases. A cap below iota derives the quiet calendar;
qualified-release margins derive the winner without assigning a calendar. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set CountableContinuationRepair

variable {N n : ℕ} {T : Type*} [Fintype T]

def nativeFocusSearch (G : PhysicalGlobalData N n T Unit) (α ι H : ℝ) (k : ℕ)
    (hg : ∀ (z : PhysicalState N n T Unit) i,
      G.reads.guards true z i = min (mindActivity z.val i - α) (mindActivity z.val i - ι))
    (hs : ∀ (z : PhysicalState N n T Unit) i,
      G.reads.scores true z i = mindActivity z.val i) :
    NativeSearch
      (fun t i => min (mindActivity (G.state t) i - α) (mindActivity (G.state t) i - ι))
      (fun t i => mindActivity (G.state t) i) ((G.native H true).release k) H :=
  ((G.native H true).search k).reindex
    (by funext t i; exact hg (G.realPath t) i)
    (by funext t i; exact hs (G.realPath t) i) rfl

theorem nativeFocusSearch_event (G : PhysicalGlobalData N n T Unit) (α ι H : ℝ) (k : ℕ)
    (hg : ∀ (z : PhysicalState N n T Unit) i,
      G.reads.guards true z i = min (mindActivity z.val i - α) (mindActivity z.val i - ι))
    (hs : ∀ (z : PhysicalState N n T Unit) i,
      G.reads.scores true z i = mindActivity z.val i) :
    (nativeFocusSearch G α ι H k hg hs).event = ((G.native H true).search k).event :=
  NativeSearch.reindex_event _ _ _ _

theorem global_quiet_focus (G : PhysicalGlobalData N n T Unit) {α ι H : ℝ}
    (hg : ∀ (z : PhysicalState N n T Unit) i,
      G.reads.guards true z i = min (mindActivity z.val i - α) (mindActivity z.val i - ι))
    (hcap : ∀ t ∈ Icc 0 H, ∀ i, mindActivity (G.state t) i < ι) :
    (∀ k, ((G.native H true).search k).event = none) ∧
      ∀ t ∈ Icc 0 H, ∀ i, G.pulse t i = 0 := by
  have he : ((G.native H true).search 0).event = none := by
    apply (native_none_iff _).mpr
    intro t ht i
    rw [(G.native H true).initial_release] at ht
    rw [hg]
    exact (min_le_right _ _).trans_lt (sub_neg.mpr (hcap t ht i))
  have hall (k) := native_terminal_after (G.native H true) 0 k (Nat.zero_le k) he
  refine ⟨hall, ?_⟩
  intro t ht i
  rw [physicalGlobal_native_focus_field G H t ht i]
  simp only [nativeFocusPulse, hall, reduceCtorEq, false_and, exists_false, ite_false]

theorem global_focus_at_release (G : PhysicalGlobalData N n T Unit)
    {α ι ε H : ℝ} (k : ℕ)
    (hg : ∀ (z : PhysicalState N n T Unit) i,
      G.reads.guards true z i = min (mindActivity z.val i - α) (mindActivity z.val i - ι))
    (hs : ∀ (z : PhysicalState N n T Unit) i,
      G.reads.scores true z i = mindActivity z.val i)
    (y : ℝ → Fin N → ℝ) (w : Fin N)
    (hr : (G.native H true).release k ≤ H)
    (he : ∀ i, |mindActivity (G.state ((G.native H true).release k)) i -
      y ((G.native H true).release k) i| ≤ ε)
    (hw : max α ι + ε ≤ y ((G.native H true).release k) w)
    (hm : ∀ j, j ≠ w → y ((G.native H true).release k) j + 2 * ε <
      y ((G.native H true).release k) w) :
    ((G.native H true).search k).event = some ((G.native H true).release k, w) := by
  rw [← nativeFocusSearch_event G α ι H k hg hs]
  exact native_focus_at_release (nativeFocusSearch G α ι H k hg hs) hr he w hw hm

end
end MindFormal.A881AcquiredRoutes
