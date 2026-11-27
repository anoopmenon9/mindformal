import MindFormal.Tools.CompanionNoisePilot.Bootstrap
import Mathlib.Topology.Order.Lattice
import Mathlib.Data.Finset.Lattice.Fold
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
open Set

/-- Simultaneous first-exit closure for finitely many normalized monitors.
Each monitor may have its own strict endpoint estimate under the common
closed prefix. Negative monitors are allowed. -/
theorem finite_strict_bootstrap {J : Type*} [Finite J] [Nonempty J]
    {H : ℝ} (f : J → ℝ → ℝ)
    (hc : ∀ j, ContinuousOn (f j) (Icc 0 H)) (h0 : ∀ j, f j 0 < 1)
    (improve : ∀ t ∈ Icc (0 : ℝ) H,
      (∀ j s, s ∈ Icc (0 : ℝ) t → f j s ≤ 1) → ∀ j, f j t < 1) :
    ∀ j t, t ∈ Icc (0 : ℝ) H → f j t < 1 := by
  classical
  let := Fintype.ofFinite J
  let F := fun t ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f j t)
  have hb : ∀ t ∈ Icc (0 : ℝ) H, F t < 1 := by
    apply strict_bootstrap F
    · exact ContinuousOn.finset_sup'_apply _ (fun j _ ↦ hc j)
    · exact (Finset.sup'_lt_iff _).mpr (fun j _ ↦ h0 j)
    · intro t ht hp
      apply (Finset.sup'_lt_iff _).mpr
      intro j _
      apply improve t ht _ j
      intro k s hs
      exact ((Finset.sup'_le_iff _ _).mp (hp s hs)) k (Finset.mem_univ k)
  intro j t ht
  exact (Finset.le_sup' (f := fun j ↦ f j t) (Finset.mem_univ j)).trans_lt (hb t ht)

end MindFormal.CompanionNoisePilot
