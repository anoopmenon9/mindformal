import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
open Set

/-- A genuine first-exit bootstrap. A continuous scalar monitor starts
strictly below its wall; the integral-equation estimates improve every
closed prefix inside the wall to a strict endpoint bound. Consequently no
first contact occurs. The wall is a proof device, never a state clamp. -/
theorem strict_bootstrap {H wall : ℝ} (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc 0 H)) (h0 : f 0 < wall)
    (improve : ∀ t ∈ Icc 0 H, (∀ s ∈ Icc 0 t, f s ≤ wall) → f t < wall) :
    ∀ t ∈ Icc 0 H, f t < wall := by
  intro t ht
  by_contra hn
  have hwt : wall ≤ f t := le_of_not_gt hn
  have hne : ({s ∈ Icc (0 : ℝ) t | f s = wall} : Set ℝ).Nonempty := by
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc ht.1
      (hf.mono (Icc_subset_Icc le_rfl ht.2)) ⟨h0.le, hwt⟩
    exact ⟨s, hs, he⟩
  have hclosed : IsClosed ({s ∈ Icc (0 : ℝ) t | f s = wall} : Set ℝ) :=
    (hf.mono (Icc_subset_Icc le_rfl ht.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  obtain ⟨s, hs, hmin⟩ :=
    (isCompact_Icc.of_isClosed_subset hclosed (fun _ h ↦ h.1)).exists_isMinOn
      hne continuous_id.continuousOn
  have hbefore : ∀ u ∈ Icc 0 s, f u ≤ wall := by
    intro u hu
    by_contra hnu
    have hwu : wall < f u := lt_of_not_ge hnu
    obtain ⟨v, hv, he⟩ := intermediate_value_Icc hu.1
      (hf.mono (Icc_subset_Icc le_rfl (hu.2.trans (hs.1.2.trans ht.2))))
      ⟨h0.le, hwu.le⟩
    have hsv : s ≤ v := hmin ⟨⟨hv.1, hv.2.trans (hu.2.trans hs.1.2)⟩, he⟩
    have hue : u = s := le_antisymm hu.2 (hsv.trans hv.2)
    rw [hue, hs.2] at hwu
    exact (lt_irrefl _) hwu
  exact (ne_of_lt (improve s ⟨hs.1.1, hs.1.2.trans ht.2⟩ hbefore)) hs.2

end MindFormal.CompanionNoisePilot
