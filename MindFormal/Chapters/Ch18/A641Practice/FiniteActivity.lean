import MindFormal.Run.A641Practice.WeightedResidue
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- AS4.2--AS4.3 on the full finite continuation: the exact logarithmic
charging and descending deadlines, with a distinct strict departure
after the boundary instant. Positive original noise pays its 2b margin. -/
@[clause "23.8" 6]
theorem result_23_8_6_L646 {G : PhysicalGlobalData N n T Λ} {i : Fin N} {l : Λ}
    {z ρ ell U UI Q₀ X bar noise H : ℝ}
    (Q : DepartureEnclosure G i l z ρ ell U UI Q₀ X bar noise H) :
    0 < Q.charge ∧
    (∀ s ∈ Icc Q.charge H, G.target i s ≤ z) ∧
    (∀ t ∈ Icc Q.exit H, G.x t i ≤ bar ∧ (Q.exit < t → G.x t i < bar)) ∧
    (∀ (ρs : Λ → ℝ) (positive : Bool) (a ell U UI Qmin z b : ℝ)
      (_E : WeightedDeparture G i ρs positive a H ell U UI Qmin z b),
      (∀ s ∈ Ioc a H, G.target i s ≤ z) ∧
      (referenceActivity G.data.activity.ν z (G.x a i) (H-a)+2*b < bar → G.x H i < bar)) ∧
    (∀ a lo hi b, ActivityWindow G i a H lo hi b →
      bar+2*b ≤ G.x a i → bar+2*b ≤ lo → ∀ t ∈ Icc a H, bar ≤ G.x t i) := by
  refine ⟨Q.charge_positive,fun _ hs ↦ Q.target_cap hs,fun _ ht ↦ Q.departure ht,?_,?_⟩
  · intro ρs positive a ell U UI Qmin z b E
    exact ⟨fun _ hs ↦ E.target_cap hs,E.window.depart_by⟩
  · intro a lo hi b E
    exact E.residence

/-- AS4.4's return threshold is a held complete-target calculation.
The native result uses a persistent lower envelope; the separate upper
envelope excludes every hit through the finite deadline. -/
@[clause "23.8" 7]
theorem result_23_8_7_L646 {G : PhysicalGlobalData N n T Λ} {i : Fin N}
    {a H lo hi noise bar : ℝ} (Q : ActivityWindow G i a H lo hi noise) (hH : a < H) :
    (∀ z (_hz : 0 < z) (_hz₁ : z < 1-G.data.activity.g)
      (r : RequiredRaw G.data.transform G.data.activity.g z
        (rivalPool G.data (G.input H) (G.pulse H) (G.state H) i)) (δe : ℝ),
      z ≤ residueTarget G.data (G.input H) (G.pulse H) (G.state H) i
        (G.data.residue (mindTrace (G.state H) i)+δe) ↔
      residueDebt G.data (G.input H) (G.pulse H) (G.state H) i r
        (G.data.residue (mindTrace (G.state H) i)) ≤ δe) ∧
    (∀ z, bar ≤ referenceActivity G.data.activity.ν z (G.x a i) (H-a) ↔
      deadlineTarget G.data.activity.ν (H-a) (G.x a i) bar ≤ z) ∧
    (deadlineTarget G.data.activity.ν (H-a) (G.x a i) (bar+2*noise) ≤ lo → bar ≤ G.x H i) ∧
    (G.x a i+2*noise < bar →
      referenceActivity G.data.activity.ν hi (G.x a i) (H-a)+2*noise < bar →
      ∀ t ∈ Icc a H, G.x t i < bar) :=
by
  refine ⟨?_,(deadline_target G.data.activity.ν_pos (sub_pos.mpr hH)).2,
    Q.return_by hH,Q.no_hit⟩
  intro z hz hz₁ r δe
  rw [residue_target_requirement G.data (G.input H) (G.pulse H) (G.state H) i hz hz₁ r]
  dsimp only [residueDebt]
  constructor <;> intro h <;> linarith

end
end MindFormal.A641Practice
