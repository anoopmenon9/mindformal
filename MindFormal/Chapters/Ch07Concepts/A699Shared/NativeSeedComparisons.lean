import MindFormal.Chapters.Ch07Concepts.A699Shared.SeedReferenceBattery
import MindFormal.Example.A699Shared.PricedBinarySeed
import MindFormal.Example.A699Shared.AcquiredPoolBattery
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.SeedComparisons
noncomputable section
open Set AstraCarried
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

theorem helpSeedProgram_total (b : Bool) (D : ℝ) (hD : D ∈ Icc (0 : ℝ) (1 / 1000))
    (η : ℝ) (hη : 0 < η) :
    0 < blockTime (helpSeedProgram b D hD η hη.le).duration
      (helpSeedProgram b D hD η hη.le).length :=
  appendSeed_time_pos _ _ _ _ _ _ _ hη

theorem harmSeedProgram_total (b : Bool) (D : ℝ) (hD : D ∈ Icc (0 : ℝ) (1 / 1000))
    (η : ℝ) (hη : 0 < η) :
    0 < blockTime (harmSeedProgram b D hD η hη.le).duration
      (harmSeedProgram b D hD η hη.le).length :=
  appendSeed_time_pos _ _ _ _ _ _ _ hη

/-- Native helping from the zero bank by full coholding and a positive
final seeding dose. Both recipients start below the declared awareness
bar. The high first whole remains aware while the recipient arrives;
the low arm rejects it with the same finite read aperture. Arbitrarily
small positive error is obtained with strictly positive original noise,
an explicit tube price, and a uniform full-history conditional bound. -/
theorem native_help (P : Parameters) (hrate : P.rate = 1) :
    ∃ (D : ℝ) (hD : D ∈ Ioo (0 : ℝ) (1/1000)), ∃ (η : ℝ) (hη : 0 < η),
    ∃ H : ℝ≥0, 0 < H ∧ ∀ ε : ℝ, 0 < ε → ε < 1/2 →
      PricedBinarySeed (Ω := Ω) (withAwareness P (1/50) (by norm_num))
        (fun b ↦ helpSeedProgram b D ⟨hD.1.le,hD.2.le⟩ η hη.le)
        (fun b ↦ helpSeedProgram_total b D _ η hη) id 1 0 H (1/50) ε := by
  let Q := withAwareness P (1/50) (by norm_num)
  obtain ⟨D,hD,η,hη,H,hH,hm⟩ := help_reference_battery Q
  refine ⟨D,hD,η,hη,H,hH,?_⟩
  intro ε hε hε2
  apply priced_binary_seed_of_battery
  exact native_priced_seed_battery_of_margins Q hrate _ _ _ _ H hH
    (by linarith [hD.1]) hε (by linarith) hm

/-- Native harm uses the complete two-pair bank. Raising the retained
first whole adds enough pool charge to suppress the recipient, whereas
the low arm admits it. All physical writers, noise rows and traces remain
in the acquisition and continuation; the signed chance gap is at least
1−2ε conditional on the respective complete acquired histories. -/
theorem native_harm (P : Parameters) (hrate : P.rate = 1) :
    ∃ (D : ℝ) (hD : D ∈ Ioo (0 : ℝ) (1/1000)), ∃ (η : ℝ) (hη : 0 < η),
    ∃ H : ℝ≥0, 0 < H ∧ ∀ ε : ℝ, 0 < ε → ε < 1/2 →
      PricedBinarySeed (Ω := Ω) (withAwareness P (1/50) (by norm_num))
        (fun b ↦ harmSeedProgram b D ⟨hD.1.le,hD.2.le⟩ η hη.le)
        (fun b ↦ harmSeedProgram_total b D _ η hη) (fun b ↦ !b) 2 0 H (1/50) ε := by
  let Q := withAwareness P (1/50) (by norm_num)
  obtain ⟨D,hD,η,hη,H,hH,hm⟩ := harm_reference_battery Q
  refine ⟨D,hD,η,hη,H,hH,?_⟩
  intro ε hε hε2
  apply priced_binary_seed_of_battery
  exact native_priced_seed_battery_of_margins Q hrate _ _ _ _ H hH
    (by linarith [hD.1]) hε (by linarith) hm

end
end MindFormal.A699Shared.SeedComparisons
