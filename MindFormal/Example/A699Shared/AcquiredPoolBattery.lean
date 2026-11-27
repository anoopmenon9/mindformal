import MindFormal.Example.A699Shared.IdealPoolBattery
import MindFormal.Example.A699Shared.PulsePoolBattery
import MindFormal.Example.A699Shared.PricedBatteryUnion
import MindFormal.Example.AstraCarried.ReferenceParameters
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory AstraCarried
open scoped NNReal

def withAwareness (P : Parameters) (α : ℚ) (hα : 0 ≤ α) : Parameters :=
  { P with awareness := α, awareness_nonneg := hα }

theorem blockBank_gain_congr {N : ℕ} (P Q : Parameters) (hm : P.m = Q.m)
    (a : ℕ → Fin N → ℝ) (d : ℕ → ℝ) (W : RelationBank N) (k : ℕ) :
    blockBank P a d W k = blockBank Q a d W k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [blockBank, ih]
    unfold AstraCarried.heldBank
    rw [hm]

/-- Evaluated strict full-pool margins on banks computed by the complete
finite writer programs produce one native battery from the plain start.
The aperture, positive rational bar and finite pulse are chosen before
the positive gain and all positive innovations. Each history has one
acquired trace and one positive-probability entrance shared by all views.
Good contents arrive and remain jointly aware on the second half of the
read; wrong contents never arrive, including during the launch pulse.
No acquired bank, successful calibration or conditional read probability
is supplied. The conclusion includes the explicit positive CT1 product/energy bill
for the very same entrance and its constructed activity-only control. -/
theorem acquired_pool_battery {Ω I V : Type*} [MeasurableSpace Ω] [Finite I]
    [Fintype V] [Inhabited V] {N : ℕ} (P : Parameters) (hrate : P.rate = 1)
    (program : I → BlockProgram N) (input : V → Fin N → ℝ)
    (hinput : ∀ v j, 0 ≤ input v j) (cue : V → Fin N)
    (good bad : I → V → Finset (Fin N))
    (hgood : ∀ ι v j, j ∈ good ι v → 0 < heldTarget
      (blockBank (P.withGain 1 (by norm_num)) (program ι).level
        (program ι).duration 0 (program ι).length)
      (input v) (cueActivity {cue v} (1 / 5)) j)
    (hbad : ∀ ι v j, j ∈ bad ι v → heldSurplus
      (blockBank (P.withGain 1 (by norm_num)) (program ι).level
        (program ι).duration 0 (program ι).length)
      (input v) (cueActivity {cue v} (1 / 5)) j < 0)
    (hunfed : ∀ ι v j, j ∈ good ι v ∪ bad ι v → j ≠ cue v) :
    ∃ (α : ℚ) (hα : 0 < α) (H : ℝ≥0), 0 < H ∧ ∃ (U : ℝ) (hU : 0 < U),
      ∀ ε : ℝ, 0 < ε → ε < 1 → JointPricedNativeBattery (Ω := Ω)
        (withAwareness P α hα.le) program
        (fun v ↦ Calendar.pulseThen (cueActivity {cue v} U) (input v)
          (cueActivity_nonnegative _ hU.le) (hinput v) (singleLaunch P))
        (fun ι v ↦ poolReadSpec (good ι v) (bad ι v) (singleLaunch P) H)
        (singleLaunch P+H) α ε := by
  let W := fun j : I × V ↦ blockBank (P.withGain 1 (by norm_num))
    (program j.1).level (program j.1).duration 0 (program j.1).length
  obtain ⟨H,hH,α,hα,η,hη,hηα,hideal⟩ := ideal_pool_battery P W
    (fun j ↦ input j.2) (fun j ↦ hinput j.2) (fun j ↦ cue j.2)
    (fun j ↦ good j.1 j.2) (fun j ↦ bad j.1 j.2)
    (fun j ↦ hgood j.1 j.2) (fun j ↦ hbad j.1 j.2) (fun j ↦ hunfed j.1 j.2)
  obtain ⟨U,hU,hmargins⟩ := pulse_pool_battery P W (fun j ↦ input j.2)
    (fun j ↦ hinput j.2) (fun j ↦ cue j.2) (fun j ↦ good j.1 j.2)
    (fun j ↦ bad j.1 j.2) (fun j ↦ hunfed j.1 j.2) H hη hηα hideal
  refine ⟨α,hα,H,hH,U,hU,?_⟩
  intro ε hε hε1
  let Q := withAwareness P α hα.le
  apply native_priced_battery_joint
  apply native_priced_battery_of_margins Q hrate _ _ _ _ (by
    exact lt_add_of_le_of_pos (singleLaunch P).coe_nonneg hH) hη
  · exact div_pos hε (by exact_mod_cast Fintype.card_pos)
  · apply (div_lt_iff₀ (show (0 : ℝ) < Fintype.card V by
      exact_mod_cast Fintype.card_pos)).mpr
    have hc : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
    linarith
  · intro j r hr
    have hb := blockBank_gain_congr (P.withGain 1 (by norm_num))
      (Q.withGain 1 (by norm_num)) rfl (program j.1).level
      (program j.1).duration 0 (program j.1).length
    have hh := hmargins j r hr
    dsimp only [W] at hh
    rw [hb] at hh
    rw [reference_parameters_congr _ P Q rfl] at hh
    exact hh

end
end MindFormal.A699Shared
