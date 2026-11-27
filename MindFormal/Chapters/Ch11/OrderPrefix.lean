import MindFormal.Chapters.Ch11.RoleCertificate
import MindFormal.Example.PageOrderArithmetic
import MindFormal.Example.PageOrderNoise
set_option linter.style.header false

/-! PG1.7–8 instantiated for both orders of the same two pulses. -/
namespace MindFormal.PageOrder
noncomputable section
open Set MeasureTheory Page PageFamily Filter
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω (Coord 2))
  (hB : CompletedEquationGround B) (forward : Bool)
local notation "P" => parameters
local notation "W" => world forward B
local notation "E" => experimentWorld P B hB horizon W

theorem prefix_on_noise :
    ∀ᵐ ω ∂B.μ, ω ∉ (E).ownExcursion billedRow (fun _ ↦ noiseLevel) (fun _ ↦ 0) horizon →
      ∀ t ∈ Icc (0 : ℝ) trainEnd,
        (∀ i j, |mindRelation (((E).supportHistory ω).state t) i j| < relationCap) ∧
        ∀ i j, |mindRelation (((E).supportHistory ω).state t) i j -
          roleDose P B hB horizon W ω cut
            (inputJump forward) (targetJump forward) i j t| ≤ error := by
  have herror (t : ℝ) (ht : t ≤ (trainEnd : ℝ)) :
      roleLinkError P 1 1 relationCap (jumpVariation cut (targetJump forward) t)
        noiseLevel noiseLevel t ≤ error :=
    (role_budgets_mono P (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num [relationCap]) (by norm_num [noiseLevel]) (variation_bound forward t) ht).2.1
  have hp := role_prefix_certificate P B hB horizon W trainEnd cut
    (inputJump forward) (targetJump forward) cut_nonneg rfl (by norm_num)
    (by norm_num [noiseLevel]) (by norm_num [relationCap]) acquisition_numbers.2.2.2
    (fun s _ i ↦ display_bounds forward s i)
    (fun s _ i ↦ congrFun (display_model forward s) i)
    (Eventually.of_forall fun ω ↦ Eventually.of_forall fun s hs hist _ i ↦
      world_acquisition forward B hs.2 hist ω i)
    ((add_le_add le_rfl (herror trainEnd le_rfl)).trans_lt acquisition_numbers.2.2.1)
  filter_upwards [hp, billed_driver P B hB horizon W noiseLevel] with ω hp hn hbad t ht
  have hsub {s : ℝ} (hs : s ∈ Icc (0 : ℝ) trainEnd) : s ∈ Icc (0 : ℝ) horizon :=
    ⟨hs.1, hs.2.trans (by norm_num [horizon, trainEnd, queryLength])⟩
  have hh := hp (fun s hs i ↦ hn hbad s (hsub hs) (.inr i))
    (fun s hs i j ↦ hn hbad s (hsub hs) (.inl (i, j))) t ht
  exact ⟨hh.1, fun i j ↦ (hh.2.2 i j).trans (herror t ht.2)⟩

end
end MindFormal.PageOrder
