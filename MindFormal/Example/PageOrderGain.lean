import MindFormal.Example.PageOrder
import MindFormal.Example.PageGain
set_option linter.style.header false

/-! Initial actual gain and the positive native return in either pulse order. -/
namespace MindFormal.PageOrder
noncomputable section
open Set MeasureTheory PageFamily
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

theorem world_zero (forward : Bool) (B : EquationGround Ω (Coord 2))
    (hist : FiniteActionHistory (Fin 2)) (hc : ChronologicalHistory hist) (ω : Ω) :
    strictPastInput (world forward B).world 0 hist ω = 0 := by
  have hh : hasAct (actionPast 0 hist) = false := by
    simp only [hasAct, decide_eq_false_iff_not]
    rintro ⟨n, hn⟩
    simp only [actionPast] at hn
    split_ifs at hn with ht
    · have hp := hc.1 n 1 hn
      linarith
    · simp [emptyActionSlot] at hn
  rw [world_read]
  ext i
  norm_num [menu, phase, hh, not_lt.mpr trainEnd.coe_nonneg]

theorem world_return (forward : Bool) (B : EquationGround Ω (Coord 2))
    {s τ : ℝ} (hs : s ≤ trainEnd) (hist : FiniteActionHistory (Fin 2)) {n : ℕ}
    (hn : hist.val n = (τ, Sum.inl 1)) (hτs : τ < s) (ω : Ω) :
    strictPastInput (world forward B).world s hist ω 1 - display forward s 1 = parameters.a := by
  have hh : hasAct (actionPast s hist) = true := by
    simp only [hasAct, decide_eq_true_eq]
    exact ⟨n, by simp [actionPast, hn, hτs]⟩
  rw [world_read]
  unfold menu
  rw [phase_display forward hs, hh]
  simp

theorem gain_nonconstant (forward : Bool) (B : EquationGround Ω (Coord 2))
    (hB : CompletedEquationGround B) :
    ∀ᵐ ω ∂B.μ,
      actualGain ((experimentWorld parameters B hB horizon (world forward B)).supportHistory ω) 0 =
        parameters.m ∧ ∃ t ∈ Ioc (0 : ℝ) 1,
          parameters.m < actualGain
            ((experimentWorld parameters B hB horizon (world forward B)).supportHistory ω) t := by
  let E := experimentWorld parameters B hB horizon (world forward B)
  filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω hω
  let G := E.supportHistory ω
  let hist := ((G.toFinite horizon).coupledHistory false).val
  have hc : ChronologicalHistory hist := ((G.toFinite horizon).coupledHistory false).property
  have hi {t : ℝ} (ht : t ∈ Icc (0 : ℝ) horizon) :
      G.input t = strictPastInput (world forward B).world t hist ω :=
    input_from_native_history parameters B hB horizon (world forward B) ω hω horizon t ht
  apply gain_nonconstant_of_input parameters B hB horizon (world forward B) ω rfl rfl
    (by norm_num : (0 : ℝ) < 1)
  · rw [hi ⟨le_rfl, horizon.coe_nonneg⟩, world_zero forward B hist hc ω]
  · intro t ht
    have htT : t ≤ trainEnd := ht.2.trans (by norm_num [trainEnd])
    have htH : t ≤ horizon := ht.2.trans (by norm_num [horizon, trainEnd, queryLength])
    have hu : 1 ≤ G.input t (atom forward false) := by
      rw [hi ⟨ht.1.le, htH⟩]
      have hh := (world_acquisition forward B htT hist ω (atom forward false)).1
      rw [(plateau forward false ht).1] at hh
      simpa only [vector, ite_true, sub_nonneg] using hh
    exact hu.trans (Finset.single_le_sum (fun j _ ↦ G.input_nonneg t j)
      (Finset.mem_univ (atom forward false)))

end
end MindFormal.PageOrder
