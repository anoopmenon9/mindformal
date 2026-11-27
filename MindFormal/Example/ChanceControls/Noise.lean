import MindFormal.Example.ChanceControls.Experiment
import MindFormal.Run.RestartedExcursion
set_option linter.style.header false

/-! One original-innovation bill for every control, numeral preparation
and finite protocol plan. Every enclosure is derived on its own history;
only the constant loading matrix and source paths are shared. -/
namespace MindFormal.ChanceControls.Native
noncomputable section
open Set MeasureTheory Filter Protocol
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)

theorem box_from_driver (z : Preparation) (p : Plan) (ω : Ω)
    (hω : (experiment G hG z p).own.data.toPhysicalNoiseData.Good ω)
    (hn : ∀ t ∈ Icc (0 : ℝ) horizon, ∀ c,
      |((experiment G hG z p).supportHistory ω).driver t.toNNReal c| ≤ allowance) :
    ∀ t ∈ Icc (0 : ℝ) horizon, InCorridorBox (start z).val 1 1 radiusW radiusW
      (((experiment G hG z p).supportHistory ω).state t) := by
  let E := experiment G hG z p
  let B := box G hG z p
  let R := E.supportHistory ω
  have hz : R.state 0 = (E.start.state ω).val := physicalGlobal_state_zero R
  have hs : E.start.state ω ∈ B.starts := B.start_mem ω (mem_univ ω)
  have hh := R.box_closure (H := horizon) (t1 := horizon) (Ureg := B.inputs) le_rfl
    B.trace_cap (by rw [hz]; exact B.trace_start _ hs) B.rate_cap B.KW_nonneg B.Kv_nonneg
    (fun t ht ↦ B.input_mem hω (mem_univ ω) ht)
    (by rw [hz]; exact B.relation_cap _ hs)
    (by rw [hz]; exact B.value_cap _ hs)
    (fun t ht i ↦ hn t ht _)
    (fun t ht i j ↦ hn t ht _)
    (fun t ht i b τ ↦ hn t ht _)
    B.close_W B.close_v (by rw [hz]; exact B.close_x _ hs)
  intro t ht
  have h := (hh t ht).1
  rw [hz] at h
  exact h

theorem common_event :
    ∃ good : Set Ω, MeasurableSet good ∧ 99/100 < G.μ.real good ∧
      ∀ ω ∈ good, ∀ z : Preparation, ∀ p : Plan, GoodRun G hG z p ω := by
  let E := fun z p ↦ experiment G hG z p
  let full : Set Ω := {ω | ∀ z : Preparation, ∀ p : Plan,
    (E z p).own.data.toPhysicalNoiseData.Good ω ∧
      ∀ t : ℝ≥0, t ≤ horizon → ∀ c,
        ((E z p).supportHistory ω).driver t c =
          loadedSum (constantNoise.matrix c) G.brownian t ω}
  have ha : ∀ᵐ ω ∂G.μ, ω ∈ full := by
    apply ae_all_iff.mpr
    intro z
    apply ae_all_iff.mpr
    intro p
    have hg := physicalBrownian_good_ae (E z p).own.data.toPhysicalNoiseData
    have hc := (E z p).ownPath_constant constantNoise
    filter_upwards [hg, hc] with ω hgood hconst
    refine ⟨hgood, fun t ht c ↦ ?_⟩
    rw [(E z p).own_driver_eq hgood]
    exact hconst t ht c
  have hnull : G.μ fullᶜ = 0 := ae_iff.mp ha
  have hfull : MeasurableSet full := by
    simpa only [compl_compl] using (G.filtration.le 0 _ (hG fullᶜ hnull)).compl
  let p0 : Plan := default
  obtain ⟨good, hm, _, hp, hgood⟩ := (box G hG 0 p0).event le_rfl
  have he : good ∩ full =ᵐ[G.μ] good := by
    filter_upwards [ha] with ω hω
    simp [hω]
  have hmass : G.μ.real (good ∩ full) = G.μ.real good := by
    rw [measureReal_def, measureReal_def, measure_congr he]
  refine ⟨good ∩ full, hm.inter hfull, ?_, ?_⟩
  · rw [hmass]
    change 1-(box G hG 0 p0).errorProbability ≤ G.μ.real good at hp
    linarith [error_small G hG 0 p0]
  · intro ω hω z p
    have hf := hω.2 z p
    have hn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (c : Coord) :
        |((E z p).supportHistory ω).driver t.toNNReal c| < allowance := by
      have htH : t.toNNReal ≤ horizon := Real.toNNReal_le_iff_le_coe.mpr ht.2
      rw [hf.2 t.toNNReal htH c, ← (hω.2 0 p0).2 t.toNNReal htH c]
      exact ((hgood ω hω.1).2 t ht).2 c
    exact ⟨hf.1, fun t ht ↦
      ⟨box_from_driver G hG z p ω hf.1 (fun s hs c ↦ (hn s hs c).le) t ht, hn t ht⟩⟩

end
end MindFormal.ChanceControls.Native
