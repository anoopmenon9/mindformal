import MindFormal.Example.CashDirect.Box
import MindFormal.Run.RestartedExcursion

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CashDirect
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)

theorem box_from_driver (changed : Bool) (ω : Ω)
    (hω : (experiment G hG changed).own.data.toPhysicalNoiseData.Good ω)
    (hn : ∀ t ∈ Icc (0:ℝ) horizon, ∀ c,
      |((experiment G hG changed).supportHistory ω).driver t.toNNReal c| ≤ allowance) :
    ∀ t ∈ Icc (0:ℝ) horizon, InCorridorBox start.val 1 3 (1/1000000000000) 2
      (((experiment G hG changed).supportHistory ω).state t) := by
  let E := experiment G hG changed
  let B := box G hG changed
  let R := E.supportHistory ω
  have hz : R.state 0=(E.start.state ω).val := physicalGlobal_state_zero R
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

/-- The constant primitive matrix identifies both original own drivers with
the same original Brownian sources. One excursion event pays both arms;
the second enclosure adds only a null-set identification, with no new bill. -/
theorem common_event :
    ∃ good : Set Ω, MeasurableSet good ∧
      1-(box G hG false).errorProbability ≤ G.μ.real good ∧
      99/100 < G.μ.real good ∧
      ∀ ω ∈ good, ∀ changed : Bool, GoodRun G hG changed ω := by
  let E := fun changed ↦ experiment G hG changed
  let full : Set Ω := {ω | ∀ changed : Bool,
    (E changed).own.data.toPhysicalNoiseData.Good ω ∧
      ∀ t : ℝ≥0, t ≤ horizon → ∀ c,
        ((E changed).supportHistory ω).driver t c =
          loadedSum (constantNoise.matrix c) G.brownian t ω}
  have ha : ∀ᵐ ω ∂G.μ, ω ∈ full := by
    apply ae_all_iff.mpr
    intro changed
    have hg := physicalBrownian_good_ae (E changed).own.data.toPhysicalNoiseData
    have hc := (E changed).ownPath_constant constantNoise
    filter_upwards [hg,hc] with ω hgood hconst
    refine ⟨hgood,fun t ht c ↦ ?_⟩
    rw [(E changed).own_driver_eq hgood]
    exact hconst t ht c
  have hnull : G.μ fullᶜ=0 := ae_iff.mp ha
  have hfull : MeasurableSet full := by
    simpa only [compl_compl] using (G.filtration.le 0 _ (hG fullᶜ hnull)).compl
  obtain ⟨good,hm,_,hp,hgood⟩ := (box G hG false).event le_rfl
  change 1-(box G hG false).errorProbability ≤ G.μ.real good at hp
  have he : good ∩ full =ᵐ[G.μ] good := by
    filter_upwards [ha] with ω hω
    simp [hω]
  have hmass : G.μ.real (good ∩ full)=G.μ.real good := by
    rw [measureReal_def,measureReal_def,measure_congr he]
  refine ⟨good ∩ full,hm.inter hfull,by rwa [hmass],by
    rw [hmass]; linarith [error_small G hG false],?_⟩
  intro ω hω changed
  have hf := hω.2 changed
  have hn (t : ℝ) (ht : t ∈ Icc (0:ℝ) horizon) (c : Coord) :
      |((E changed).supportHistory ω).driver t.toNNReal c| < allowance := by
    have htH : t.toNNReal ≤ horizon := Real.toNNReal_le_iff_le_coe.mpr ht.2
    rw [hf.2 t.toNNReal htH c,← (hω.2 false).2 t.toNNReal htH c]
    exact ((hgood ω hω.1).2 t ht).2 c
  exact ⟨hf.1,fun t ht ↦
    ⟨box_from_driver G hG changed ω hf.1 (fun s hs c ↦ (hn s hs c).le) t ht,hn t ht⟩⟩

end
end MindFormal.CashDirect
