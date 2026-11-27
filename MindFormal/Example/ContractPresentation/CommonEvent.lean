import MindFormal.Example.ContractPresentation.Certificate

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! The source uses one common set of innovations for its two presentations.
Constant positive rows identify both original own drivers with those sources;
the second enclosure therefore costs no additional martingale allowance. -/
namespace MindFormal.ContractPresentation
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

theorem box_from_driver (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10000000)
    (reverse expanded : Bool) (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ω : Ω) (hω : (experiment ε hε reverse expanded G hG).own.data.toPhysicalNoiseData.Good ω)
    (hn : ∀ t ∈ Icc (0:ℝ) 3, ∀ c,
      |((experiment ε hε reverse expanded G hG).supportHistory ω).driver t.toNNReal c| ≤ ε) :
    ∀ t ∈ Icc (0:ℝ) 3, InCorridorBox (start reverse).val 1 1 (20*ε) (4/5)
      (((experiment ε hε reverse expanded G hG).supportHistory ω).state t) := by
  let E := experiment ε hε reverse expanded G hG
  let B := box ε hε hsmall reverse expanded G hG
  let R := E.supportHistory ω
  have hz : R.state 0 = (E.start.state ω).val := physicalGlobal_state_zero R
  have hs : E.start.state ω ∈ B.starts := B.start_mem ω (mem_univ ω)
  have hh := R.box_closure (H := 3) (t1 := 3) (Ureg := B.inputs) le_rfl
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

theorem common_event (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10000000) (reverse : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1-360*Real.exp (-(1/(6*ε^2))) ≤ G.μ.real good ∧
      ∀ ω ∈ good, ∀ expanded : Bool,
        let E := experiment ε hε reverse expanded G hG
        E.own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ∈ Icc (0:ℝ) 3,
          InCorridorBox (start reverse).val 1 1 (20*ε) (4/5) ((E.supportHistory ω).state t) ∧
          ∀ c, |(E.supportHistory ω).driver t.toNNReal c| < ε := by
  let E := fun expanded ↦ experiment ε hε reverse expanded G hG
  let full : Set Ω := {ω | ∀ expanded : Bool,
    (E expanded).own.data.toPhysicalNoiseData.Good ω ∧
      ∀ t : ℝ≥0, t ≤ 3 → ∀ c,
        ((E expanded).supportHistory ω).driver t c =
          loadedSum ((constantNoise ε).matrix c) G.brownian t ω}
  have ha : ∀ᵐ ω ∂G.μ, ω ∈ full := by
    apply ae_all_iff.mpr
    intro expanded
    have hg := physicalBrownian_good_ae (E expanded).own.data.toPhysicalNoiseData
    have hc := (E expanded).ownPath_constant (constantNoise ε)
    filter_upwards [hg,hc] with ω hgood hconst
    refine ⟨hgood,fun t ht c ↦ ?_⟩
    rw [(E expanded).own_driver_eq hgood]
    exact hconst t ht c
  have hnull : G.μ fullᶜ = 0 := ae_iff.mp ha
  have hfull : MeasurableSet full := by
    simpa only [compl_compl] using (G.filtration.le 0 _ (hG fullᶜ hnull)).compl
  obtain ⟨good,hm,hp,hgood⟩ := finite_event ε hε hsmall reverse false G hG
  refine ⟨good ∩ full,hm.inter hfull,?_,?_⟩
  · have he : good ∩ full =ᵐ[G.μ] good := by
      filter_upwards [ha] with ω hω
      simp [hω]
    rw [measureReal_def,measure_congr he]
    exact hp
  · intro ω hω expanded
    have hf := hω.2 expanded
    refine ⟨hf.1,?_⟩
    have hn (t : ℝ) (ht : t ∈ Icc (0:ℝ) 3) (c : Coord) :
        |((E expanded).supportHistory ω).driver t.toNNReal c| < ε := by
      have ht3 : t.toNNReal ≤ 3 := Real.toNNReal_le_iff_le_coe.mpr ht.2
      rw [hf.2 t.toNNReal ht3 c,← (hω.2 false).2 t.toNNReal ht3 c]
      exact ((hgood ω hω.1).2 t ht).2 c
    have hb := box_from_driver ε hε hsmall reverse expanded G hG ω hf.1
      (fun t ht c ↦ (hn t ht c).le)
    exact fun t ht ↦ ⟨hb t ht,hn t ht⟩

end
end MindFormal.ContractPresentation
