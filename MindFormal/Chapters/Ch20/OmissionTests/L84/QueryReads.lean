import MindFormal.Chapters.Ch20.OmissionTests.L84.QueryCorridor
import MindFormal.Chapters.Ch20.OmissionTests.L84.EarlyOutputs

set_option linter.style.header false

/-! The primitive native read is identified on the full carried state.
Its small positive value coefficient is retained in every score bound. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (noise : ℝ)

theorem query_output_score (G : PhysicalGlobalData 6 1 Unit Unit)
    (hreads : G.reads = (exposureInstance hν hlam noise).reads) (t : ℝ) (i : Fin 6) :
    G.reads.scores false (G.realPath t) i = G.x t i+
      (1 / 1000000)*mindValue (G.state t) i 0 () := by
  rw [hreads]
  simp [PhysicalNativeReads.scores,exposureInstance,exposureData,omissionData,
    RationalMind.toInstance,RationalMind.readMap,linearRead_apply,physicalReadState,
    PhysicalGlobalData.x,PhysicalGlobalData.state]

theorem query_output_guard (G : PhysicalGlobalData 6 1 Unit Unit)
    (hreads : G.reads = (exposureInstance hν hlam noise).reads) (t : ℝ) (i : Fin 6) :
    G.reads.guards false (G.realPath t) i =
      if i.val < 2 then G.x t i+(1 / 1000000)*mindValue (G.state t) i 0 ()-1 / 10 else -1 := by
  have ho : G.reads.outputs i = decide (i.val < 2) := by rw [hreads]; rfl
  have hb : G.reads.actionBar = 1 / 10 := by
    rw [hreads]
    norm_num [exposureInstance,exposureData,omissionData,RationalMind.toInstance]
  change (if G.reads.outputs i then G.reads.scores false (G.realPath t) i-
    G.reads.actionBar else -1) = _
  rw [query_output_score hν hlam noise G hreads,ho,hb]
  simp

theorem query_value_read_bill (G : PhysicalGlobalData 6 1 Unit Unit)
    (hreads : G.reads = (exposureInstance hν hlam noise).reads) {t : ℝ}
    (hv : ∀ i, |mindValue (G.state t) i 0 ()| ≤ 1 / 500) (i : Fin 6) :
    |G.reads.scores false (G.realPath t) i-G.x t i| ≤ 1 / 500000000 := by
  rw [query_output_score hν hlam noise G hreads]
  have hh := hv i
  rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1000000)]
  linarith

end
end MindFormal.OmissionTests.L84
