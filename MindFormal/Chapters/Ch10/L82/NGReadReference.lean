import MindFormal.Chapters.Ch10.L82.NGFiniteEvent

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Strict read margins and a positive terminal-link allowance derived
from the same constructed reference. All choices precede noise selection. -/
namespace MindFormal.Logic.L82.NG1
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

theorem start_lexical_fields (ε : ℝ) (hε : 0 < ε) (duration : ℝ) :
    let P := omissionReference ε hε duration
    P.W 0 thought token=2 ∧ P.x 0 token=1/2 ∧ P.x 0 negativeThought=0 := by
  dsimp only
  simp only [PhysicalGlobalData.W,PhysicalGlobalData.x,physicalGlobal_state_zero]
  norm_num [coupledReference,start,startActivity,enteringRelation,mindRelation,mindActivity,
    thought,token,checkPort,negativeWord,negativeThought]

theorem exists_read_interval (ε : ℝ) (hε : 0 < ε) (duration : ℝ) :
    ∃ H : ℝ,0<H ∧ H<1/10 ∧
      (∀ t ∈ Icc 0 H,
        let P := omissionReference ε hε duration
        9/40<P.x t thought ∧ P.x t negativeThought<1/10 ∧
          1<P.W t thought token ∧ 1/4<P.x t token) ∧
      (∀ t ∈ Ioc 0 H,(omissionReference ε hε duration).W t thought negativeWord<0) := by
  let P := omissionReference ε hε duration
  have hc (i : Content) : Continuous (fun t ↦ P.x t i) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  have hw : Continuous (fun t ↦ P.W t thought token) := by
    unfold PhysicalGlobalData.W mindRelation
    fun_prop
  have h0 := reference_start_fields ε hε duration
  have hl := start_lexical_fields ε hε duration
  have hq : ∀ᶠ t in nhds 0,(9/40:ℝ)<P.x t thought :=
    continuousAt_const.eventually_lt (hc thought).continuousAt
      (by rw [h0.2.1]; norm_num)
  have hn : ∀ᶠ t in nhds 0,P.x t negativeThought<(1/10:ℝ) :=
    (hc negativeThought).continuousAt.eventually_lt continuousAt_const
      (by rw [hl.2.2]; norm_num)
  have hlex : ∀ᶠ t in nhds 0,(1:ℝ)<P.W t thought token :=
    continuousAt_const.eventually_lt hw.continuousAt (by rw [hl.1]; norm_num)
  have ht : ∀ᶠ t in nhds 0,(1/4:ℝ)<P.x t token :=
    continuousAt_const.eventually_lt (hc token).continuousAt
      (by rw [hl.2.1]; norm_num)
  obtain ⟨δ,hδ,hnear⟩ := Metric.mem_nhds_iff.mp (hq.and (hn.and (hlex.and ht)))
  obtain ⟨Hneg,hneg,_,hlink⟩ := exists_negative_reference_link ε hε duration
  let H := min (δ/2) (min (Hneg/2) (1/20:ℝ))
  have hH : 0<H := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hδH : H<δ := by
    have := min_le_left (δ/2) (min (Hneg/2) (1/20:ℝ))
    dsimp only [H]
    linarith
  have hnegH : H≤Hneg := by
    have := (min_le_right (δ/2) (min (Hneg/2) (1/20:ℝ))).trans
      (min_le_left (Hneg/2) (1/20:ℝ))
    change H≤Hneg
    linarith
  refine ⟨H,hH,?_,?_,?_⟩
  · have := (min_le_right (δ/2) (min (Hneg/2) (1/20:ℝ))).trans
      (min_le_right (Hneg/2) (1/20:ℝ))
    change H<1/10
    linarith
  · intro t htH
    apply hnear
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg htH.1]
    exact htH.2.trans_lt hδH
  · intro t htH
    exact hlink t ⟨htH.1,htH.2.trans hnegH⟩

def constructionHorizon (ε : ℝ) (hε : 0 < ε) (duration : ℝ) : ℝ≥0 :=
  ⟨(exists_read_interval ε hε duration).choose,
    (exists_read_interval ε hε duration).choose_spec.1.le⟩

theorem constructionHorizon_positive (ε : ℝ) (hε : 0 < ε) (duration : ℝ) :
    0<constructionHorizon ε hε duration :=
  (exists_read_interval ε hε duration).choose_spec.1

theorem constructionHorizon_small (ε : ℝ) (hε : 0 < ε) (duration : ℝ) :
    (constructionHorizon ε hε duration:ℝ)<1/10 :=
  (exists_read_interval ε hε duration).choose_spec.2.1

theorem construction_read_margins (ε : ℝ) (hε : 0 < ε) (duration : ℝ)
    (t : ℝ) (ht : t ∈ Icc 0 (constructionHorizon ε hε duration:ℝ)) :
    let P := omissionReference ε hε duration
    9/40<P.x t thought ∧ P.x t negativeThought<1/10 ∧
      1<P.W t thought token ∧ 1/4<P.x t token :=
  (exists_read_interval ε hε duration).choose_spec.2.2.1 t ht

theorem construction_negative_link (ε : ℝ) (hε : 0 < ε) (duration : ℝ) :
    (omissionReference ε hε duration).W (constructionHorizon ε hε duration)
      thought negativeWord<0 :=
  (exists_read_interval ε hε duration).choose_spec.2.2.2 _
    ⟨constructionHorizon_positive ε hε duration,le_rfl⟩

def constructionTolerance (ε : ℝ) (hε : 0 < ε) (duration : ℝ) : ℝ :=
  min (1/100) (-(omissionReference ε hε duration).W
    (constructionHorizon ε hε duration) thought negativeWord/2)

theorem constructionTolerance_bounds (ε : ℝ) (hε : 0 < ε) (duration : ℝ) :
    0<constructionTolerance ε hε duration ∧
    constructionTolerance ε hε duration≤1/100 ∧
    constructionTolerance ε hε duration≤
      -(omissionReference ε hε duration).W (constructionHorizon ε hε duration)
        thought negativeWord/2 := by
  have hn := construction_negative_link ε hε duration
  exact ⟨lt_min (by norm_num) (by linarith),min_le_left _ _,min_le_right _ _⟩

/-- The output score still reads both moving value coordinates. Their
bounded tanh effect gives this global one-sided score bound. -/
theorem output_score_bound (ε : ℝ) (hε : 0 < ε)
    (s : PhysicalState 6 2 Unit Unit) (i : Content) :
    (mind ε hε).reads.output (physicalReadState i s)< mindActivity s.val i+2*ε := by
  change mindActivity s.val i+ε*(Real.tanh (mindValue s.val i 0 ())-
    Real.tanh (mindValue s.val i 1 ()))< mindActivity s.val i+2*ε
  have hp := Real.tanh_lt_one (mindValue s.val i 0 ())
  have hn := Real.neg_one_lt_tanh (mindValue s.val i 1 ())
  nlinarith

end
end MindFormal.Logic.L82.NG1
