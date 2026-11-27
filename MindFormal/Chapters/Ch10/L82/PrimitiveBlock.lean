import MindFormal.Chapters.Ch10.L82.PrimitiveRow

set_option linter.style.header false
set_option linter.style.whitespace false

/-! A native first ordinary block, with only its continuing relation
enclosure still supplied. Activity upper bounds and trace bounds are
derived before the full-pool lower target is used. The world must still
be constructed to expose this fixed local code; this file does not
assume that an arbitrary decoder implements a paper transition. -/
namespace MindFormal.Logic.L82.Paper
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq

variable {N : ℕ}

/-- The universal bounded target gives an activity ceiling without
any relation-row or value bound. Reflection is retained in this estimate. -/
theorem activity_upper_without_row (G : PhysicalGlobalData N 2 Unit Unit)
    {size : ℝ} (hsize : 4 ≤ size)
    (hx0 : ∀ i,G.x 0 i ≤ 11/10)
    (hnoise : ∀ i,∀ s∈Icc (0:ℝ) 1,
      |mindActivity (G.driver s.toNNReal) i| ≤ activityNoiseRoom size)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (i : Fin N) : G.x t i<2 := by
  have hm := room_bounds hsize
  have he := (abs_le.mp (G.activity_near_targetConv i (hnoise i) t ht)).2
  change G.x t i-G.targetConv i t ≤ 2*activityNoiseRoom size at he
  have hu := G.targetConv_le i ht.1
  have hg := G.data.activity.g_pos
  have hm' : max (G.x 0 i) (1-G.data.activity.g) ≤ 11/10 :=
    max_le (hx0 i) (by linarith)
  unfold activityNoiseRoom at he
  linarith [hu.trans hm']

theorem trace_upper_without_row (G : PhysicalGlobalData N 2 Unit Unit)
    {size : ℝ} (hsize : 4 ≤ size)
    (hx0 : ∀ i,G.x 0 i ≤ 11/10) (hr0 : ∀ i,G.r 0 i () ≤ 2)
    (hnoise : ∀ i,∀ s∈Icc (0:ℝ) 1,
      |mindActivity (G.driver s.toNNReal) i| ≤ activityNoiseRoom size)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (i : Fin N) : G.r t i () ≤ 2 := by
  apply G.trace_le ht.1 (X:=2) le_rfl (fun j _ ↦ hr0 j)
  intro s hs j
  exact (activity_upper_without_row G hsize hx0 hnoise s
    ⟨hs.1,hs.2.trans ht.2⟩ j).le

/-- Every target clearance now follows from a single explicit missing
row enclosure. All trace, activity, value, focus and pool terms are paid
on the continuing actual path. -/
theorem fixed_block_targets (n : ℕ) (G : PhysicalGlobalData (n+4) 2 Unit Unit)
    (hdata : G.data=(fixedParameters n).mind.drift)
    (foreground : Finset (Fin (n+4))) (hl : 1 ≤ foreground.card) (hu : foreground.card ≤ 2)
    (hinput : ∀ t∈Icc (0:ℝ) 1,G.input t=sensoryCode n foreground)
    (hx0 : ∀ i,G.x 0 i ≤ 11/10) (hr0 : ∀ i,G.r 0 i () ≤ 2)
    (hnoise : ∀ i,∀ s∈Icc (0:ℝ) 1,
      |mindActivity (G.driver s.toNNReal) i| ≤ activityNoiseRoom (n+4))
    (hW : ∀ t∈Icc (0:ℝ) 1,∀ i j,|G.W t i j| ≤ 2*preparedRowRadius n) :
    ∀ t∈Icc (0:ℝ) 1,
      (∀ i,2*activityRoom (n+4)<G.target i t) ∧
      (∀ i∈foreground,(41/100:ℝ)<G.target i t) ∧
      (∀ i,i∉foreground → G.target i t<12/100) := by
  have hsize : (4:ℝ) ≤ n+4 := by exact_mod_cast (show 4 ≤ n+4 by omega)
  intro t ht
  exact actual_fixed_targets n G hdata t foreground hl hu (hinput t ht)
    (fun i ↦ (activity_upper_without_row G hsize hx0 hnoise t ht i).le)
    (trace_upper_without_row G hsize hx0 hr0 hnoise t ht) (hW t ht)

/-- This is a conditional native block, not the full 06.25 existence
claim: the local input code and the full relation enclosure are visible
premises. The command itself is the actual native V act at release one,
and its awareness read uses current, unbounded finite values. -/
theorem prepared_single_unit (n : ℕ) (v : Fin (n+4) → PageFamily.Values)
    (G : PhysicalGlobalData (n+4) 2 Unit Unit)
    (hstart : G.start=preparedStart n v)
    (hdata : G.data=(fixedParameters n).mind.drift)
    (hreads : G.reads=(fixedParameters n).mind.reads)
    (hpause : G.pause=(fixedParameters n).mind.pause)
    (correct : Fin (n+4)) (H : ℝ≥0) (hH : (1:ℝ) ≤ H)
    (hinput : ∀ t∈Icc (0:ℝ) 1,G.input t=sensoryCode n {correct})
    (hnoise : ∀ i,∀ s∈Icc (0:ℝ) 1,
      |mindActivity (G.driver s.toNNReal) i| ≤ activityNoiseRoom (n+4))
    (hW : ∀ t∈Icc (0:ℝ) 1,∀ i j,|G.W t i j| ≤ 2*preparedRowRadius n) :
    ((G.native H false).search 0).event=some (0,0) ∧
      ((G.native H false).search 1).event=some (1,correct) ∧
      (∀ i,3*activityRoom (n+4)/2 ≤ G.x 1 i ∧ G.x 1 i ≤ 11/10) ∧
      (∀ i,G.r 1 i () ≤ 2) ∧
      (1/5:ℝ) ≤ G.x 1 correct ∧
      (∀ i,i≠correct → ¬ (1/5:ℝ) ≤ G.x 1 i) ∧
      (40/100:ℝ)<G.reads.scores false (G.realPath 1) correct ∧
      (∀ i,i≠correct → G.reads.scores false (G.realPath 1) i<13/100) := by
  have hp : G.realPath 0=preparedStart n v := by
    apply Subtype.ext
    exact (physicalGlobal_state_zero G).trans (congrArg Subtype.val hstart)
  have hx0 (i : Fin (n+4)) : G.x 0 i ≤ 11/10 := by
    change mindActivity (G.realPath 0).val i ≤ _
    rw [hp]
    exact (prepared_activity_bounds n i).2
  have hxlo (i : Fin (n+4)) : 3*activityRoom (n+4)/2 ≤ G.x 0 i := by
    change _ ≤ mindActivity (G.realPath 0).val i
    rw [hp]
    exact (prepared_activity_bounds n i).1
  have hr0 (i : Fin (n+4)) : G.r 0 i () ≤ 2 := by
    change mindTrace (G.realPath 0).val i () ≤ _
    rw [hp]
    change (0:ℝ) ≤ 2
    norm_num
  have htarg := fixed_block_targets n G hdata {correct} (by simp) (by simp)
    hinput hx0 hr0 hnoise hW
  have hf : ∀ s∈Icc (0:ℝ) 1,(41/100:ℝ) ≤ G.target correct s := by
    intro s hs
    exact ((htarg s hs).2.1 correct (by simp)).le
  have hb : ∀ i,i≠correct → ∀ s∈Icc (0:ℝ) 1,G.target i s ≤ 12/100 := by
    intro i hi s hs
    exact ((htarg s hs).2.2 i (by simpa using hi)).le
  have hχ : (fixedParameters n).χ ≤ 1/(4096*↑(n+4)) := by
    simpa only [fixedParameters,Nat.cast_add,Nat.cast_ofNat] using
      (prepared_read_scale_bounds n).2
  have hν : 20 ≤ G.data.activity.ν := by rw [hdata]; exact le_rfl
  have hs := computational_unit_scores (fixedParameters n) G hdata hχ correct
    (by simpa only [Nat.cast_add,Nat.cast_ofNat] using hnoise) hf hb
    (fun i _ ↦ hx0 i) false
  have hfirst := prepared_initial_act n v G hstart hreads H false
  refine ⟨hfirst,?_,?_,?_,hs.2.2.1,hs.2.2.2,?_,?_⟩
  · apply native_next_command (fixedParameters n) G hreads hpause H hH 0 correct hfirst
    · rw [hreads]; exact hs.1
    · rw [hreads]; exact hs.2.1
  · intro i
    exact actual_activity_unit_reentry G i
      (by exact_mod_cast (show 4 ≤ n+4 by omega)) hν (hxlo i) (hx0 i)
      (hnoise i) (fun s hs ↦ ((htarg s hs).1 i).le)
  · exact trace_upper_without_row G (by exact_mod_cast (show 4 ≤ n+4 by omega))
      hx0 hr0 hnoise 1 ⟨by norm_num,le_rfl⟩
  · rw [hreads]; exact hs.1
  · rw [hreads]; exact hs.2.1

end
end MindFormal.Logic.L82.Paper
