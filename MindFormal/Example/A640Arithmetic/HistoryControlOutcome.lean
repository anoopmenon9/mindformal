import MindFormal.Example.A640Arithmetic.HistoryControlBox

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Arithmetic.History
noncomputable section
open Set MeasureTheory TaskPreparations
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

namespace Corridor
variable {G : PhysicalGlobalData 8 2 Unit Unit} (C : Corridor G false)
include C

theorem control_rival {t : ℝ} (ht : t∈Icc (101:ℝ) 111) :
    G.reads.scores false (G.realPath t) 4 < 4/25 := by
  have heq : 101+(t-101)=t := by ring
  have hb := (C.control_enclosure (t-101) ⟨by linarith [ht.1],by linarith [ht.2]⟩).2
  rw [heq] at hb
  have hs := (abs_lt.mp (C.score_error ⟨by linarith [ht.1],ht.2⟩ 4)).2
  linarith

theorem control_lure : (1859/10000:ℝ) < mindActivity (G.state 111) 3 := by
  have hx := G.activity_from_bounds 3 (a:=101) (t:=111)
    (lo:=18597/100000) (hi:=1) (b:=2*tiny)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [tiny])
    (fun r hr ↦ by
      have heq : 101+(r-101)=r := by ring
      have htime : r-101∈Ioc (0:ℝ) 10 := ⟨by linarith [hr.1],by linarith [hr.2]⟩
      have hb := (C.control_enclosure (r-101) ⟨htime.1.le,htime.2⟩).1
      have hh := (C.control_targets htime hb).2.2.2.2
      rw [heq] at hh
      refine ⟨hh,?_⟩
      have htop := (G.target_bounds 3 r).2
      linarith [G.data.activity.g_pos])
    (fun r hr ↦ by
      have h0 := C.noise 101 (by norm_num) (.inr (.inl 3))
      have h1 := C.noise r ⟨by linarith [hr.1],by linarith [hr.2]⟩ (.inr (.inl 3))
      exact (abs_sub _ _).trans (by linarith))
  rw [C.data,nu] at hx
  norm_num only [referenceActivity,sub_self,one_mul,neg_mul] at hx
  have he := PageBank.exp_neg_ten_bound
  have hp : 0 ≤ mindActivity (G.state 101) 3 := (G.realPath 101).property.1 3
  have hm := mul_nonneg hp (Real.exp_pos (-10)).le
  norm_num [tiny] at hx ⊢
  nlinarith [hx.1]

/-- The unchanged weak link and negative z/h link give ten as the
first task answer on the actual unbalanced continuing native path. -/
theorem control_first_task : ∃ t∈Ioc (101:ℝ) 111,
    ((G.native horizon false).search 1).event=some (t,3) := by
  apply C.first_task_by_margins 3 (Or.inl rfl)
  · have hs := (abs_lt.mp (C.score_error (t:=111) (by norm_num) 3)).1
    linarith [C.control_lure]
  · intro t ht j hj ho
    have he : j=4 := ho.resolve_left hj
    subst j
    exact C.control_rival ht

end Corridor
end
end MindFormal.A640Arithmetic.History
