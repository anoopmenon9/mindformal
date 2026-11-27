import MindFormal.Run.A595Carried.ReleaseLattice
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.ReleaseCounterexample
noncomputable section
open Set MeasureTheory

def score (t : ℝ) (_ : Fin 1) : ℝ := 3/10+t/100

def search (θ d : ℝ) : NativeSearch (fun t i ↦ score t i-θ) score d 1 :=
  Classical.choice (native_search_exists _ _ _ _ (fun _ ↦ by
    unfold score
    fun_prop))

theorem reference_event {θ : ℝ} (hθ : θ∈Icc (1/10:ℝ) (1/5)) :
    (search θ 1).event=some (1,0) := by
  exact RetellingSeparation.event_at_release (search θ 1) rfl le_rfl 0
    (by dsimp [score]; linarith [hθ.2])
    (fun j hj ↦ False.elim (hj (Subsingleton.elim j 0)))

theorem actual_deferred (θ : ℝ) : (search θ (101/100)).event=none := by
  cases he : (search θ (101/100)).event with
  | none => rfl
  | some p =>
    have ht := (search θ (101/100)).attained p.1 p.2 he
    norm_num at ht
    linarith [ht.1,ht.2.1]

/-- The two searches are constructed from identical increasing score
paths. Only the carried clock record changes. A release at H is counted. -/
theorem release_counterexample :
    (0:ℝ)+2-1=1 ∧ (1/100:ℝ)+2-1=101/100 ∧
    StrictMono (fun t : ℝ ↦ score t 0) ∧
    (∀ θ∈Icc (1/10:ℝ) (1/5),(search θ 1).event=some (1,0)) ∧
    (∀ θ,(search θ (101/100)).event=none) ∧
    volume.real {θ : ℝ | θ∈Icc (1/10:ℝ) (1/5) ∧
      (search θ 1).event=some (1,0)}/(1/5-1/10)=1 ∧
    volume.real {θ : ℝ | θ∈Icc (1/10:ℝ) (1/5) ∧
      ∃ t i,(search θ (101/100)).event=some (t,i)}/(1/5-1/10)=0 := by
  refine ⟨by norm_num,by norm_num,?_,fun _ hθ ↦ reference_event hθ,actual_deferred,?_,?_⟩
  · intro x y hxy
    dsimp [score]
    linarith
  · have hs : {θ : ℝ | θ∈Icc (1/10:ℝ) (1/5) ∧
        (search θ 1).event=some (1,0)}=Icc (1/10:ℝ) (1/5) := by
      ext θ
      exact ⟨And.left,fun hθ ↦ ⟨hθ,reference_event hθ⟩⟩
    rw [hs,Real.volume_real_Icc]
    norm_num
  · have hs : {θ : ℝ | θ∈Icc (1/10:ℝ) (1/5) ∧
        ∃ t i,(search θ (101/100)).event=some (t,i)}=∅ := by
      ext θ
      simp only [actual_deferred,reduceCtorEq,and_false,
        exists_false,mem_ofPred_eq,mem_empty_iff_false]
    rw [hs]
    simp

end
end MindFormal.A595Carried.ReleaseCounterexample
