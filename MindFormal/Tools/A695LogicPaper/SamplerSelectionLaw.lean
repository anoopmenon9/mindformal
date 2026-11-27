import MindFormal.Tools.A695LogicPaper.SecuritySelection
import Mathlib.MeasureTheory.Measure.Real

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.SecurityProgram
noncomputable section
open Set MeasureTheory
open scoped BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

def selectedSuccess {m : ℕ} (c : Fin (m+1) → ℕ) (X : Ω → Option ℕ)
    (i : Fin (m+1)) : Set Ω :=
  {ω | X ω≠none ∧ selectCount c ((X ω).getD 0)=i}

/-- The actual cumulative-count computation has the exact intended
histogram on acceptance. Rejected words remain a separate scored event. -/
theorem selected_success_probability {m Q : ℕ} (c : Fin (m+1) → ℕ)
    (hc : ∑ j,c j=Q) (X : Ω → Option ℕ)
    (hX : ∀ ω x,X ω=some x → x<Q)
    (hm : ∀ k : Fin Q,MeasurableSet {ω | X ω=some k.val})
    (B : Set Ω) (hB : MeasurableSet B) (scale : ℝ)
    (hatom : ∀ k : Fin Q,μ.real (B ∩ {ω | X ω=some k.val})=scale*μ.real B)
    (i : Fin (m+1)) :
    μ.real (B ∩ selectedSuccess c X i)=(c i : ℝ)*scale*μ.real B := by
  classical
  let f : Fin Q → Set Ω := fun k ↦
    if selectCount c k.val=i then B ∩ {ω | X ω=some k.val} else ∅
  have hu : B ∩ selectedSuccess c X i=⋃ k,f k := by
    ext ω
    constructor
    · rintro ⟨hω,hne,hsel⟩
      cases he : X ω with
      | none => exact (hne he).elim
      | some x =>
        have hx := hX ω x he
        refine mem_iUnion.mpr ⟨⟨x,hx⟩,?_⟩
        have hs : selectCount c x=i := by simpa only [he,Option.getD_some] using hsel
        simp [f,hs,hω,he]
    · intro hω
      obtain ⟨k,hk⟩ := mem_iUnion.mp hω
      by_cases hs : selectCount c k.val=i
      · simp only [f,hs,ite_true,mem_inter_iff,mem_ofPred_eq] at hk
        refine ⟨hk.1,?_,?_⟩
        · rw [hk.2]
          simp
        · simpa only [hk.2,Option.getD_some] using hs
      · simp [f,hs] at hk
  have hd : Pairwise (fun a b ↦ Disjoint (f a) (f b)) := by
    intro a b hab
    by_cases ha : selectCount c a.val=i <;> by_cases hb : selectCount c b.val=i
    · apply disjoint_left.mpr
      intro ω hωa hωb
      simp only [f,ha,hb,ite_true,mem_inter_iff,mem_ofPred_eq] at hωa hωb
      exact hab (Fin.ext (Option.some.inj (hωa.2.symm.trans hωb.2)))
    all_goals simp [f,ha,hb]
  have hfm : ∀ k,MeasurableSet (f k) := fun k ↦ by
    by_cases hs : selectCount c k.val=i
    · simpa only [f,hs,ite_true] using hB.inter (hm k)
    · simp [f,hs]
  rw [hu,measureReal_iUnion_fintype hd hfm]
  have hf : ∀ k,μ.real (f k)=(if selectCount c k.val=i then 1 else 0)*scale*μ.real B := by
    intro k
    by_cases hs : selectCount c k.val=i
    · simp [f,hs,hatom k]
    · simp [f,hs]
  simp only [hf,← Finset.sum_mul]
  congr 2
  have hn := selectCount_histogram c i
  rw [hc] at hn
  have hf' : (∑ k : Fin Q,if selectCount c k.val=i then (1 : ℕ) else 0)=c i := by
    exact (Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ if selectCount c k=i then (1 : ℕ) else 0) Q).trans hn
  exact_mod_cast hf'

end
end MindFormal.A695LogicPaper.SecurityProgram
