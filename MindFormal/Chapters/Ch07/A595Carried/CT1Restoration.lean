import MindFormal.Chapters.Ch07.A595Carried.CT1ProbeBanks

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1.Embedded
noncomputable section
open Set Filter
open scoped Topology BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def restored : Bank 6 := clique parent (9/50)

theorem restoration_limit (d : ℝ) :
    holdLimit (level parent (1/5)) (holdMap (level retained (1/5)) d initial)=restored := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [holdLimit,holdMap,coholdRow,level,initial,parent,retained,restored,
      clique,Fin.sum_univ_succ]

/-- Restoration extends the same finite shedding history. Its limit
selects a finite positive block; the limiting bank is never installed. -/
theorem finite_restoration (d₀ : ℝ) (h₀ : 0 < d₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ,∃ hd : 0 < d,
      ∀ i j,|idealBank [block parent (by simp [parent]) (1/5) (by norm_num) d hd,
        shedding d₀ h₀,acquisition] i j-restored i j| < ε := by
  let W := holdMap (level retained (1/5)) d₀ initial
  let K : Set (Bank 6) := {V | ∃ d : ℝ,0 < d ∧ V=holdMap (level parent (1/5)) d W}
  have hm : restored ∈ closure K := by
    rw [← restoration_limit d₀]
    apply closed_holdLimit isClosed_closure id continuous_id _
      (fun i ↦ (level_bounded parent (by norm_num) i).1)
      (level_effective parent (by simp [parent]) (by norm_num)) W
    intro d hd
    exact subset_closure ⟨d,hd,rfl⟩
  obtain ⟨V,⟨d,hd,rfl⟩,hV⟩ := Metric.mem_closure_iff.mp hm ε hε
  refine ⟨d,hd,?_⟩
  intro i j
  have hb : idealBank [block parent (by simp [parent]) (1/5) (by norm_num) d hd,
      shedding d₀ h₀,acquisition]=holdMap (level parent (1/5)) d W := by
    change holdMap (level parent (1/5)) d
      (holdMap (level retained (1/5)) d₀ (holdMap (level parent (1/5)) parentDose 0))=_
    rw [parent_acquisition]
  rw [hb,← Real.dist_eq]
  exact ((dist_le_pi_dist _ _ j).trans (dist_le_pi_dist _ _ i)).trans_lt
    (by simpa only [dist_comm] using hV)

theorem restored_block : restored=blockBank parentE (9/50) 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [restored,clique,parent,blockBank,parentE,finSumFinEquiv,Fin.addCases]

theorem restored_view_recruits (S : Finset (Fin 5)) (hS : S.card=2) :
    Recruitment (9/50) (sparseLaunch S (1/50)) := by
  apply symmetric_recruitment (by norm_num) (by norm_num)
    (by norm_num [symD1]) (by norm_num [symD0,symD1])
  · intro i
    unfold sparseLaunch
    split_ifs <;> norm_num
  · rw [sparseLaunch_sum,hS]
    norm_num [symD0,symD1]
  · norm_num [symD0,symD1]

theorem restored_return_recruits : Recruitment (9/50) (![1/5,0,0,0,0] : Fin 5 → ℝ) := by
  apply symmetric_recruitment (by norm_num) (by norm_num)
    (by norm_num [symD1]) (by norm_num [symD0,symD1])
  · intro i
    fin_cases i <;> norm_num
  · norm_num [symD0,symD1,Fin.sum_univ_succ]
  · norm_num [symD0,symD1]

end
end MindFormal.A595Carried.CT1.Embedded
