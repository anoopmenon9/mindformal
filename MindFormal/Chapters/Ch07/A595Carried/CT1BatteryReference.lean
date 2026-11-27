import MindFormal.Chapters.Ch07.A595Carried.CT1GroupProbe

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1.Embedded
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def views : Fin 5 → Fin 6 → ℝ :=
  ![![0,1/50,1/50,0,0,0],![0,0,0,1/50,1/50,0],
    ![1/5,0,0,0,0,0],![0,0,0,0,0,1/5],![0,0,0,1/50,0,0]]

theorem views_unit (v : Fin 5) (i : Fin 6) : views v i ∈ Icc 0 1 := by
  fin_cases v <;> fin_cases i <;> norm_num [views]

def banks : Fin 6 → Bank 6 := ![initial,afterShedding,low,high,noLoss,restored]
def batteryStage : Fin 20 → Fin 6 := ![0,0,0,1,1,1,2,2,2,3,3,3,3,4,4,4,5,5,5,3]
def batteryView : Fin 20 → Fin 5 := ![0,1,2,0,1,2,0,1,2,0,1,2,3,0,1,2,0,1,2,4]
def batteryYes : Fin 20 → Finset (Fin 6) :=
  ![parent,parent,parent,retained,∅,retained,retained,∅,retained,
    retained,child,retained,child,parent,parent,parent,parent,parent,parent,∅]
def batteryNo : Fin 20 → Finset (Fin 6) :=
  ![{5},{5},{5},{3,4,5},{0,5},{3,4,5},{3,4,5},{0,5},{3,4,5},
    {3,4,5},{0,1,2},{3,4,5},{0,1,2},{5},{5},{5},{5},{5},{5},{0,5}]

/-- One reference for a whole simultaneous read, including all of its
retained members and every rejected whole. Recruitment is a tail property,
so a common deadline can be chosen across the finite fixed-view battery. -/
structure ProbeReference (W : Bank 6) (z : Fin 6 → ℝ) (Y R : Finset (Fin 6)) where
  activity : Fin 6 → ℝ → ℝ
  solution : FrozenSolution W activity
  initial : ∀ i,activity i 0=z i
  upper : ∀ i,activity i 0 ≤ 1
  margin : ℝ
  margin_pos : 0 < margin
  deadline : ℝ
  deadline_one : 1 ≤ deadline
  accepted : ∀ t : ℝ,deadline ≤ t → ∀ i ∈ Y,1/50+margin < activity i t
  rejected : ∀ t : ℝ,0 ≤ t → ∀ i ∈ R,activity i t=0

theorem recruit_reference {M K : ℕ} (E : Fin 6 ≃ Fin M ⊕ Fin K)
    {w : ℝ} (hw : 0 ≤ w) (V : Bank K) (z : Fin M → ℝ)
    (hz : ∀ i,z i ∈ Icc 0 1) (hrec : Recruitment w z)
    (W : Bank 6) (hW : W=blockBank E w V) (v : Fin 5)
    (hv : liftStart E z=views v) (Y R : Finset (Fin 6))
    (hY : ∀ i ∈ Y,∃ j,E i=.inl j) (hR : ∀ i ∈ R,∃ j,E i=.inr j) :
    Nonempty (ProbeReference W (views v) Y R) := by
  obtain ⟨x,hx,hx₀,_,hout,δ,hδ,T,hT,htail⟩ := recruiting_probe E hw V z hz hrec
  have hi (i : Fin 6) : x i 0=views v i := (hx₀ i).trans (congrFun hv i)
  refine ⟨⟨x,hW.symm ▸ hx,hi,fun i ↦ (hi i).symm ▸ (views_unit v i).2,
    δ,hδ,T,hT,?_,?_⟩⟩
  · intro t ht i hiy
    obtain ⟨j,hj⟩ := hY i hiy
    exact htail t ht i j hj
  · intro t _ i hir
    obtain ⟨j,hj⟩ := hR i hir
    exact hout i j hj t

theorem quiet_reference {M K : ℕ} (E : Fin 6 ≃ Fin M ⊕ Fin K)
    (hM : 0 < M) {w : ℝ} (hw : 0 ≤ w) (V : Bank K) (z : Fin M → ℝ)
    (hz : ∀ i,z i ∈ Icc 0 1) (W : Bank 6) (hW : W=blockBank E w V) (v : Fin 5)
    (hv : liftStart E z=views v) (R : Finset (Fin 6))
    (hR : ∀ i ∈ R,∃ j,E i=.inr j) :
    Nonempty (ProbeReference W (views v) ∅ R) := by
  obtain ⟨x,hx,hx₀,_,hout⟩ := group_probe E hM hw V z hz
  have hi (i : Fin 6) : x i 0=views v i := (hx₀ i).trans (congrFun hv i)
  refine ⟨⟨x,hW.symm ▸ hx,hi,fun i ↦ (hi i).symm ▸ (views_unit v i).2,
    1/100,by norm_num,1,le_rfl,by simp,?_⟩⟩
  intro t _ i hir
  obtain ⟨j,hj⟩ := hR i hir
  exact hout i j hj t

theorem decay_reference {M K : ℕ} (E : Fin 6 ≃ Fin M ⊕ Fin K)
    {w : ℝ} (hw : 0 ≤ w) (V : Bank K) (z : Fin M → ℝ)
    (hz : ∀ i,z i ∈ Icc 0 1)
    (hdecay : SymSystemSolution 1 0 w (17/1000) (1/10) (fun i t ↦ z i*Real.exp (-t)))
    (W : Bank 6) (hW : W=blockBank E w V) (v : Fin 5)
    (hv : liftStart E z=views v) (R : Finset (Fin 6))
    (hR : ∀ i ∈ R,match E i with | .inl j => z j=0 | .inr _ => True) :
    Nonempty (ProbeReference W (views v) ∅ R) := by
  let x := liftGroup E (fun i t ↦ z i*Real.exp (-t))
  have hx := liftGroup_solution E hw V hdecay (fun i ↦ by simpa using (hz i).1)
  have hi (i : Fin 6) : x i 0=views v i := by
    rw [← hv]
    cases h : E i <;> simp [x,liftGroup,liftStart,h]
  refine ⟨⟨x,hW.symm ▸ hx,hi,fun i ↦ (hi i).symm ▸ (views_unit v i).2,
    1/100,by norm_num,1,le_rfl,by simp,?_⟩⟩
  intro t _ i hir
  have hh := hR i hir
  cases h : E i
  · simpa only [x,liftGroup,h,mul_eq_zero,Real.exp_ne_zero,or_false] using
      (by simpa only [h] using hh)
  · simp only [x,liftGroup,h]

private theorem sparse_unit {M : ℕ} (S : Finset (Fin M)) :
    ∀ i,sparseLaunch S (1/50) i ∈ Icc (0 : ℝ) 1 := by
  intro i
  unfold sparseLaunch
  split_ifs <;> norm_num

private theorem return_unit {M : ℕ} (z : Fin M → ℝ)
    (hz : ∀ i,z i=0 ∨ z i=1/5) : ∀ i,z i ∈ Icc (0 : ℝ) 1 := by
  intro i
  rcases hz i with h | h <;> rw [h] <;> norm_num

private theorem lift_parent_A : liftStart parentE (sparseLaunch {1,2} (1/50))=views 0 := by
  funext i
  fin_cases i <;> norm_num [liftStart,parentE,finSumFinEquiv,Fin.addCases,sparseLaunch,views] <;> first | rfl | decide
private theorem lift_parent_B : liftStart parentE (sparseLaunch {3,4} (1/50))=views 1 := by
  funext i
  fin_cases i <;> norm_num [liftStart,parentE,finSumFinEquiv,Fin.addCases,sparseLaunch,views] <;> first | rfl | decide
private theorem lift_parent_P : liftStart parentE (![1/5,0,0,0,0] : Fin 5 → ℝ)=views 2 := by
  funext i
  fin_cases i <;> norm_num [liftStart,parentE,finSumFinEquiv,Fin.addCases,views] <;> rfl
private theorem lift_retained_A : liftStart retainedE (sparseLaunch {1,2} (1/50))=views 0 := by
  funext i
  fin_cases i <;> norm_num [liftStart,retainedE,finSumFinEquiv,Fin.addCases,sparseLaunch,views]
private theorem lift_retained_P : liftStart retainedE (![1/5,0,0] : Fin 3 → ℝ)=views 2 := by
  funext i
  fin_cases i <;> norm_num [liftStart,retainedE,finSumFinEquiv,Fin.addCases,views]
private theorem lift_child_B : liftStart childE (sparseLaunch {0,1} (1/50))=views 1 := by
  funext i
  fin_cases i <;> norm_num [liftStart,childE,retainedE,finSumFinEquiv,Fin.addCases,
    Equiv.swap_apply_def,sparseLaunch,views]
private theorem lift_child_Q : liftStart childE (![0,0,1/5] : Fin 3 → ℝ)=views 3 := by
  funext i
  fin_cases i <;> norm_num [liftStart,childE,retainedE,finSumFinEquiv,Fin.addCases,
    Equiv.swap_apply_def,views]

set_option maxHeartbeats 1500000 in
-- This finite battery checks the physical feature identities at all six history stages.
theorem battery_references (k : Fin 20) :
    Nonempty (ProbeReference (banks (batteryStage k)) (views (batteryView k))
      (batteryYes k) (batteryNo k)) := by
  have hpY : ∀ i ∈ parent,∃ j,parentE i=Sum.inl j := by decide
  have hpR : ∀ i ∈ ({5} : Finset (Fin 6)),∃ j,parentE i=Sum.inr j := by decide
  have hrY : ∀ i ∈ retained,∃ j,retainedE i=Sum.inl j := by decide
  have hrR : ∀ i ∈ ({3,4,5} : Finset (Fin 6)),∃ j,retainedE i=Sum.inr j := by decide
  have hcY : ∀ i ∈ child,∃ j,childE i=Sum.inl j := by decide
  have hcR : ∀ i ∈ ({0,1,2} : Finset (Fin 6)),∃ j,childE i=Sum.inr j := by decide
  have hzP : ∀ i,(![1/5,0,0,0,0] : Fin 5 → ℝ) i ∈ Icc (0 : ℝ) 1 := by
    intro i; fin_cases i <;> norm_num
  have hzR : ∀ i,(![1/5,0,0] : Fin 3 → ℝ) i ∈ Icc (0 : ℝ) 1 := by
    intro i; fin_cases i <;> norm_num
  have hzQ : ∀ i,(![0,0,1/5] : Fin 3 → ℝ) i ∈ Icc (0 : ℝ) 1 := by
    intro i; fin_cases i <;> norm_num
  fin_cases k
  · exact recruit_reference parentE (by norm_num) 0 _ (sparse_unit _) (parent_view_recruits _ (by decide))
      initial initial_block 0 lift_parent_A parent {5} hpY hpR
  · exact recruit_reference parentE (by norm_num) 0 _ (sparse_unit _) (parent_view_recruits _ (by decide))
      initial initial_block 1 lift_parent_B parent {5} hpY hpR
  · exact recruit_reference parentE (by norm_num) 0 _ hzP parent_return_recruits
      initial initial_block 2 lift_parent_P parent {5} hpY hpR
  · exact recruit_reference retainedE (by norm_num) _ _ (sparse_unit _) (retained_view_recruits _ (by decide))
      afterShedding shedding_retained_block 0 lift_retained_A retained {3,4,5} hrY hrR
  · apply quiet_reference pairE (by norm_num) (by norm_num) _ (![1/50,1/50] : Fin 2 → ℝ)
      (by intro i; fin_cases i <;> norm_num) afterShedding shedding_pair_block 1
    · funext i
      fin_cases i <;> norm_num [liftStart,pairE,finSumFinEquiv,Fin.addCases,Equiv.swap_apply_def,views]
    · decide
  · exact recruit_reference retainedE (by norm_num) _ _ hzR retained_return_recruits
      afterShedding shedding_retained_block 2 lift_retained_P retained {3,4,5} hrY hrR
  · exact recruit_reference retainedE (by norm_num) _ _ (sparse_unit _) (retained_view_recruits _ (by decide))
      low low_retained_block 0 lift_retained_A retained {3,4,5} hrY hrR
  · apply decay_reference childE (by norm_num) _ (![1/50,1/50,0] : Fin 3 → ℝ)
      (by intro i; fin_cases i <;> norm_num) weak_child_decay low low_child_block 1
    · convert lift_child_B using 1
      congr 1
      funext i
      fin_cases i <;> norm_num [sparseLaunch]
    · intro i hi
      fin_cases i <;> norm_num [batteryNo] at hi
      all_goals norm_num [childE,retainedE,finSumFinEquiv,Fin.addCases,Equiv.swap_apply_def]
  · exact recruit_reference retainedE (by norm_num) _ _ hzR retained_return_recruits
      low low_retained_block 2 lift_retained_P retained {3,4,5} hrY hrR
  · exact recruit_reference retainedE (by norm_num) _ _ (sparse_unit _) (retained_view_recruits _ (by decide))
      high high_retained_block 0 lift_retained_A retained {3,4,5} hrY hrR
  · exact recruit_reference childE (by norm_num) _ _ (sparse_unit _) (child_view_recruits _ (by decide))
      high high_child_block 1 lift_child_B child {0,1,2} hcY hcR
  · exact recruit_reference retainedE (by norm_num) _ _ hzR retained_return_recruits
      high high_retained_block 2 lift_retained_P retained {3,4,5} hrY hrR
  · exact recruit_reference childE (by norm_num) _ _ hzQ child_return_recruits
      high high_child_block 3 lift_child_Q child {0,1,2} hcY hcR
  · exact recruit_reference parentE (by norm_num) 0 _ (sparse_unit _) (noLoss_view_recruits _ (by decide))
      noLoss noLoss_block 0 lift_parent_A parent {5} hpY hpR
  · exact recruit_reference parentE (by norm_num) 0 _ (sparse_unit _) (noLoss_view_recruits _ (by decide))
      noLoss noLoss_block 1 lift_parent_B parent {5} hpY hpR
  · exact recruit_reference parentE (by norm_num) 0 _ hzP noLoss_return_recruits
      noLoss noLoss_block 2 lift_parent_P parent {5} hpY hpR
  · exact recruit_reference parentE (by norm_num) 0 _ (sparse_unit _) (restored_view_recruits _ (by decide))
      restored restored_block 0 lift_parent_A parent {5} hpY hpR
  · exact recruit_reference parentE (by norm_num) 0 _ (sparse_unit _) (restored_view_recruits _ (by decide))
      restored restored_block 1 lift_parent_B parent {5} hpY hpR
  · exact recruit_reference parentE (by norm_num) 0 _ hzP restored_return_recruits
      restored restored_block 2 lift_parent_P parent {5} hpY hpR
  · apply decay_reference childE (by norm_num) _ (![1/50,0,0] : Fin 3 → ℝ)
      (by intro i; fin_cases i <;> norm_num) strong_single_seed_decay high high_child_block 4
    · funext i
      fin_cases i <;> norm_num [liftStart,childE,retainedE,finSumFinEquiv,Fin.addCases,
        Equiv.swap_apply_def,views]
    · intro i hi
      fin_cases i <;> norm_num [batteryNo] at hi
      all_goals norm_num [childE,retainedE,finSumFinEquiv,Fin.addCases,Equiv.swap_apply_def]

end
end MindFormal.A595Carried.CT1.Embedded
