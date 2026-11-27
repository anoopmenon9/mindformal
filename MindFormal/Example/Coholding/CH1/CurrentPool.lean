import MindFormal.Equations.Writing
import MindFormal.Equations.TargetLipschitz
set_option linter.style.header false
set_option linter.style.whitespace false

/-! CH1.1: pointwise complete-pool algebra. All transformed inputs are
retained, including both items, every associate and the receiver's own row.
The deletion changes one current input; it does not disable a writer. -/
namespace MindFormal.CoholdingCH1
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {C : Type*} [Fintype C]

def restPool (σ : ℝ) (J : C → ℝ) (i : C) : ℝ :=
  σ + ∑ j ∈ Finset.univ.erase i, J j

def cutoff (σ : ℝ) (single joint : C → ℝ) (i : C) (sender link : ℝ) : ℝ :=
  (single i * (restPool σ joint i-restPool σ single i) / restPool σ single i -
    (joint i-single i-sender*link)) / sender

theorem pool_split (σ : ℝ) (J : C → ℝ) (i : C) :
    pool σ J = J i+restPool σ J i := by
  classical
  unfold pool restPool
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  ring

theorem restPool_pos {σ : ℝ} (hσ : 0 < σ) (J : C → ℝ)
    (hJ : ∀ j, 0 ≤ J j) (i : C) : 0 < restPool σ J i := by
  classical
  exact add_pos_of_pos_of_nonneg hσ (Finset.sum_nonneg fun j _ ↦ hJ j)

theorem target_difference {σ g sender link : ℝ} (hσ : 0 < σ)
    (single joint : C → ℝ) (hs : ∀ j, 0 ≤ single j) (hj : ∀ j, 0 ≤ joint j)
    (i : C) (hx : 0 < sender)
    (ha : 0 < single i / pool σ single-g)
    (hb : 0 < joint i / pool σ joint-g) :
    normalizedTarget σ g joint i-normalizedTarget σ g single i =
      restPool σ single i*sender*(link-cutoff σ single joint i sender link) /
        (pool σ single*pool σ joint) := by
  have hr := restPool_pos hσ single hs i
  have hp := pool_pos σ single hσ hs
  have hq := pool_pos σ joint hσ hj
  unfold normalizedTarget
  rw [max_eq_left hb.le,max_eq_left ha.le]
  unfold cutoff
  rw [pool_split σ single i] at hp
  rw [pool_split σ joint i] at hq
  rw [pool_split σ single i,pool_split σ joint i]
  field_simp
  ring

theorem help_iff {σ g sender link : ℝ} (hσ : 0 < σ)
    (single joint : C → ℝ) (hs : ∀ j, 0 ≤ single j) (hj : ∀ j, 0 ≤ joint j)
    (i : C) (hx : 0 < sender)
    (ha : 0 < single i / pool σ single-g)
    (hb : 0 < joint i / pool σ joint-g) :
    normalizedTarget σ g single i < normalizedTarget σ g joint i ↔
      cutoff σ single joint i sender link < link := by
  have hr := restPool_pos hσ single hs i
  have hp := pool_pos σ single hσ hs
  have hq := pool_pos σ joint hσ hj
  rw [← sub_pos, target_difference hσ single joint hs hj i hx ha hb,
    div_pos_iff_of_pos_right (mul_pos hp hq),
    mul_pos_iff_of_pos_left (mul_pos hr hx),sub_pos]

def deleteInput (joint : C → ℝ) (i : C) (sender link : ℝ) : C → ℝ :=
  Function.update joint i (max (joint i-sender*link) 0)

theorem deletion_rest (σ : ℝ) (joint : C → ℝ) (i : C) (sender link : ℝ) :
    restPool σ (deleteInput joint i sender link) i = restPool σ joint i := by
  classical
  unfold restPool deleteInput
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _

theorem indispensable {σ g sender link : ℝ} (hσ : 0 < σ) (hg : 0 ≤ g)
    (single joint : C → ℝ) (hs : ∀ j, 0 ≤ single j) (hj : ∀ j, 0 ≤ joint j)
    (i : C) (hx : 0 < sender)
    (ha : 0 < single i / pool σ single-g)
    (hb : 0 < joint i / pool σ joint-g)
    (hc : 0 < cutoff σ single joint i sender link)
    (hw : cutoff σ single joint i sender link < link) :
    normalizedTarget σ g single i < normalizedTarget σ g joint i ∧
      normalizedTarget σ g (deleteInput joint i sender link) i <
        normalizedTarget σ g single i := by
  classical
  refine ⟨(help_iff hσ single joint hs hj i hx ha hb).mpr hw,?_⟩
  have hr := restPool_pos hσ single hs i
  have hq := restPool_pos hσ joint hj i
  have hp := pool_pos σ single hσ hs
  have hJi : 0 < single i := by
    have hh : 0 < single i / pool σ single := by linarith
    exact (div_pos_iff_of_pos_right hp).mp hh
  have hc' : (joint i-single i-sender*link)*restPool σ single i <
      single i*(restPool σ joint i-restPool σ single i) := by
    unfold cutoff at hc
    have hh := (div_pos_iff_of_pos_right hx).mp hc
    have hh' : joint i-single i-sender*link <
        single i*(restPool σ joint i-restPool σ single i)/restPool σ single i := by linarith
    exact (lt_div_iff₀ hr).mp hh'
  have hcross : max (joint i-sender*link) 0*restPool σ single i <
      single i*restPool σ joint i := by
    by_cases hh : 0 ≤ joint i-sender*link
    · rw [max_eq_left hh]; nlinarith
    · rw [max_eq_right (le_of_not_ge hh)]
      simpa using mul_pos hJi hq
  have hpd : 0 < max (joint i-sender*link) 0+restPool σ joint i :=
    add_pos_of_nonneg_of_pos (le_max_right _ _) hq
  have hshare : max (joint i-sender*link) 0 /
      (max (joint i-sender*link) 0+restPool σ joint i) < single i/pool σ single := by
    rw [div_lt_div_iff₀ hpd hp,pool_split σ single i]
    nlinarith
  unfold normalizedTarget
  rw [max_eq_left ha.le,pool_split σ (deleteInput joint i sender link) i,
    deletion_rest]
  simp only [deleteInput,Function.update_self]
  exact max_lt (by linarith) ha

def reluLoad (raw : C → ℝ) : C → ℝ := fun i ↦ max (raw i) 0

theorem relu_deletion {σ g sender link : ℝ} (hσ : 0 < σ) (hg : 0 ≤ g)
    (raw : C → ℝ) (i : C)
    (ha : 0 < reluLoad raw i / pool σ (reluLoad raw)-g) :
    deleteInput (reluLoad raw) i sender link =
      reluLoad (Function.update raw i (raw i-sender*link)) := by
  have hp := pool_pos σ (reluLoad raw) hσ (fun _ ↦ le_max_right _ _)
  have hJ : 0 < reluLoad raw i := by
    apply (div_pos_iff_of_pos_right hp).mp
    linarith
  have hraw : 0 < raw i := by
    change 0 < max (raw i) 0 at hJ
    exact (lt_max_iff.mp hJ).resolve_right (lt_irrefl _)
  ext j
  by_cases hj : j = i
  · subst j
    simp [deleteInput,reluLoad,max_eq_left hraw.le]
  · simp [deleteInput,reluLoad,hj]

theorem relu_indispensable {σ g sender link : ℝ} (hσ : 0 < σ) (hg : 0 ≤ g)
    (single joint : C → ℝ) (i : C) (hx : 0 < sender)
    (ha : 0 < reluLoad single i / pool σ (reluLoad single)-g)
    (hb : 0 < reluLoad joint i / pool σ (reluLoad joint)-g)
    (hc : 0 < cutoff σ (reluLoad single) (reluLoad joint) i sender link)
    (hw : cutoff σ (reluLoad single) (reluLoad joint) i sender link < link) :
    normalizedTarget σ g (reluLoad single) i < normalizedTarget σ g (reluLoad joint) i ∧
      normalizedTarget σ g (reluLoad (Function.update joint i (joint i-sender*link))) i <
        normalizedTarget σ g (reluLoad single) i := by
  have hh := indispensable hσ hg (reluLoad single) (reluLoad joint)
    (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _) i hx ha hb hc hw
  rwa [relu_deletion hσ hg joint i hb] at hh

end
end MindFormal.CoholdingCH1
