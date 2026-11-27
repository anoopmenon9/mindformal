import MindFormal.Chapters.Ch14.RV1Completion.Static
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! The source's two fixed utility anchors, two states and four acts.
All menus agree throughout p ∈ (1/2,1); numerical scores and weights do not. -/
namespace MindFormal.RV1Completion
noncomputable section
open Set RevealedChoice
attribute [local instance] Classical.decEq Classical.propDecidable

def anchorWeights (p : ℝ) : Fin 2 → ℝ := ![p,1-p]
def anchorFeatures : Fin 4 → Fin 2 → ℝ := ![![0,0],![0,1],![1,0],![1,1]]
def anchorScores (p : ℝ) : Fin 4 → ℝ := ![0,1-p,p,1]
def anchorTable (bar p : ℝ) : Finset (Fin 4) → Fin 5 :=
  fun menu ↦ staticCode menu (anchorScores p) bar

theorem anchor_score (p : ℝ) : linearScore (anchorWeights p) anchorFeatures = anchorScores p := by
  funext i
  fin_cases i <;> simp [linearScore,Fin.sum_univ_two,anchorWeights,anchorFeatures,anchorScores]

theorem anchor_probability {p : ℝ} (hp : p ∈ Ioo (1/2:ℝ) 1) :
    (∀ i, 0 < anchorWeights p i) ∧ (∑ i, anchorWeights p i) = 1 := by
  constructor
  · intro i
    fin_cases i <;> simp [anchorWeights] <;> linarith [hp.1,hp.2]
  · simp [anchorWeights,Fin.sum_univ_two]

theorem staticCode_mem {N : ℕ} (menu : Finset (Fin N)) (s : Fin N → ℝ) (bar : ℝ) :
    staticCode menu s bar ∈ menuWithOutside menu := by
  let _ : Nonempty {i // i ∈ menuWithOutside menu} :=
    ⟨⟨Fin.last N,by simp [menuWithOutside]⟩⟩
  exact (Quantal.winner (fun i : {i // i ∈ menuWithOutside menu} ↦ augmentedScore s bar i.val)).property

theorem static_order_congr {N : ℕ} (menu : Finset (Fin N)) (s s' : Fin N → ℝ) (bar : ℝ)
    (h : ∀ i j, augmentedScore s bar i ≤ augmentedScore s bar j ↔
      augmentedScore s' bar i ≤ augmentedScore s' bar j) :
    staticCode menu s bar = staticCode menu s' bar := by
  let w := staticCode menu s bar
  have hw := staticCode_mem menu s bar
  have hwins := (static_code_iff menu s bar w hw).mp rfl
  apply Eq.symm
  apply (static_code_iff menu s' bar w hw).mpr
  refine ⟨fun j hj ↦ (h j w).mp (hwins.1 j hj),fun j hj hjw ↦ ?_⟩
  exact lt_of_not_ge (fun hn ↦ (not_le_of_gt (hwins.2 j hj hjw)) ((h w j).mpr hn))

theorem anchor_order (bar p q : ℝ) (hbar : bar<0)
    (hp : p ∈ Ioo (1/2:ℝ) 1) (hq : q ∈ Ioo (1/2:ℝ) 1) :
    ∀ i j, augmentedScore (anchorScores p) bar i ≤ augmentedScore (anchorScores p) bar j ↔
      augmentedScore (anchorScores q) bar i ≤ augmentedScore (anchorScores q) bar j := by
  intro i j
  have hv (r : ℝ) : augmentedScore (anchorScores r) bar = ![0,1-r,r,1,bar] := by
    funext a
    refine Fin.lastCases ?_ (fun b ↦ ?_) a
    · rfl
    · simp only [augmentedScore,Fin.lastCases_castSucc]
      fin_cases b <;> rfl
  rw [hv p,hv q]
  fin_cases i <;> fin_cases j <;> norm_num <;>
    constructor <;> intro hh <;> linarith [hp.1,hp.2,hq.1,hq.2]

theorem anchor_all_menus (bar p q : ℝ) (hbar : bar<0)
    (hp : p ∈ Ioo (1/2:ℝ) 1) (hq : q ∈ Ioo (1/2:ℝ) 1) :
    anchorTable bar p = anchorTable bar q := by
  funext menu
  exact static_order_congr menu _ _ bar (anchor_order bar p q hbar hp hq)

/-- Even the complete menu table cannot supply exact numerical scores
or the normalized weights, with utility anchors fixed at zero and one.
The read at act 2 is already different. The comparison has no field probe. -/
theorem anchored_counterexample (bar : ℝ) (hbar : bar<0) :
    (∀ p ∈ Ioo (1/2:ℝ) 1, (∀ i, 0<anchorWeights p i) ∧ (∑ i, anchorWeights p i)=1) ∧
    (∀ p, linearScore (anchorWeights p) anchorFeatures 0=0 ∧
      linearScore (anchorWeights p) anchorFeatures 3=1) ∧
    anchorTable bar (3/5) = anchorTable bar (4/5) ∧
    anchorWeights (3/5) ≠ anchorWeights (4/5) ∧
    linearScore (anchorWeights (3/5)) anchorFeatures 2 ≠
      linearScore (anchorWeights (4/5)) anchorFeatures 2 ∧
    (¬∃ recover : (Finset (Fin 4) → Fin 5) → (Fin 4 → ℝ),
      ∀ p ∈ Ioo (1/2:ℝ) 1, recover (anchorTable bar p) = linearScore (anchorWeights p) anchorFeatures) ∧
    (¬∃ recover : (Finset (Fin 4) → Fin 5) → (Fin 2 → ℝ),
      ∀ p ∈ Ioo (1/2:ℝ) 1, recover (anchorTable bar p) = anchorWeights p) := by
  have ht := anchor_all_menus bar (3/5) (4/5) hbar (by norm_num) (by norm_num)
  have hw : anchorWeights (3/5) ≠ anchorWeights (4/5) := by
    intro he
    have := congrFun he 0
    norm_num [anchorWeights] at this
  have hs : linearScore (anchorWeights (3/5)) anchorFeatures 2 ≠
      linearScore (anchorWeights (4/5)) anchorFeatures 2 := by
    rw [anchor_score,anchor_score]
    norm_num [anchorScores]
  refine ⟨fun p hp ↦ anchor_probability hp,?_,ht,hw,hs,?_,?_⟩
  · intro p
    rw [anchor_score]
    simp [anchorScores]
  · rintro ⟨recover,hr⟩
    have he := (hr (3/5) (by norm_num)).symm.trans
      ((congrArg recover ht).trans (hr (4/5) (by norm_num)))
    exact hs (congrFun he 2)
  · rintro ⟨recover,hr⟩
    exact hw ((hr (3/5) (by norm_num)).symm.trans
      ((congrArg recover ht).trans (hr (4/5) (by norm_num))))

end
end MindFormal.RV1Completion
