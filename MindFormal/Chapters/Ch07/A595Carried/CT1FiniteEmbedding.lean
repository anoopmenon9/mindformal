import MindFormal.Chapters.Ch07.A595Carried.CT1CliqueMaps

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set Filter
open scoped Topology BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {N : ℕ}

/-- A limit is used only to select finite positive doses inside a
closed image. The witness extracted from that image still has the
declared finite word of full-II blocks. -/
theorem closed_holdLimit {E : Type*} [TopologicalSpace E] {K : Set E}
    (hK : IsClosed K) (f : Bank N → E) (hf : Continuous f)
    (a : Fin N → ℝ) (ha : ∀ i,0 ≤ a i) (hA : 0 < ∑ j,a j^2) (W : Bank N)
    (hmem : ∀ d : ℝ,0 < d → f (holdMap a d W) ∈ K) : f (holdLimit a W) ∈ K :=
  hK.mem_of_tendsto (hf.continuousAt.tendsto.comp (holdMap_tendsto a ha hA W))
    ((eventually_gt_atTop 0).mono hmem)

set_option linter.unusedSimpArgs false in
theorem two_singletons_tendsto (W : Bank N) (b c : Fin N) (hbc : b ≠ c)
    {a : ℕ → ℝ} (ha : ∀ n,0 < a n) (hlim : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n ↦ holdLimit (level {c} (a n)) (holdLimit (level {b} (a n)) W))
      atTop (𝓝 (clear c (clear b W))) := by
  have hθ : Tendsto (fun n ↦ (9/10)*a n/((9/10)+(1-9/10)*a n)) atTop (𝓝 0) := by
    have hd := ((tendsto_const_nhds (x := (9/10 : ℝ))).mul hlim).div
      ((tendsto_const_nhds (x := (9/10 : ℝ))).add
        ((tendsto_const_nhds (x := (1-9/10 : ℝ))).mul hlim)) (by norm_num)
    convert hd using 1
    norm_num
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simp only [holdLimit_singleton _ (ha _),clear]
  by_cases hib : i=b <;> by_cases hic : i=c <;> by_cases hjb : j=b <;> by_cases hjc : j=c
  all_goals try exact (hbc (hib.symm.trans hic)).elim
  all_goals try exact (hbc (hjb.symm.trans hjc)).elim
  all_goals simp only [hib,hic,hjb,hjc,hbc,hbc.symm,ite_true,ite_false,or_true,or_false]
  all_goals first | exact hθ | exact tendsto_const_nhds

namespace Embedded

def parent : Finset (Fin 6) := {0,1,2,3,4}
def retained : Finset (Fin 6) := {0,1,2}
def child : Finset (Fin 6) := {3,4,5}
def initial : Bank 6 := clique parent (1/10)
def retainedOnly : Bank 6 := clique retained (3/16)
def afterShedding : Bank 6 := retainedOnly+clique {3,4} (1/10)
def low : Bank 6 := retainedOnly+clique child (3/50)
def high : Bank 6 := retainedOnly+clique child (1/10)
def lowDose : ℝ := 125/24*Real.log (25/17)
def incrementDose : ℝ := 125/24*Real.log (51/35)
def parentDose : ℝ := 5*Real.log (9/4)

theorem doses_positive : 0 < parentDose ∧ 0 < lowDose ∧ 0 < incrementDose := by
  exact ⟨mul_pos (by norm_num) (Real.log_pos (by norm_num)),
    mul_pos (by norm_num) (Real.log_pos (by norm_num)),
    mul_pos (by norm_num) (Real.log_pos (by norm_num))⟩

theorem parent_acquisition : holdMap (level parent (1/5)) parentDose 0=initial := by
  have hz : (0 : Bank 6)=clique parent 0 := by funext i j; simp [clique]
  rw [hz,hold_clique parent (by simp [parent]) (by norm_num)]
  norm_num [parent,parentDose,initial]
  have he : -((1/5 : ℝ)*(5*Real.log (9/4))) = -Real.log (9/4) := by ring
  rw [he,Real.exp_neg,Real.exp_log (by norm_num)]
  norm_num

theorem parent_shedding : holdLimit (level retained (1/5)) initial=afterShedding := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [holdLimit,level,initial,parent,retained,afterShedding,retainedOnly,
      clique,Fin.sum_univ_succ]

theorem clear_shedding : clear 4 (clear 3 afterShedding)=retainedOnly := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [clear,afterShedding,retainedOnly,clique,retained]

theorem child_low : holdMap (level child (1/5)) lowDose retainedOnly=low := by
  funext i j
  have he : Real.exp (-((24/125 : ℝ)*(125/24*Real.log (25/17))))=17/25 := by
    rw [show -((24/125 : ℝ)*(125/24*Real.log (25/17))) = -Real.log (25/17) by ring,
      Real.exp_neg,Real.exp_log (by norm_num)]
    norm_num
  fin_cases i <;> fin_cases j <;>
    norm_num [holdMap,coholdRow,level,child,lowDose,retainedOnly,low,clique,retained,
      Fin.sum_univ_succ,he]

theorem child_increment : holdMap (level child (1/5)) incrementDose low=high := by
  funext i j
  have he : Real.exp (-((24/125 : ℝ)*(125/24*Real.log (51/35))))=35/51 := by
    rw [show -((24/125 : ℝ)*(125/24*Real.log (51/35))) = -Real.log (51/35) by ring,
      Real.exp_neg,Real.exp_log (by norm_num)]
    norm_num
  fin_cases i <;> fin_cases j <;>
    norm_num [holdMap,coholdRow,level,child,incrementDose,retainedOnly,low,high,clique,retained,
      Fin.sum_univ_succ,he]

/-- The output keeps the post-shedding bank as well as both child
banks. Thus one finite word must fit all three read stages. -/
def output (W V : Bank 6) : Fin 3 → Bank 6 :=
  ![W,holdMap (level child (1/5)) lowDose V,
    holdMap (level child (1/5)) incrementDose (holdMap (level child (1/5)) lowDose V)]

def family : Set (Fin 3 → Bank 6) := {Z | ∃ a ∈ Ioc (0 : ℝ) 1,
  ∃ d₀ : ℝ,0 < d₀ ∧ ∃ d₁ : ℝ,0 < d₁ ∧ ∃ d₂ : ℝ,0 < d₂ ∧
  Z=output (holdMap (level retained (1/5)) d₀ initial)
    (holdMap (level {4} a) d₂
      (holdMap (level {3} a) d₁ (holdMap (level retained (1/5)) d₀ initial)))}

theorem output_continuous : Continuous (fun p : Bank 6 × Bank 6 ↦ output p.1 p.2) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact (holdMap_continuous _ _).comp continuous_snd
  · exact (holdMap_continuous _ _).comp ((holdMap_continuous _ _).comp continuous_snd)

theorem finite_word_dense : (![afterShedding,low,high] : Fin 3 → Bank 6) ∈ closure family := by
  have hparent : ∀ a ∈ Ioc (0 : ℝ) 1,∀ d₁ : ℝ,0 < d₁ → ∀ d₂ : ℝ,0 < d₂ →
      output afterShedding (holdMap (level {4} a) d₂ (holdMap (level {3} a) d₁ afterShedding)) ∈
        closure family := by
    intro a ha d₁ hd₁ d₂ hd₂
    rw [← parent_shedding]
    apply closed_holdLimit isClosed_closure
      (fun W ↦ output W (holdMap (level {4} a) d₂ (holdMap (level {3} a) d₁ W)))
      (output_continuous.comp (continuous_id.prodMk
        ((holdMap_continuous _ _).comp (holdMap_continuous _ _))))
      _ (fun i ↦ (level_bounded retained (by norm_num) i).1)
      (level_effective retained (by simp [retained]) (by norm_num)) initial
    intro d₀ hd₀
    exact subset_closure ⟨a,ha,d₀,hd₀,d₁,hd₁,d₂,hd₂,rfl⟩
  have hfirst : ∀ a ∈ Ioc (0 : ℝ) 1,∀ d₂ : ℝ,0 < d₂ →
      output afterShedding (holdMap (level {4} a) d₂ (holdLimit (level {3} a) afterShedding)) ∈
        closure family := by
    intro a ha d₂ hd₂
    apply closed_holdLimit isClosed_closure
      (fun W ↦ output afterShedding (holdMap (level {4} a) d₂ W))
      (output_continuous.comp (continuous_const.prodMk (holdMap_continuous _ _)))
      _ (fun i ↦ (level_bounded {3} ⟨ha.1.le,ha.2⟩ i).1)
      (level_effective {3} (by simp) ha.1) afterShedding
    exact fun d₁ hd₁ ↦ hparent a ha d₁ hd₁ d₂ hd₂
  have hsecond : ∀ a ∈ Ioc (0 : ℝ) 1,
      output afterShedding (holdLimit (level {4} a) (holdLimit (level {3} a) afterShedding)) ∈
        closure family := by
    intro a ha
    apply closed_holdLimit isClosed_closure (output afterShedding)
      (output_continuous.comp (continuous_const.prodMk continuous_id))
      _ (fun i ↦ (level_bounded {4} ⟨ha.1.le,ha.2⟩ i).1)
      (level_effective {4} (by simp) ha.1) _
    exact fun d₂ hd₂ ↦ hfirst a ha d₂ hd₂
  let a : ℕ → ℝ := fun n ↦ 1/((n : ℝ)+1)
  have ha : ∀ n,a n ∈ Ioc (0 : ℝ) 1 := by
    intro n
    exact ⟨by dsimp only [a]; positivity,
      by dsimp only [a]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  have ht := two_singletons_tendsto afterShedding 3 4 (by decide) (fun n ↦ (ha n).1)
    (show Tendsto a atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat)
  rw [clear_shedding] at ht
  have hfc : Continuous (output afterShedding) :=
    output_continuous.comp (continuous_const.prodMk continuous_id)
  have hout := hfc.continuousAt.tendsto.comp ht
  have hmem := isClosed_closure.mem_of_tendsto hout (Eventually.of_forall fun n ↦ hsecond (a n) (ha n))
  simpa only [output,child_low,child_increment] using hmem

end Embedded
end
end MindFormal.A595Carried.CT1
