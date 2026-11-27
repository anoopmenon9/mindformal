import MindFormal.Example.TaskPreparations.Experiments
import MindFormal.Example.TaskPreparations.PoolTube
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option maxRecDepth 8192
namespace MindFormal.ReasoningPreparations
noncomputable section
open Set MindFormal.TaskPreparations
open scoped NNReal BigOperators

/-- Four reads of one brought bank: rating of two known odd numbers,
then membership of those same numbers. The feature and definition ports
are distinct, and the seven report receivers receive no external input. -/
def oddZ : Fin 4 → ℚ := ![1/50,2/25,1/50,2/25]
def oddRule : Fin 4 → ℚ := ![0,0,1/20,1/20]
def oddAnchor (i : Fin 15) : ℚ := i.val/50
def oddBaseLinks (i j : Fin 15) : ℚ :=
  if i.val<7 then
    if j=7 then 2*oddAnchor i else
    if j=8 then (if i=0 then 80 else 0) else
    if j=9 then 5*(2-(oddAnchor i)^2) else 0
  else if i=7 then (if j=9 then 5 else if j=10 then 50 else 0)
  else if i=8 then (if j=9 then 5 else if j=11 then 50 else 0)
  else 0
def oddLinks (i j : Fin 15) : ℚ :=
  if i=12 then -(∑ k,oddBaseLinks k j) else oddBaseLinks i j
def oddInput (a : Fin 4) : Fin 15 → ℚ :=
  ![0,0,0,0,0,0,0,0,0,21,1+200*oddZ a,1+200*oddRule a,
    67-200*(oddZ a+oddRule a),0,0]
def oddTarget (a : Fin 4) (i : Fin 15) : ℚ :=
  if i.val<7 then (1+2*oddAnchor i*oddZ a-(oddAnchor i)^2+
    (if i=0 then 80*oddRule a else 0))/100
  else if i=7 then oddZ a
  else if i=8 then oddRule a
  else if i=9 then 1/5
  else if i=10 then 2*oddZ a
  else if i=11 then 2*oddRule a
  else if i=12 then (125091/2500-(7521/25)*oddZ a-380*oddRule a)/100
  else 0
def oddStart (a : Fin 4) (i : Fin 15) : ℚ := if i.val<7 then 0 else oddTarget a i
def oddWinner : Fin 4 → Fin 15 := ![1,4,0,0]
def oddMask (i : Fin 15) : Bool := i.val<7
def oddData (a : Fin 4) := data 13 oddLinks 0 (oddStart a) 0 tinyQ (2*tinyQ)
  (1/1000) 2 oddMask

theorem odd_admissible (a : Fin 4) : (oddData a).Admissible :=
  data_admissible 13 oddLinks 0 (oddStart a) 0 tinyQ (2*tinyQ) (1/1000) 2 oddMask
    (by norm_num [tinyQ]) (by norm_num [tinyQ]) (by norm_num)

theorem odd_columns (j : Fin 15) : ∑ i,oddLinks i j=0 := by
  fin_cases j <;> norm_num [oddLinks,oddBaseLinks,oddAnchor,Fin.sum_univ_succ]
theorem odd_link_bounds :
    (∀ i j, |oddLinks i j|≤80) ∧ (∀ i, ∑ j,|oddLinks i j|≤350) := by
  norm_num [Fin.forall_fin_succ,oddLinks,oddBaseLinks,oddAnchor,Fin.sum_univ_succ]
theorem odd_input_data (a : Fin 4) :
    (∑ i,oddInput a i)=90 ∧ (∀ i, 0≤oddInput a i ∧ oddInput a i≤99) ∧
    oddInput a 13=0 ∧ oddInput a 14=0 := by
  fin_cases a <;> norm_num [oddInput,oddZ,oddRule,Fin.sum_univ_succ,Fin.forall_fin_succ]
set_option maxHeartbeats 800000 in
-- Four complete fifteen-coordinate tables are reduced by kernel arithmetic.
theorem odd_target_data (a : Fin 4) :
    (∀ i, 0≤oddTarget a i ∧ oddTarget a i≤1) ∧
    (∀ i, 0≤oddStart a i ∧ oddStart a i≤1) ∧
    (∀ i, oddInput a i+∑ j,oddLinks i j*oddStart a j=
      if i.val<13 then 1+100*oddTarget a i else 0) := by
  fin_cases a <;> norm_num [Fin.forall_fin_succ,oddTarget,oddStart,oddInput,
    oddZ,oddRule,oddLinks,oddBaseLinks,oddAnchor,Fin.sum_univ_succ]

/-- The two acquired routes and all seven scale links belong to the same
bank. No report, category or definition answer is injected in the input. -/
theorem odd_routes :
    (∀ a i, i.val<9 → oddInput a i=0) ∧
    (∀ i : Fin 15, i.val<7 → oddLinks i 7=2*oddAnchor i ∧
      oddLinks i 9=5*(2-(oddAnchor i)^2)) ∧
    oddLinks 7 10=50 ∧ oddLinks 8 11=50 ∧ oddLinks 0 8=80 ∧
    oddWinner 0=1 ∧ oddWinner 1=4 ∧ oddWinner 2=0 ∧ oddWinner 3=0 := by
  norm_num [Fin.forall_fin_succ,oddInput,oddLinks,oddBaseLinks,oddAnchor,oddWinner]

def oddReference (a : Fin 4) (t : ℝ) (i : Fin 15) : ℝ :=
  if i.val<7 then (oddTarget a i:ℝ)*(1-Real.exp (-t)) else oddTarget a i

theorem odd_reference_continuous (a : Fin 4) : Continuous (oddReference a) := by
  apply continuous_pi
  intro i
  unfold oddReference
  split_ifs <;> fun_prop
theorem odd_reference_start (a : Fin 4) : ∀ i, oddReference a 0 i=oddStart a i := by
  intro i
  simp [oddReference,oddStart,apply_ite Rat.cast]
theorem odd_reference_derivative (a : Fin 4) (i : Fin 15) (t : ℝ) :
    HasDerivAt (fun s ↦ oddReference a s i) ((oddTarget a i:ℝ)-oddReference a t i) t := by
  unfold oddReference
  split_ifs
  · convert (hasDerivAt_const t (1:ℝ) |>.sub ((hasDerivAt_id t).neg.exp)).const_mul
      (oddTarget a i:ℝ) using 1 <;> simp [Pi.sub_apply,Pi.neg_apply,id_eq,mul_sub]
  · simpa using hasDerivAt_const t (oddTarget a i:ℝ)

theorem odd_reference_raw (a : Fin 4) (t : ℝ) (i : Fin 15) :
    (oddInput a i:ℝ)+∑ j,(oddLinks i j:ℝ)*oddReference a t j=
      if i.val<13 then 1+100*(oddTarget a i:ℝ) else 0 := by
  have hz : ∀ j, (oddLinks i j:ℝ)*oddReference a t j=
      (oddLinks i j:ℝ)*(oddStart a j:ℝ) := by
    intro j
    by_cases hj:j.val<7
    · have hw : oddLinks i j=0 := by
        fin_cases j <;> norm_num at hj <;>
          fin_cases i <;> norm_num [oddLinks,oddBaseLinks,oddAnchor,Fin.sum_univ_succ]
      simp [hw]
    · simp [oddReference,oddStart,hj]
  simp_rw [hz]
  have h := (odd_target_data a).2.2 i
  by_cases hi:i.val<13 <;> simp only [hi,↓reduceIte] at h ⊢ <;> exact_mod_cast h

theorem odd_reference_branch (a : Fin 4) (t : ℝ) (i : Fin 15) :
    ((oddInput a i:ℝ)=0 ∧ ∀ j,(oddLinks i j:ℝ)=0) ∨
      1≤(oddInput a i:ℝ)+∑ j,(oddLinks i j:ℝ)*oddReference a t j := by
  by_cases hi:i.val<13
  · right
    rw [odd_reference_raw,ite_eq_left hi]
    have h : (0:ℝ)≤oddTarget a i := by exact_mod_cast (odd_target_data a).1 i |>.1
    linarith
  · left
    fin_cases i <;> norm_num at hi <;>
      norm_num [oddInput,oddLinks,oddBaseLinks,oddAnchor,Fin.forall_fin_succ]

theorem odd_reference_target (a : Fin 4) (t : ℝ) (i : Fin 15) :
    referenceTarget (fun j ↦ (oddInput a j:ℝ)) (fun j k ↦ (oddLinks j k:ℝ))
      (oddReference a t) i=oddTarget a i := by
  unfold referenceTarget
  rw [odd_reference_raw]
  by_cases hi:i.val<13
  · rw [ite_eq_left hi]
    have hn : (0:ℝ)≤oddTarget a i := by exact_mod_cast (odd_target_data a).1 i |>.1
    have he : (1+100*(oddTarget a i:ℝ))/100-1/100=(oddTarget a i:ℝ) := by ring
    rw [he,max_eq_left hn]
  · rw [ite_eq_right hi]
    fin_cases i <;> norm_num at hi <;> norm_num [oddTarget]

end
end MindFormal.ReasoningPreparations
