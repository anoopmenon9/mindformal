import MindFormal.Tools.RationalExpr
import MindFormal.Equations.FirstCrossing
import MindFormal.Equations.NativeComparison
import MindFormal.Equations.NativeRaceCertificate
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.ReasoningPreparations
noncomputable section
open Set
open scoped BigOperators

/-- VN1: adjacent arms are unloaded/loaded, in the printed class order. -/
def beliefSupport : Fin 8 → Fin 2 → ℚ :=
  ![![2/5,3/5],![2/5,3/5],![3/10,3/5],![3/10,3/5],
    ![7/10,3/10],![7/10,3/10],![3/5,3/10],![3/5,3/10]]
def beliefPool : Fin 8 → ℚ := ![5/2,15/4,12/5,73/20,5/2,15/4,12/5,73/20]
def beliefTarget (a : Fin 8) (i : Fin 2) : ℚ := beliefSupport a i/beliefPool a-1/50
def beliefStart : Fin 8 → Fin 2 → ℚ :=
  ![![3/50,0],![3/50,0],![0,0],![0,0],![3/50,0],![3/50,0],![0,0],![0,0]]
def beliefWinner : Fin 8 → Fin 2 := ![0,1,1,1,0,0,0,0]
def beliefLo : Fin 8 → ℚ := ![1/5,7/10,3/10,13/20,1/20,3/20,3/10,13/20]
def beliefHi : Fin 8 → ℚ := ![2/5,19/20,11/20,19/20,3/20,3/10,11/20,19/20]
def beliefRatio : Fin 8 → ℚ := ![4/3,7/3,23/15,527/235,10/9,16/13,23/15,527/235]
def beliefScore (a : Fin 8) (t : ℝ) (i : Fin 2) : ℝ :=
  referenceActivity 1 (beliefTarget a i) (beliefStart a i) t

def expLower (t : ℚ) : ℚ := ∑ k ∈ Finset.range 8, t^k/(k.factorial:ℚ)
def scoreLower (a : Fin 8) (t : ℚ) (i : Fin 2) : ℚ :=
  beliefTarget a i+(beliefStart a i-beliefTarget a i)/expLower t
def scoreUpper (a : Fin 8) (t : ℚ) (i : Fin 2) : ℚ :=
  beliefTarget a i+(beliefStart a i-beliefTarget a i)/expUpper t

theorem exp_lower_bound (t : ℚ) (ht : 0 ≤ t) : (expLower t : ℝ) ≤ Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg (x:=(t:ℝ)) (by exact_mod_cast ht) 8
  simpa [expLower] using h

theorem negative_exp_bounds (t : ℚ) (ht : 0≤t) (ht1 : t≤1) (hl : 0<expLower t) :
    (1/(expUpper t):ℝ) ≤ Real.exp (-(t:ℝ)) ∧
      Real.exp (-(t:ℝ)) ≤ 1/(expLower t) := by
  have hlo : (0:ℝ)<expLower t := by exact_mod_cast hl
  have hlow := exp_lower_bound t ht
  have hupp := exp_le_expUpper ht ht1
  rw [Real.exp_neg]
  exact ⟨by simpa only [one_div] using one_div_le_one_div_of_le (Real.exp_pos _) hupp,
    by simpa only [one_div] using one_div_le_one_div_of_le hlo hlow⟩

theorem belief_data :
    (∀ a i, beliefStart a i<beliefTarget a i) ∧
    (∀ a, 0≤beliefLo a ∧ beliefLo a≤beliefHi a ∧ beliefHi a≤1 ∧
      0<expLower (beliefLo a) ∧ 0<expLower (beliefHi a)) ∧
    (∀ a, (∀ i, scoreUpper a (beliefLo a) i<77/1000) ∧
      83/1000<scoreLower a (beliefHi a) (beliefWinner a) ∧
      ∀ i, i≠beliefWinner a → scoreUpper a (beliefHi a) i<77/1000) := by
  norm_num [Fin.forall_fin_succ,beliefStart,beliefTarget,beliefSupport,beliefPool,
    beliefLo,beliefHi,beliefWinner,scoreUpper,scoreLower,expUpper,expLower,Finset.sum_range_succ]

theorem belief_endpoint_bounds (a : Fin 8) (i : Fin 2) (t : ℚ)
    (ht : 0≤t) (ht1 : t≤1) (hl : 0<expLower t) :
    (scoreLower a t i : ℝ) ≤ beliefScore a t i ∧
      beliefScore a t i ≤ (scoreUpper a t i : ℝ) := by
  have he := negative_exp_bounds t ht ht1 hl
  have hc : (beliefStart a i:ℝ)-(beliefTarget a i:ℝ) ≤ 0 := by
    have h : (beliefStart a i:ℝ)<beliefTarget a i := by exact_mod_cast belief_data.1 a i
    linarith
  have hlow := mul_le_mul_of_nonpos_left he.2 hc
  have hupp := mul_le_mul_of_nonpos_left he.1 hc
  simp only [beliefScore,referenceActivity,neg_mul,one_mul,scoreLower,scoreUpper,
    Rat.cast_add,Rat.cast_sub,Rat.cast_div] at *
  simp only [div_eq_mul_inv,one_mul] at hlow hupp ⊢
  exact ⟨add_le_add_right hlow _,add_le_add_right hupp _⟩

/-- Every printed bracket has more than .003 clearance for the winner,
all pre-window scores, and all rival scores through the entire window. -/
theorem belief_margins (a : Fin 8) :
    (∀ t ∈ Icc (0:ℝ) (beliefLo a), ∀ i, beliefScore a t i<77/1000) ∧
    83/1000<beliefScore a (beliefHi a) (beliefWinner a) ∧
    (∀ t ∈ Icc (0:ℝ) (beliefHi a), ∀ i, i≠beliefWinner a →
      beliefScore a t i<77/1000) := by
  have ht := belief_data.2.1 a
  have hn := belief_data.2.2 a
  have mono (i : Fin 2) : Monotone (fun t ↦ beliefScore a t i) := by
    apply (referenceActivity_strictMono (by norm_num : (0:ℝ)<1) _).monotone
    exact_mod_cast belief_data.1 a i
  refine ⟨?_,?_,?_⟩
  · intro t htt i
    have hb := (belief_endpoint_bounds a i (beliefLo a) ht.1 (ht.2.1.trans ht.2.2.1) ht.2.2.2.1).2
    have hh : (scoreUpper a (beliefLo a) i:ℝ)<77/1000 := by
      have h := (Rat.cast_lt (K:=ℝ)).mpr (hn.1 i)
      norm_num at h
      exact h
    exact ((mono i htt.2).trans hb).trans_lt hh
  · have hb := (belief_endpoint_bounds a (beliefWinner a) (beliefHi a)
      (ht.1.trans ht.2.1) ht.2.2.1 ht.2.2.2.2).1
    have hh : (83/1000:ℝ)<scoreLower a (beliefHi a) (beliefWinner a) := by
      have h := (Rat.cast_lt (K:=ℝ)).mpr hn.2.1
      norm_num at h
      exact h
    exact hh.trans_le hb
  · intro t htt i hi
    have hb := (belief_endpoint_bounds a i (beliefHi a)
      (ht.1.trans ht.2.1) ht.2.2.1 ht.2.2.2.2).2
    have hh : (scoreUpper a (beliefHi a) i:ℝ)<77/1000 := by
      have h := (Rat.cast_lt (K:=ℝ)).mpr (hn.2.2 i hi)
      norm_num at h
      exact h
    exact ((mono i htt.2).trans hb).trans_lt hh

/-- Full pool includes the background and the unchanged reminder increment;
all candidate clocks are finite except the explicitly subbar valid rival. -/
theorem belief_pool_and_times (a : Fin 8) :
    beliefPool a=1+1/2+(∑ i,beliefSupport a i)+(if a.val%2=1 then 5/4 else 0) ∧
    passageTime 1 (beliefTarget a (beliefWinner a)) (beliefStart a (beliefWinner a)) (2/25)=
      Real.log (beliefRatio a) := by
  fin_cases a <;> norm_num [beliefPool,beliefTarget,beliefSupport,beliefStart,beliefWinner,
    beliefRatio,passageTime,Fin.sum_univ_succ]

/-- The eight actual held native first reports, with no supplied winner. -/
theorem belief_native (a : Fin 8) {H : ℝ} (hH : (beliefHi a:ℝ)≤H)
    (S : NativeSearch (fun t i ↦ beliefScore a t i-2/25) (beliefScore a) 0 H) :
    ∃ t ∈ Ioo (beliefLo a:ℝ) (beliefHi a:ℝ), S.event=some (t,beliefWinner a) := by
  have hm := belief_margins a
  have ht := belief_data.2.1 a
  have h0 : (0:ℝ)≤beliefLo a := by exact_mod_cast ht.1
  have hlu : (beliefLo a:ℝ)≤beliefHi a := by exact_mod_cast ht.2.1
  obtain ⟨t,htt,hev⟩ := native_first_certificate S (beliefWinner a)
    (h0.trans hlu) hH
    (fun t ht0 htl i ↦ by have := hm.1 t ⟨ht0,htl.le⟩ i; linarith)
    (by linarith [hm.2.1])
    (by intro t htt j hj hjq; have := hm.2.2 t ⟨h0.trans htt.1,htt.2⟩ j hj; exact False.elim (by linarith))
  have hlt : (beliefLo a:ℝ)<t := by
    by_contra hn
    have hx := hm.1 t ⟨S.attained t _ hev |>.1,le_of_not_gt hn⟩ (beliefWinner a)
    have hq := (S.attained t _ hev).2.2
    linarith
  have htu : t<(beliefHi a:ℝ) := by
    have contact := native_guard_contact S (beliefWinner a) hev (by
      intro j
      have hx := hm.1 0 ⟨le_rfl,h0⟩ j
      linarith)
    by_contra hn
    have he : t=(beliefHi a:ℝ) := le_antisymm htt.2 (le_of_not_gt hn)
    rw [he] at contact
    linarith [contact.1,hm.2.1]
  exact ⟨t,⟨hlt,htu⟩,hev⟩

end
end MindFormal.ReasoningPreparations
