import MindFormal.Chapters.Ch07.A595Carried.CT1IdealClosure

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set Filter
open scoped Topology BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {N : ℕ}

def level (S : Finset (Fin N)) (a : ℝ) : Fin N → ℝ := fun i ↦ if i ∈ S then a else 0
def clique (S : Finset (Fin N)) (w : ℝ) : Bank N :=
  fun i j ↦ if i ∈ S ∧ j ∈ S then w else 0

theorem level_bounded (S : Finset (Fin N)) {a : ℝ} (ha : a ∈ Icc 0 1) :
    ∀ i,level S a i ∈ Icc 0 1 := by
  intro i
  by_cases hi : i ∈ S <;> simp [level,hi,ha]

theorem level_square_sum (S : Finset (Fin N)) (a : ℝ) :
    (∑ j,level S a j^2)=(S.card : ℝ)*a^2 := by
  simp [level,Finset.sum_ite_mem]

theorem level_effective (S : Finset (Fin N)) (hS : S.Nonempty) {a : ℝ} (ha : 0 < a) :
    0 < ∑ j,level S a j^2 := by
  rw [level_square_sum]
  exact mul_pos (by exact_mod_cast Finset.card_pos.mpr hS) (sq_pos_of_pos ha)

theorem clique_dot (S : Finset (Fin N)) (a w : ℝ) (i : Fin N) :
    (∑ l,level S a l*clique S w i l)=if i ∈ S then (S.card : ℝ)*a*w else 0 := by
  by_cases hi : i ∈ S
  · simp [level,clique,hi,Finset.sum_ite_mem]
    ring
  · simp [level,clique,hi]

/-- Full II on a clique includes every diagonal. No inactive row is
dropped: outside the clique it is exactly zero in this particular input. -/
theorem hold_clique (S : Finset (Fin N)) (hS : S.Nonempty) {a : ℝ} (ha : 0 < a)
    (w d : ℝ) :
    holdMap (level S a) d (clique S w)=
      clique S ((9/10*a^2/((1-9/10)*(S.card : ℝ)*a^2+9/10*a))+
        (w-(9/10*a^2/((1-9/10)*(S.card : ℝ)*a^2+9/10*a)))*
          Real.exp (-(((1-9/10)*(S.card : ℝ)*a^2+9/10*a)*d))) := by
  have hk : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have hA : (S.card : ℝ)*a^2 ≠ 0 := ne_of_gt (mul_pos hk (sq_pos_of_pos ha))
  have hd : (1-9/10)*(S.card : ℝ)*a^2+9/10*a ≠ 0 := by positivity
  funext i j
  unfold holdMap coholdRow
  rw [level_square_sum,clique_dot]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp only [level,clique,hi,hj,ite_true,ite_false,and_true,and_false,
      mul_zero,zero_mul,zero_div,sub_zero,one_mul,zero_add,add_zero]
  all_goals field_simp
  all_goals ring

def clear (b : Fin N) (W : Bank N) : Bank N :=
  fun i j ↦ if i=b ∨ j=b then 0 else W i j

/-- Singleton coholding's limit retains the complement bank and pays
the nonzero self equilibrium. Sending the singleton activity to zero is
a second limit, not a row-reset operation. -/
theorem holdLimit_singleton (b : Fin N) {a : ℝ} (ha : 0 < a) (W : Bank N) :
    holdLimit (level {b} a) W=fun i j ↦
      if i=b then if j=b then (9/10)*a/((9/10)+(1-9/10)*a) else 0
      else if j=b then 0 else W i j := by
  funext i j
  unfold holdLimit
  rw [level_square_sum]
  have he : (∑ l,level {b} a l*W i l)=a*W i b := by
    simp [level]
  rw [he]
  by_cases hi : i=b <;> by_cases hj : j=b <;>
    simp [level,hi,hj,ha.ne'] <;> field_simp <;> ring

theorem attainable_clear {W : Bank N} (hW : W ∈ attainable) (b : Fin N) :
    clear b W ∈ attainable := by
  let a : ℕ → ℝ := fun n ↦ 1/((n : ℝ)+1)
  have ha : ∀ n,a n ∈ Ioc 0 1 := by
    intro n
    exact ⟨by dsimp only [a]; positivity,by dsimp only [a]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  have hlim : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hθ : Tendsto (fun n ↦ (9/10)*a n/((9/10)+(1-9/10)*a n)) atTop (𝓝 0) := by
    have hd := ((tendsto_const_nhds (x := (9/10 : ℝ))).mul hlim).div
      ((tendsto_const_nhds (x := (9/10 : ℝ))).add
        ((tendsto_const_nhds (x := (1-9/10 : ℝ))).mul hlim))
      (by norm_num)
    convert hd using 1
    norm_num
  have hbank : Tendsto (fun n ↦ holdLimit (level {b} (a n)) W) atTop (𝓝 (clear b W)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    simp only [holdLimit_singleton b (ha _).1,clear]
    by_cases hi : i=b <;> by_cases hj : j=b <;> simp only [hi,hj,ite_true,ite_false,
      or_true,or_false]
    all_goals first | exact hθ | exact tendsto_const_nhds
  exact isClosed_closure.mem_of_tendsto hbank (Eventually.of_forall fun n ↦
    attainable_holdLimit hW _ (level_bounded _ ⟨(ha n).1.le,(ha n).2⟩)
      (level_effective _ (Finset.singleton_nonempty _) (ha n).1))

end
end MindFormal.A595Carried.CT1
