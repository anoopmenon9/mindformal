import MindFormal.Example.A640Arithmetic.HistoryPool

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Arithmetic.History
noncomputable section
open Set MeasureTheory TaskPreparations
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem exp_minus_hundred : Real.exp (-100) < rootTiny := by
  have he : (8/3:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8/3) he (100:ℕ)
  have hh : Real.exp 100=Real.exp 1^(100:ℕ) := by rw [← Real.exp_nat_mul];norm_num
  rw [← hh] at hp
  rw [Real.exp_neg]
  rw [inv_eq_one_div]
  apply (div_lt_iff₀ (Real.exp_pos 100)).mpr
  have hm := mul_le_mul_of_nonneg_left hp rootTiny_pos.le
  norm_num [rootTiny] at hm ⊢
  linarith

theorem preparation_activity_bounds (i : Fin 8) : preparationActivity i∈Icc (0:ℝ) (22/25) := by
  fin_cases i <;> norm_num [preparationActivity]

namespace Corridor
variable {G : PhysicalGlobalData 8 2 Unit Unit} {taught : Bool} (C : Corridor G taught)
include C

theorem preparation_path {t : ℝ} (ht : t∈Icc (1:ℝ) 101) (i : Fin 8) :
    |mindActivity (G.state t) i-preparationActivity i| ≤
      (1001/1000)*Real.exp (-(t-1))+10000*rootTiny+4*tiny := by
  let level := preparationActivity i
  let error := 10000*rootTiny
  have hlo : 0 ≤ max (level-error) 0 := le_max_right _ _
  have hl : 0 ≤ level := (preparation_activity_bounds i).1
  have hl1 : level ≤ 1001/1000 := by linarith [(preparation_activity_bounds i).2]
  have herr : 0 ≤ error := by norm_num [error,rootTiny]
  have hlo1 : max (level-error) 0 ≤ level := max_le (by linarith) hl
  have hh := G.activity_from_bounds i (a:=1) (t:=t) (lo:=max (level-error) 0)
    (hi:=level+error) (b:=2*tiny) (by norm_num) ht.1 hlo (by positivity)
    (by linarith) (by norm_num [tiny]) (fun r hr ↦ by
      have he := abs_le.mp (C.preparation_target ⟨hr.1,hr.2.trans ht.2⟩ i)
      exact ⟨max_le (by linarith) (G.target_bounds i r).1,by linarith⟩)
    (fun r hr ↦ (abs_sub _ _).trans (by
      linarith [C.noise r ⟨by linarith [hr.1],by linarith [hr.2,ht.2]⟩ (.inr (.inl i)),
        C.noise 1 (by norm_num) (.inr (.inl i))]))
  rw [C.data,nu] at hh
  dsimp only [referenceActivity] at hh
  norm_num only [neg_mul,one_mul] at hh
  have hx := C.activity 1 (by norm_num) i
  have he : 0 ≤ Real.exp (-(t-1)) := (Real.exp_pos _).le
  have hm0 : (level-max (level-error) 0) ≤ error := by linarith [le_max_left (level-error) 0]
  have hm1 := mul_le_mul_of_nonneg_right
    (show max (level-error) 0-mindActivity (G.state 1) i ≤ 1001/1000 by linarith [hx.1]) he
  have hm2 := mul_le_mul_of_nonneg_right
    (show mindActivity (G.state 1) i-(level+error) ≤ 1001/1000 by linarith [hx.2]) he
  apply abs_le.mpr
  constructor <;> dsimp only [level,error] at * <;> nlinarith [hh.1,hh.2]

/-- The query begins with the actually reached activities, signed values,
traces and relations. In particular z is .88, not a reset to the old .2. -/
theorem entering_activity (i : Fin 8) :
    |mindActivity (G.state 101) i-preparationActivity i| < 20000*rootTiny := by
  have hh := C.preparation_path (t:=101) (by norm_num) i
  norm_num only [show (101:ℝ)-1=100 by norm_num] at hh
  have he := mul_lt_mul_of_pos_left exp_minus_hundred (by norm_num : (0:ℝ)<1001/1000)
  have hs : (1001/1000)*rootTiny+10000*rootTiny+4*tiny < 20000*rootTiny := by
    norm_num [rootTiny,tiny]
  linarith

theorem prepared_outputs {t : ℝ} (ht : t∈Icc (20:ℝ) 101) (i : Fin 8) (hi : i=3 ∨ i=4) :
    G.reads.scores false (G.realPath t) i < 1/1000 := by
  have hx := C.preparation_path ⟨by linarith [ht.1],ht.2⟩ i
  have hlevel : preparationActivity i=0 := by rcases hi with rfl | rfl <;> norm_num [preparationActivity]
  rw [hlevel,sub_zero,abs_of_nonneg (C.activity t ⟨by linarith [ht.1],by linarith [ht.2]⟩ i).1] at hx
  have he : Real.exp (-(t-1)) ≤ 1/(2:ℝ)^(19:ℕ) := by
    have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) Real.exp_one_gt_two.le (19:ℕ)
    have hh : Real.exp 19=Real.exp 1^(19:ℕ) := by rw [← Real.exp_nat_mul];norm_num
    rw [← hh] at hp
    calc
      _ ≤ Real.exp (-19) := Real.exp_le_exp.mpr (by linarith [ht.1])
      _ = (Real.exp 19)⁻¹ := Real.exp_neg 19
      _ ≤ _ := by simpa only [one_div] using
          (inv_le_inv₀ (Real.exp_pos 19) (by norm_num : (0:ℝ)<2^(19:ℕ))).mpr hp
  have hs : G.reads.scores false (G.realPath t) i=
      mindActivity (G.state t) i+mindValue (G.state t) i 0 ()-mindValue (G.state t) i 1 () := by
    rw [C.reads]
    exact table_output links 0 activities checkingTrace tinyQ (2*tinyQ) (4/25) 20
      (fun i ↦ i==3 || i==4) source_admissible (G.realPath t) i
  rw [hs]
  have h0 := abs_le.mp (C.value_coordinate (t:=t) ⟨by linarith [ht.1],by linarith [ht.2]⟩ i 0).le
  have h1 := abs_le.mp (C.value_coordinate (t:=t) ⟨by linarith [ht.1],by linarith [ht.2]⟩ i 1).le
  have hm := mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤1001/1000)
  norm_num [rootTiny,tiny] at hx h0 h1 hm ⊢
  linarith

end Corridor
end
end MindFormal.A640Arithmetic.History
