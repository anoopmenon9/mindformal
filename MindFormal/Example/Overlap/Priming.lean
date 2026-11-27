import MindFormal.Example.Overlap.Calendar
import MindFormal.Tools.ReflectedLinear.Trace
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! 05.10 §6.1: the large sender prime suppresses every rival in the
single global pool, uniformly over all permitted native histories/values. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem raw_bounds {u q : Fin 18 → ℝ} {z : State} (hz : teachingBox z)
    (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) (i : Fin 18) :
    u i-n*K ≤ raw u q z i ∧ raw u q z i ≤ u i+3*a+n*K := by
  have hd := drive_bounds (u := u i) (hq i) (mindValue z i)
  have hp := abs_le.mp (prediction_bound hz i)
  have hr := hz.1.2 i ()
  have hr' := hz.2.2.1 i
  have ha := a_pos
  dsimp [raw]
  constructor <;> nlinarith [hp.1,hp.2,hd.1,hd.2]

theorem prime_budgets : 0 < U0-n*K ∧ p-d0/4 > 0 ∧
    R0 ≤ gate*(1+U0-n*K) ∧
    1+n*R0 ≤ (d0/4)*(1+U0-n*K) := by
  have hg := gamma_bounds.2.1
  have hd := d0_pos
  have ha := small_constants.2.1
  have hd' : d0 < 1 := by linarith
  have hu : 0 < U0-n*K := by
    have hh : 0 < 4*(1+n*R0)/(gate*d0) := by dsimp [n,K,R0,gate]; positivity
    dsimp [U0]; linarith
  have hi : (U0-n*K)*d0 = 4*(1+n*R0)/gate := by
    dsimp [U0]
    field_simp [d0_pos.ne',show gate ≠ 0 by norm_num [gate]]
    ring
  have hh := mul_nonneg hu.le (sub_nonneg.mpr hd'.le)
  norm_num [n,K,R0,gate,p] at *
  refine ⟨hu,?_,?_,?_⟩ <;> nlinarith

def fullTarget (u q : Fin 18 → ℝ) (z : State) (i : Fin 18) : ℝ :=
  normalizedTarget 1 gate (fun k ↦ max (raw u q z k) 0) i

theorem target_identification (e : ℝ) (u q : Fin 18 → ℝ) (z : State) (i : Fin 18) :
    normalizedTarget (mind e).drift.activity.σ (mind e).drift.activity.g
      (assembledInputs (mind e).drift u q z) i = fullTarget u q z i := by
  have hI : assembledInputs (mind e).drift u q z = fun k ↦ max (raw u q z k) 0 :=
    funext (complete_input e u q z)
  rw [hI]
  unfold fullTarget
  congr 1 <;> norm_num [mind,RationalMind.toInstance,EquationInstance.drift,base,
    CoholdingExample.rationalData,gate]

/-- Exact zero rival targets and the source sender interval, derived from
the large prescribed sensory input. All eighteen inputs enter one pool. -/
theorem prime_targets {q : Fin 18 → ℝ} {z : State} (hz : teachingBox z)
    (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) (j : Fin 18) :
    (∀ i, i ≠ j → fullTarget (singleInput j U0) q z i = 0) ∧
    p-d0/4 ≤ fullTarget (singleInput j U0) q z j ∧
    fullTarget (singleInput j U0) q z j ≤ p := by
  let J : Fin 18 → ℝ := fun i ↦ max (raw (singleInput j U0) q z i) 0
  let P := pool 1 J
  have hJ (i : Fin 18) : 0 ≤ J i := le_max_right _ _
  have hP : 0 < P := pool_pos 1 J (by norm_num) hJ
  have hj : U0-n*K ≤ J j := by
    have hh := (raw_bounds (u := singleInput j U0) hz hq j).1
    simpa only [singleInput,ite_true] using hh.trans (le_max_left _ _)
  have hother (i : Fin 18) (hij : i ≠ j) : J i ≤ R0 := by
    have hh := (raw_bounds (u := singleInput j U0) hz hq i).2
    simp only [singleInput,ite_eq_right hij,zero_add] at hh
    have ha := small_constants.1
    apply max_le (hh.trans ?_) (by norm_num [R0,n,K])
    dsimp [R0]
    linarith
  have hpool : 1+U0-n*K ≤ P := by
    have hh : J j ≤ ∑ i, J i := Finset.single_le_sum (fun i _ ↦ hJ i) (Finset.mem_univ j)
    change _ ≤ 1+∑ i, J i
    linarith
  have hsum : P-J j ≤ 1+n*R0 := by
    have he := Finset.add_sum_erase Finset.univ J (Finset.mem_univ j)
    have hh : (∑ i ∈ (Finset.univ : Finset (Fin 18)).erase j, J i) ≤ 17*R0 := by
      calc
        _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin 18)).erase j, R0 :=
          Finset.sum_le_sum fun i hi ↦ hother i (Finset.ne_of_mem_erase hi)
        _ = _ := by simp
    change (1+∑ i, J i)-J j ≤ _
    dsimp [n]
    have hr : 0 ≤ R0 := by norm_num [R0,n,K]
    linarith
  have hb := prime_budgets
  refine ⟨?_,?_,?_⟩
  · intro i hij
    change max (J i/P-gate) 0 = 0
    apply max_eq_right
    have hh : J i ≤ gate*P := by
      have hg : 0 ≤ gate := by norm_num [gate]
      exact (hother i hij).trans (hb.2.2.1.trans (mul_le_mul_of_nonneg_left hpool hg))
    have hr := (div_le_iff₀ hP).mpr hh
    linarith
  · have hd : 0 ≤ d0/4 := by have := d0_pos; positivity
    have hc : P-J j ≤ (d0/4)*P :=
      hsum.trans (hb.2.2.2.trans (mul_le_mul_of_nonneg_left hpool hd))
    have hr : 1-d0/4 ≤ J j/P := by apply (le_div_iff₀ hP).mpr; nlinarith
    change p-d0/4 ≤ max (J j/P-gate) 0
    calc
      p-d0/4 = (1-d0/4)-gate := by norm_num [p,gate]; ring
      _ ≤ J j/P-gate := sub_le_sub_right hr _
      _ ≤ max (J j/P-gate) 0 := le_max_left _ _
  · have hh := (normalizedTarget_bounds 1 gate J j (by norm_num)
      (by norm_num [gate]) (by norm_num [gate]) hJ).2.le
    change normalizedTarget 1 gate J j ≤ p
    norm_num [p,gate] at hh ⊢
    exact hh

end
end MindFormal.OverlapSource
