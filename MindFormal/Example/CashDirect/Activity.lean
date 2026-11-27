import MindFormal.Example.CashDirect.Windows
import MindFormal.Run.ContractCompletion.ReflectedError

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CashDirect
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

theorem exp_quiet {x : ℝ} (hx : 100000 ≤ x) : Real.exp (-x) ≤ 1/1000000000 := by
  have he := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ x) 3
  norm_num [Finset.sum_range_succ] at he
  have h0 : (1000000000:ℝ) ≤ Real.exp x := by nlinarith [sq_nonneg (x-100000)]
  rw [Real.exp_neg]
  simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) h0

variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
  (changed : Bool) (ω : Ω)
local notation "R" => StateExperiment.supportHistory (experiment G hG changed) ω

theorem nu_eq : (R).data.activity.ν = 100000000 := rfl

theorem noise_increment (hω : GoodRun G hG changed ω) {a t : ℝ}
    (ha : a ∈ Icc (0:ℝ) horizon) (ht : t ∈ Icc (0:ℝ) horizon) (i : Content) :
    |(R).driver t.toNNReal (.inr (.inl i))-
      (R).driver a.toNNReal (.inr (.inl i))| ≤ 2*allowance :=
  (abs_sub _ _).trans (by
    have h1 := (hω.2 t ht).2 (.inr (.inl i))
    have h2 := (hω.2 a ha).2 (.inr (.inl i))
    linarith)

theorem quiet_activity (hω : GoodRun G hG changed ω) (j : Fin 2) {t : ℝ}
    (ht : t ∈ Icc (queryStart j.castSucc+queryLength+1/1000) (queryStart j.succ))
    (i : Content) : mindActivity ((R).state t) i ≤ 1/100000000 := by
  let a := queryStart j.castSucc+queryLength
  have ha : 0 ≤ a := add_nonneg (start_nonneg _) (by norm_num [queryLength])
  have hat : a ≤ t := by linarith [ht.1]
  have hH : t ≤ (horizon:ℝ) := by
    have hh := window_horizon j.succ
    have hq : 0 ≤ queryLength := by norm_num [queryLength]
    linarith [ht.2]
  have hax : mindActivity ((R).state a) i ≤ 1 := (hω.2 a ⟨ha,hat.trans hH⟩).1.1 i |>.2
  have hc := ((R).activity_from_bounds i ha hat (lo := 0) (hi := 1/10000000000)
    (by norm_num) (by norm_num) (by norm_num) (b := 2*allowance)
    (by norm_num [allowance])
    (fun s hs ↦ ⟨((R).target_bounds i s).1,
      quiet_target G hG changed ω hω j ⟨hs.1,hs.2.trans ht.2⟩ i⟩)
    (fun s hs ↦ noise_increment G hG changed ω hω ⟨ha,hat.trans hH⟩
      ⟨ha.trans hs.1,hs.2.trans hH⟩ i)).2
  rw [nu_eq] at hc
  have he := exp_quiet (x := 100000000*(t-a)) (by dsimp only [a]; linarith [ht.1])
  dsimp only [referenceActivity] at hc
  rw [show -(100000000:ℝ)*(t-a) = -(100000000*(t-a)) by ring] at hc
  have he0 := (Real.exp_pos (-(100000000*(t-a)))).le
  have hxe : mindActivity ((R).state a) i*Real.exp (-(100000000*(t-a))) ≤
      1*Real.exp (-(100000000*(t-a))) := mul_le_mul_of_nonneg_right hax he0
  norm_num [allowance] at hc
  nlinarith

theorem query_initial (hω : GoodRun G hG changed ω) (j : Fin 3) (i : Content) :
    |mindActivity ((R).state (queryStart j)) i| ≤ 1/100000000 := by
  have hx0 : 0 ≤ mindActivity ((R).state (queryStart j)) i :=
    ((R).realPath (queryStart j)).property.1 i
  rw [abs_of_nonneg hx0]
  fin_cases j
  · change mindActivity ((R).state (queryStart 0)) i ≤ _
    rw [start_zero,run_start,start_arrays.1]
    norm_num
  · change mindActivity ((R).state (queryStart 1)) i ≤ _
    apply quiet_activity G hG changed ω hω 0
    have hg := calendar_gaps
    constructor
    · norm_num [Fin.castSucc,Fin.succ,start_zero,queryLength]
      linarith [hg.1]
    · rfl
  · change mindActivity ((R).state (queryStart 2)) i ≤ _
    apply quiet_activity G hG changed ω hω 1
    have hg := calendar_gaps
    constructor
    · norm_num [Fin.castSucc,Fin.succ,queryLength]
      linarith [hg.2.1]
    · rfl

theorem query_activity (hω : GoodRun G hG changed ω) (j : Fin 3) {t : ℝ}
    (ht : t ∈ Icc (queryStart j) (queryStart j+queryLength)) (i : Fin 2) :
    |mindActivity ((R).state t) (i.castAdd 2)-
      referenceActivity 100000000 (target (frame changed j) i) 0 (t-queryStart j)| ≤
        1/50000000 := by
  have hT : 0 ≤ target (frame changed j) i := by
    cases h : frame changed j <;> fin_cases i <;> norm_num [target]
  have hc := ContractCompletion.reflected_error R (i.castAdd 2) (a := queryStart j)
    (t := t) (c := target (frame changed j) i) (x₀ := 0)
    (d_in := 1/100000000) (d_T := 1/10000000000) (b := 2*allowance)
    (start_nonneg j) ht.1 hT (by norm_num) (by norm_num) (by norm_num [allowance])
    (by simpa only [sub_zero] using query_initial G hG changed ω hω j (i.castAdd 2))
    (fun s hs ↦ query_target G hG changed ω hω j ⟨hs.1,hs.2.trans ht.2⟩ i)
    (fun s hs ↦ noise_increment G hG changed ω hω
      ⟨start_nonneg j,(le_add_of_nonneg_right (by norm_num [queryLength])).trans
        (window_horizon j).le⟩
      ⟨(start_nonneg j).trans hs.1,hs.2.trans (ht.2.trans (window_horizon j).le)⟩ (i.castAdd 2))
  rw [nu_eq] at hc
  exact hc.trans (by norm_num [allowance])

end
end MindFormal.CashDirect
