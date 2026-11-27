import MindFormal.Example.PageReductions.WrongAct
import MindFormal.Example.PageBankArithmetic
import MindFormal.Run.GroupReplayClocks
set_option linter.style.header false

/-! An arbitrary number of four-atom tellings, followed by a question.
The same fully moving positive-noise mind is used for every count. -/
namespace MindFormal.PageReductions.Acquisition
noncomputable section
open Set MeasureTheory RetainedClock
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def parameters : PageFamily.Parameters 6 where
  activity := ⟨1, 1, 1/10, by norm_num, by norm_num, by norm_num, by norm_num⟩
  a := 1/100
  m := 1/100
  s := 1
  rate := 1
  β := 1/2
  awareness := 1/5
  attention := 1/5
  action := 3/10
  pause := fun _ ↦ 1
  outputs := fun _ ↦ true
  saturated := true
  κ := PageDelivery.roleDelivery
  a_pos := by norm_num
  m_pos := by norm_num
  s_pos := by norm_num
  rate_pos := by norm_num
  β_pos := by norm_num
  β_lt_one := by norm_num
  awareness_nonneg := by norm_num
  attention_nonneg := by norm_num
  action_nonneg := by norm_num
  pause_pos := by intro c; norm_num
  κ_nonnegative := PageDelivery.roleDelivery_nonnegative

/-- The first four contents are f,p,t,q; content 5 is an incorrect answer.
The count changes the finite input calendar, never the primitive mind. -/
def phase (n : ℕ) (t : ℝ) : ℕ := if t < 4*n then ⌊t⌋₊ % 4 else 1

theorem phase_lt (n : ℕ) (t : ℝ) : phase n t < 4 := by
  unfold phase
  split_ifs
  · exact Nat.mod_lt _ (by norm_num)
  · norm_num

theorem phase_measurable (n : ℕ) : Measurable (phase n) :=
  ((measurable_of_countable (fun k : ℕ ↦ k % 4)).comp Nat.measurable_floor).ite
    (measurableSet_lt measurable_id measurable_const) measurable_const

/-- Each telling has exactly the ordered four unit slots, for every n. -/
theorem telling_slot (n j : ℕ) (hj : j < n) (k : Fin 4) (t : ℝ)
    (ht : t ∈ Ico (4 * (j : ℝ) + k.val) (4 * (j : ℝ) + k.val + 1)) : phase n t = k.val := by
  have hkn : k.val < 4 := k.isLt
  have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
  have hcut : t < 4*n := by
    have hjr : (j : ℝ)+1 ≤ n := by exact_mod_cast hj
    have hkr : (k.val : ℝ)+1 ≤ 4 := by exact_mod_cast hkn
    linarith [ht.2]
  have hf : ⌊t⌋₊ = 4*j+k.val := by
    apply (Nat.floor_eq_iff ht0).mpr
    constructor <;> push_cast <;> linarith [ht.1, ht.2]
  simp [phase, hcut, hf, Nat.add_mod, Nat.mod_eq_of_lt k.isLt]

theorem after_tellings (n : ℕ) (t : ℝ) (ht : 4 * n ≤ t) : phase n t = 1 := by
  simp [phase, not_lt.mpr ht]

/-- The return adds a bounded sensed signal according to the strict-past
native record. The telling calendar itself is unchanged by that signal. -/
def select (n : ℕ) (t : ℝ) (h : FiniteActionHistory (Fin 6)) : Fin 12 :=
  ⟨2 * phase n t + nextIndex h % 2, by
    have := phase_lt n t
    have := Nat.mod_lt (nextIndex h) (by omega : 0 < 2)
    omega⟩

def menu (k : Fin 12) (i : Fin 6) : ℝ :=
  (if i.val = k.val / 2 then 2 else 0) +
    (if k.val % 2 = 1 ∧ i = 5 then 1/100 else 0)

theorem menu_nonnegative (k : Fin 12) : 0 ≤ menu k := by
  intro i
  unfold menu
  split_ifs <;> norm_num

theorem select_measurable (n : ℕ) : Measurable (Function.uncurry (select n)) := by
  let f : ℕ × ℕ → Fin 12 := fun p ↦ ⟨(2*p.1+p.2%2)%12, Nat.mod_lt _ (by norm_num)⟩
  have hf : Measurable (fun p : ℝ × FiniteActionHistory (Fin 6) ↦
      f (phase n p.1, nextIndex p.2)) := (measurable_of_countable f).comp
    (((phase_measurable n).comp measurable_fst).prodMk
      (nextIndex_measurable.comp measurable_snd))
  convert hf using 1
  funext p
  apply Fin.ext
  change _ = _ % 12
  exact (Nat.mod_eq_of_lt (select n p.1 p.2).isLt).symm

variable {Ω : Type*} [MeasurableSpace Ω]

def world (G : EquationGround Ω (PageFamily.Coord 6)) (n : ℕ) :=
  PageFamily.world parameters G menu menu_nonnegative (select n) (select_measurable n)

def experiment (G : EquationGround Ω (PageFamily.Coord 6))
    (hG : CompletedEquationGround G) (n : ℕ) :=
  PageFamily.experimentWorld parameters G hG (4*n+1) (world G n)

/-- For every count, the original complete native experiment makes the
incorrect content 5 its first answer with positive probability after all
n tellings. Thus no finite count guarantees acquisition in this class. -/
theorem arbitrary_count_wrong (G : EquationGround Ω (PageFamily.Coord 6))
    (hG : CompletedEquationGround G) (n : ℕ) :
    0 < G.μ {ω | ∃ t ∈ Icc (4*(n:ℝ)) (4*n+1),
      ((((experiment G hG n).supportHistory ω).native (4*n+1) false).search 0).event =
        some (t, 5)} := by
  apply wrong_first_positive parameters G hG (4*n) 1 (world G n) 5 rfl
    (1/100) 4 (by norm_num) (by norm_num) (by norm_num [parameters])
  unfold referenceActivity
  norm_num [parameters]
  have he := PageBank.exp_neg_one_bound
  linarith

/-- The failure quantifier is universal in n, with one fixed admitted mind. -/
theorem no_sure_count (G : EquationGround Ω (PageFamily.Coord 6))
    (hG : CompletedEquationGround G) :
    ¬ ∃ n : ℕ, G.μ {ω | ∃ t ∈ Icc (4*(n:ℝ)) (4*n+1),
      ((((experiment G hG n).supportHistory ω).native (4*n+1) false).search 0).event =
        some (t, 5)} = 0 := by
  rintro ⟨n, hn⟩
  exact (ne_of_gt (arbitrary_count_wrong G hG n)) hn

end
end MindFormal.PageReductions.Acquisition
