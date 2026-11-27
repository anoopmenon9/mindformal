import MindFormal.Chapters.Ch20.OmissionTests.L84.QueryWindow

set_option linter.style.header false

/-! Complete query loads, including all six contents, residue, native
focus and every perturbed incoming relation. The ideal bank below is
only an algebraic center for a proved error enclosure. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

def queryRoute (b : Bool) : ℝ := if b then examLink 3 else 10000
def querySelf (b : Bool) : ℝ := if b then maskedSelf 3 else exposureLevel
def querySilent (b : Bool) : ℝ := if b then maskedSilent 3 else 0

def queryIdeal (b : Bool) (x : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  if i = 0 then queryRoute b * x 2 else if i = 1 then 4000 * x 3
  else if i = 2 then 500 + querySelf b * x 2 else if i = 3 then 500
  else if i = 4 then 500 + querySilent b * x 2 else 0

theorem query_coefficients (b : Bool) :
    0 < queryRoute b ∧ queryRoute b ≤ 10000 ∧
    0 ≤ querySelf b ∧ querySelf b ≤ 4 ∧
    0 ≤ querySilent b ∧ querySilent b ≤ 1 / 1000000 := by
  cases b
  · norm_num [queryRoute,querySelf,querySilent,exposureLevel]
  · exact ⟨(exam_link_bounds (by norm_num)).1,(exam_link_bounds (by norm_num)).2,
      (masked_self_bounds (by norm_num)).1,(masked_self_bounds (by norm_num)).2.le,
      (masked_silent_bounds (by norm_num)).1,(masked_silent_bounds (by norm_num)).2.le⟩

theorem query_ideal_exact (b : Bool) (x : Fin 6 → ℝ) (i : Fin 6) :
    omissionQuery i+∑ j, pairedBank b i j * x j = queryIdeal b x i := by
  cases b <;> fin_cases i <;>
    norm_num [omissionQuery,pairedBank,queryIdeal,queryRoute,querySelf,querySilent,
      omissionStart,exposureState,maskedExamState,maskedState,mindRelation,Fin.sum_univ_succ]

theorem query_ideal_nonnegative (b : Bool) (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (i : Fin 6) : 0 ≤ queryIdeal b x i := by
  have hd := query_coefficients b
  have hD := hd.1.le
  have hS := hd.2.2.1
  have hZ := hd.2.2.2.2.1
  have h2 := hx 2
  have h3 := hx 3
  fin_cases i <;> norm_num [queryIdeal]
  all_goals positivity

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (noise : ℝ)

theorem query_load_enclosure (s : MindState (Fin 6) 1 Unit Unit) (b : Bool)
    (hW : ∀ i j, |mindRelation s i j - pairedBank b i j| ≤ 3 / 100)
    (hx : ∀ i, 0 ≤ mindActivity s i ∧ mindActivity s i ≤ 2)
    (hr : ∀ i, 0 ≤ mindTrace s i () ∧ mindTrace s i () ≤ 2)
    (q : Fin 6 → ℝ) (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) (i : Fin 6) :
    queryIdeal b (mindActivity s) i - 1 ≤
      assembledInputs (exposureInstance hν hlam noise).drift omissionQuery q s i ∧
    assembledInputs (exposureInstance hν hlam noise).drift omissionQuery q s i ≤
      queryIdeal b (mindActivity s) i + 2 := by
  have he : |(∑ j, mindRelation s i j * mindActivity s j)-
      ∑ j, pairedBank b i j * mindActivity s j| ≤ 9 / 25 := by
    rw [←Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j : Fin 6, |mindRelation s i j * mindActivity s j-
          pairedBank b i j * mindActivity s j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin 6, (3 / 50 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        rw [←sub_mul,abs_mul,abs_of_nonneg (hx j).1]
        nlinarith [hW i j,(hx j).1,(hx j).2,abs_nonneg (mindRelation s i j - pairedBank b i j)]
      _ = _ := by norm_num
  have hq01 : 0 ≤ q i ∧ q i ≤ 1 := by
    rcases hq i with h | h
    · rw [h]; norm_num
    · simp only [Set.mem_singleton_iff] at h
      rw [h]; norm_num
  have hid := query_ideal_exact b (mindActivity s) i
  have hin := query_ideal_nonnegative b (mindActivity s) (fun j ↦ (hx j).1) i
  rw [omission_inputs]
  constructor
  · have hm := le_max_left (omissionQuery i + q i + (1 / 100000) * mindTrace s i ()+
        ∑ j, mindRelation s i j * mindActivity s j) 0
    linarith [(abs_le.mp he).1,(hr i).1]
  · apply max_le _ (by linarith)
    linarith [(abs_le.mp he).2,(hr i).2]

/-- Both the lower and upper pool bounds include every content. In
particular the common instruction contributes its complete 500 load. -/
theorem query_pool_enclosure (s : MindState (Fin 6) 1 Unit Unit) (b : Bool)
    (hW : ∀ i j, |mindRelation s i j - pairedBank b i j| ≤ 3 / 100)
    (hx : ∀ i, 0 ≤ mindActivity s i ∧ mindActivity s i ≤ 2)
    (hr : ∀ i, 0 ≤ mindTrace s i () ∧ mindTrace s i () ≤ 2)
    (q : Fin 6 → ℝ) (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) :
    let J := assembledInputs (exposureInstance hν hlam noise).drift omissionQuery q s
    1590 + queryRoute b * mindActivity s 2 + 4000 * mindActivity s 3 ≤ pool 100 J ∧
    pool 100 J ≤ 1614 + (queryRoute b + 4) * mindActivity s 2 + 4000 * mindActivity s 3 := by
  intro J
  have he := query_load_enclosure hν hlam noise s b hW hx hr q hq
  have hd := query_coefficients b
  have hlo := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ (he i).1)
  have hhi := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ (he i).2)
  have hs : 0 ≤ querySelf b * mindActivity s 2 := mul_nonneg hd.2.2.1 (hx 2).1
  have hz : 0 ≤ querySilent b * mindActivity s 2 := mul_nonneg hd.2.2.2.2.1 (hx 2).1
  have hs' : querySelf b * mindActivity s 2 ≤ 4 * mindActivity s 2 :=
    mul_le_mul_of_nonneg_right hd.2.2.2.1 (hx 2).1
  have hz' : querySilent b * mindActivity s 2 ≤ 1 := by
    nlinarith [hd.2.2.2.2.2,(hx 2).2]
  norm_num [queryIdeal,Fin.sum_univ_succ] at hlo hhi
  dsimp only [pool]
  change 1590 + _ + _ ≤ 100+∑ i, J i ∧ 100+∑ i, J i ≤ _
  dsimp only [J] at *
  norm_num [Fin.sum_univ_succ] at ⊢
  constructor <;> nlinarith

end
end MindFormal.OmissionTests.L84
