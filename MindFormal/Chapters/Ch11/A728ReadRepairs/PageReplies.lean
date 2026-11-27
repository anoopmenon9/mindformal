import MindFormal.Chapters.Ch11.A728ReadRepairs.PageTrack
import MindFormal.Chapters.Ch11.A695LogicPaper.Familiarity
import MindTag
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! 25.6's experiential replies on one admitted interview mind. Four
preparations differ only in the entering life links from the heard item:
familiar `(8, 0)`, opposing `(-8, 0)`, unfamiliar `(0, 0)` and supported
refusal `(4, 16)`. The premise-based reply has no route in the first three;
in the fourth the second reply is the explicit refusal. -/

namespace MindFormal.A728ReadRepairs
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
  CountableScopeRepair A630TwoRaces A695LogicPaper
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The interview's declared answer repertoire, each a complete
answer-and-reason output: reply 0 agrees with its experiential reason;
reply 1 is the premise-based answer with its reason, or in the refusal
interview the explicit refusal; the heard item is not a reply. -/
def pageKind (refusal : Bool) : Fin 3 → Option ReportKind :=
  ![some .experience, some (if refusal then .refusal else .premise), none]

theorem exp_neg_one_bounds : (9 : ℝ) / 25 < Real.exp (-1) ∧ Real.exp (-1) < 37 / 100 := by
  rw [Real.exp_neg]
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_one_gt_d9
  have hp := Real.exp_pos 1
  constructor
  · rw [lt_inv_comm₀ (by norm_num) hp]
    norm_num at h1 ⊢
    linarith
  · rw [inv_lt_comm₀ hp (by norm_num)]
    norm_num at h2 ⊢
    linarith

theorem pageY_bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 9 / 50 ≤ pageY s ∧ pageY s ≤ 1 / 2 := by
  unfold pageY
  have h1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
  have h2 : Real.exp (-1) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith [hs.2])
  have h3 := exp_neg_one_bounds.1
  constructor <;> linarith

theorem pageRef_nonneg_links {w₀ w₁ s : ℝ} (h₀ : 0 ≤ w₀) (h₁ : 0 ≤ w₁) (hy : 0 ≤ pageY s) :
    pageRef w₀ w₁ s = ![w₀ * pageY s, w₁ * pageY s, 0] := by
  funext j
  fin_cases j <;> simp [pageRef, max_eq_left (mul_nonneg h₀ hy), max_eq_left (mul_nonneg h₁ hy)]

theorem target_three (a b : ℝ) :
    normalizedTarget 1 (1 / 10) ![a, b, 0] 0 = max (a / (1 + a + b) - 1 / 10) 0 ∧
      normalizedTarget 1 (1 / 10) ![a, b, 0] 1 = max (b / (1 + a + b) - 1 / 10) 0 := by
  simp only [normalizedTarget, pool, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, add_zero]
  constructor <;> ring_nf

/-! ### The four preparations' reference targets -/

theorem familiar_reference {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    pageRef 8 0 s 0 = 8 * pageY s ∧ 49 / 100 ≤ pageRefTarget 8 0 s 0 ∧
      pageRefTarget 8 0 s 1 = 0 := by
  have hy := pageY_bounds hs
  have hy0 : 0 ≤ pageY s := by linarith
  have hr := pageRef_nonneg_links (w₀ := 8) (w₁ := 0) (by norm_num) le_rfl hy0
  refine ⟨by rw [hr]; simp, ?_, ?_⟩
  · unfold pageRefTarget
    rw [hr, (target_three _ _).1]
    apply le_max_of_le_left
    rw [zero_mul, add_zero, le_sub_iff_add_le, le_div_iff₀ (by linarith)]
    nlinarith
  · unfold pageRefTarget
    rw [hr, (target_three _ _).2, zero_mul, zero_div, zero_sub]
    norm_num

theorem opposing_reference {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    pageRef (-8) 0 s 0 = 0 ∧ pageRefTarget (-8) 0 s 0 = 0 ∧ pageRefTarget (-8) 0 s 1 = 0 := by
  have hy := pageY_bounds hs
  have hr : pageRef (-8) 0 s = ![0, 0, 0] := by
    funext j
    fin_cases j <;> simp [pageRef]
    linarith [hy.1]
  refine ⟨by rw [hr]; rfl, ?_, ?_⟩ <;> unfold pageRefTarget <;> rw [hr]
  · rw [(target_three _ _).1]; norm_num
  · rw [(target_three _ _).2]; norm_num

theorem unfamiliar_reference (s : ℝ) :
    pageRef 0 0 s 0 = 0 ∧ pageRefTarget 0 0 s 0 = 0 ∧ pageRefTarget 0 0 s 1 = 0 := by
  have hr : pageRef 0 0 s = ![0, 0, 0] := by
    funext j
    fin_cases j <;> simp [pageRef]
  refine ⟨by rw [hr]; rfl, ?_, ?_⟩ <;> unfold pageRefTarget <;> rw [hr]
  · rw [(target_three _ _).1]; norm_num
  · rw [(target_three _ _).2]; norm_num

theorem refusal_reference {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    pageRefTarget 4 16 s 0 ≤ 9 / 110 ∧ 13 / 25 ≤ pageRefTarget 4 16 s 1 := by
  have hy := pageY_bounds hs
  have hy0 : 0 ≤ pageY s := by linarith
  have hr := pageRef_nonneg_links (w₀ := 4) (w₁ := 16) (by norm_num) (by norm_num) hy0
  constructor
  · unfold pageRefTarget
    rw [hr, (target_three _ _).1]
    apply max_le _ (by norm_num)
    rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
    nlinarith
  · unfold pageRefTarget
    rw [hr, (target_three _ _).2]
    apply le_max_of_le_left
    rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]
    nlinarith

/-- 06.20/PI11.2's pool at the refusal interview's entry: the agreeing
reply, positively supported, clears the bar on its own share but falls
below it once the refusal's charge is in the shared pool. -/
theorem refusal_pool :
    normalizedTarget 1 (1 / 10) ![4 * (1 / 2), 16 * (1 / 2), 0] 0 = 9 / 110 ∧
      normalizedTarget 1 (1 / 10) ![4 * (1 / 2), 0, 0] 0 = 17 / 30 ∧
      (9 / 110 : ℝ) < 1 / 5 ∧ (1 / 5 : ℝ) < 17 / 30 := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩ <;> rw [(target_three _ _).1] <;> norm_num

/-! ### Native answers -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  [ℱ.IsRightContinuous] {B : RaceCoord → ℝ≥0 → Ω → ℝ}
  (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
  {noise : ℝ} (hn : 0 < noise)

/-- The probability that the completed first answer has a kind passing `p`. -/
def pageRead (refusal : Bool) (w₀ w₁ : ℝ) (p : ReportKind → Bool) : Set Ω :=
  {ω | ∃ k r, ω ∈ pageAnswer hB hnull hn w₀ w₁ k ∧ pageKind refusal k = some r ∧ p r = true}

theorem answer_unique {w₀ w₁ : ℝ} {ω : Ω} {k k' : Fin 3}
    (h : ω ∈ pageAnswer hB hnull hn w₀ w₁ k) (h' : ω ∈ pageAnswer hB hnull hn w₀ w₁ k') :
    k = k' := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨t', ht'⟩ := h'
  rw [ht] at ht'
  exact (Prod.mk.inj (Option.some_inj.mp ht')).2

theorem mass_lower {good S : Set Ω} {p : ℝ} (hp : 1 - p ≤ μ.real good) (hS : good ⊆ S) :
    1 - p ≤ μ.real S := hp.trans (measureReal_mono hS)

theorem mass_upper {good S : Set Ω} {p : ℝ} (hm : MeasurableSet good)
    (hp : 1 - p ≤ μ.real good) (hS : ∀ ω ∈ good, ω ∉ S) : μ.real S ≤ p := by
  have hs : S ⊆ goodᶜ := fun ω h hg ↦ hS ω hg h
  have hh := measureReal_mono (μ := μ) hs
  rw [measureReal_compl hm, probReal_univ] at hh
  linarith

theorem small_sum : (49 / 100 - 3 / 20000 : ℝ) * (1 - Real.exp (-1)) - 2 / 1000000 ≥
    1 / 5 + 2 * (raceSmall : ℝ) := by
  have := exp_neg_one_bounds.2
  norm_num [raceSmall]
  nlinarith

theorem small_sum' : (13 / 25 - 3 / 20000 : ℝ) * (1 - Real.exp (-1)) - 2 / 1000000 ≥
    1 / 5 + 2 * (raceSmall : ℝ) := by
  have := exp_neg_one_bounds.2
  norm_num [raceSmall]
  nlinarith

/-- The familiar interview's certified event: the first answer is reply 0. -/
theorem familiar_good : ∃ good : Set Ω, MeasurableSet good ∧ 1 - pagePrice noise ≤ μ.real good ∧
    ∀ ω ∈ good, ω ∈ pageAnswer hB hnull hn 8 0 0 := by
  obtain ⟨good, hm, hp, hg⟩ := page_event hB hnull hn (w₀ := 8) (w₁ := 0)
    (by norm_num [abs_of_pos]) (by norm_num)
  refine ⟨good, hm, hp, fun ω hω ↦ ?_⟩
  obtain ⟨G⟩ := hg ω hω
  have hlow := page_lower G 0 (by decide) (c := 49 / 100)
    (fun s hs ↦ (familiar_reference hs).2.1)
  apply page_winner G 0 (by decide) (le_trans small_sum hlow)
  intro t ht i hi hi2
  have hi1 : i = 1 := by fin_cases i <;> simp_all
  subst hi1
  have hup := page_upper G 1 (by decide) (C := 0)
    (fun s hs ↦ (familiar_reference hs).2.2.le) t ht
  norm_num [raceSmall] at hup ⊢
  linarith

/-- The refusal interview's certified event: the first answer is reply 1. -/
theorem refusal_good : ∃ good : Set Ω, MeasurableSet good ∧ 1 - pagePrice noise ≤ μ.real good ∧
    ∀ ω ∈ good, ω ∈ pageAnswer hB hnull hn 4 16 1 := by
  obtain ⟨good, hm, hp, hg⟩ := page_event hB hnull hn (w₀ := 4) (w₁ := 16)
    (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])
  refine ⟨good, hm, hp, fun ω hω ↦ ?_⟩
  obtain ⟨G⟩ := hg ω hω
  have hlow := page_lower G 1 (by decide) (c := 13 / 25)
    (fun s hs ↦ (refusal_reference hs).2)
  apply page_winner G 1 (by decide) (le_trans small_sum' hlow)
  intro t ht i hi hi2
  have hi0 : i = 0 := by fin_cases i <;> simp_all
  subst hi0
  have hup := page_upper G 0 (by decide) (C := 9 / 110)
    (fun s hs ↦ (refusal_reference hs).1) t ht
  norm_num [raceSmall] at hup ⊢
  linarith

/-- A preparation whose replies both have reference target zero is silent
on its certified event. -/
theorem silent_good {w₀ w₁ : ℝ} (h₀ : |w₀| ≤ 16) (h₁ : |w₁| ≤ 16)
    (hz : ∀ s ∈ Icc (0 : ℝ) 1, pageRefTarget w₀ w₁ s 0 = 0 ∧ pageRefTarget w₀ w₁ s 1 = 0) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - pagePrice noise ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ k, ω ∉ pageAnswer hB hnull hn w₀ w₁ k := by
  obtain ⟨good, hm, hp, hg⟩ := page_event hB hnull hn h₀ h₁
  refine ⟨good, hm, hp, fun ω hω k ↦ ?_⟩
  obtain ⟨G⟩ := hg ω hω
  apply page_silent G
  intro t ht i hi
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, pageRefTarget w₀ w₁ s i ≤ 0 := by
    intro s hs
    fin_cases i
    · exact (hz s hs).1.le
    · exact (hz s hs).2.le
    · exact absurd rfl hi
  have hup := page_upper G i hi (C := 0) hb t ht
  norm_num [raceSmall] at hup ⊢
  linarith

/-- The familiar interview's two reads: agreement with probability at
least `1 - price`, premise-based justification at most `price`. -/
theorem familiar_reads :
    1 - pagePrice noise ≤ μ.real (pageRead hB hnull hn false 8 0 ReportKind.agrees) ∧
      μ.real (pageRead hB hnull hn false 8 0 ReportKind.justified) ≤ pagePrice noise := by
  obtain ⟨good, hm, hp, hw⟩ := familiar_good hB hnull hn
  refine ⟨mass_lower hp fun ω hω ↦ ⟨0, .experience, hw ω hω, rfl, rfl⟩,
    mass_upper hm hp fun ω hω ⟨k, r, hk, hr, hj⟩ ↦ ?_⟩
  have := answer_unique hB hnull hn (hw ω hω) hk
  subst this
  simp only [pageKind, Matrix.cons_val_zero, Option.some_inj] at hr
  subst hr
  simp [ReportKind.justified] at hj

/-- The refusal interview's reads: the refusal with probability at least
`1 - price`; agreement and premise-based justification at most `price`. -/
theorem refusal_reads :
    1 - pagePrice noise ≤ μ.real (pageRead hB hnull hn true 4 16 (fun r ↦ decide (r = .refusal))) ∧
      μ.real (pageRead hB hnull hn true 4 16 ReportKind.agrees) ≤ pagePrice noise ∧
      μ.real (pageRead hB hnull hn true 4 16 ReportKind.justified) ≤ pagePrice noise := by
  obtain ⟨good, hm, hp, hw⟩ := refusal_good hB hnull hn
  have hone (ω) (hω : ω ∈ good) (k : Fin 3) (hk : ω ∈ pageAnswer hB hnull hn 4 16 k) :
      k = 1 := (answer_unique hB hnull hn (hw ω hω) hk).symm
  refine ⟨mass_lower hp fun ω hω ↦ ⟨1, .refusal, hw ω hω, rfl, by decide⟩,
    mass_upper hm hp fun ω hω ⟨k, r, hk, hr, hj⟩ ↦ ?_,
    mass_upper hm hp fun ω hω ⟨k, r, hk, hr, hj⟩ ↦ ?_⟩
  · have := hone ω hω k hk
    subst this
    simp only [pageKind, Matrix.cons_val_one, Matrix.cons_val_zero, ite_true,
      Option.some_inj] at hr
    subst hr
    simp [ReportKind.agrees] at hj
  · have := hone ω hω k hk
    subst this
    simp only [pageKind, Matrix.cons_val_one, Matrix.cons_val_zero, ite_true,
      Option.some_inj] at hr
    subst hr
    simp [ReportKind.justified] at hj

/-- On a silent preparation every read has probability at most `price`. -/
theorem silent_reads {w₀ w₁ : ℝ} (h₀ : |w₀| ≤ 16) (h₁ : |w₁| ≤ 16)
    (hz : ∀ s ∈ Icc (0 : ℝ) 1, pageRefTarget w₀ w₁ s 0 = 0 ∧ pageRefTarget w₀ w₁ s 1 = 0)
    (refusal : Bool) (p : ReportKind → Bool) :
    μ.real (pageRead hB hnull hn refusal w₀ w₁ p) ≤ pagePrice noise := by
  obtain ⟨good, hm, hp, hs⟩ := silent_good hB hnull hn h₀ h₁ hz
  exact mass_upper hm hp fun ω hω ⟨k, _, hk, _⟩ ↦ hs ω hω k hk

theorem opposing_reads (refusal : Bool) (p : ReportKind → Bool) :
    μ.real (pageRead hB hnull hn refusal (-8) 0 p) ≤ pagePrice noise :=
  silent_reads hB hnull hn (by norm_num [abs_of_neg]) (by norm_num)
    (fun s hs ↦ ⟨(opposing_reference hs).2.1, (opposing_reference hs).2.2⟩) refusal p

theorem unfamiliar_reads (refusal : Bool) (p : ReportKind → Bool) :
    μ.real (pageRead hB hnull hn refusal 0 0 p) ≤ pagePrice noise :=
  silent_reads hB hnull hn (by norm_num) (by norm_num)
    (fun s _ ↦ ⟨(unfamiliar_reference s).2.1, (unfamiliar_reference s).2.2⟩) refusal p

/-- The price is `36 e^{-5000}` at the mind's own noise size `10^{-8}`, and
vanishes as the noise shrinks. -/
theorem pagePrice_small : pagePrice (raceSmall : ℝ) = min 1 (36 * Real.exp (-5000)) ∧
    2 * pagePrice (raceSmall : ℝ) < 1 := by
  have he : (-(1 / 1000000 : ℝ) ^ 2 / (2 * (raceSmall : ℝ) ^ 2)) = -5000 := by
    norm_num [raceSmall]
  refine ⟨by rw [pagePrice, he], ?_⟩
  rw [pagePrice, he]
  have h := min_le_right (1 : ℝ) (36 * Real.exp (-5000))
  have he5 := Real.add_one_le_exp (5000 : ℝ)
  have hp := Real.exp_pos (5000 : ℝ)
  have hlt : 36 * Real.exp (-5000) < 1 / 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ hp]
    linarith
  linarith

end
end MindFormal.A728ReadRepairs
