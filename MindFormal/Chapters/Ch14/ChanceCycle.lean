import MindFormal.Chapters.Ch13.HeldRace
import MindFormal.Equations.FiniteRaceTransfer
set_option linter.style.header false

namespace MindFormal.ChanceCycle
noncomputable section
open Set

/-- PC1.4's explicit held contrast equilibrium, including the zero branch. -/
def contrastEquilibrium (pool₀ cutoff coupling support : ℝ) : ℝ :=
  if support ≤ cutoff * pool₀ then 0 else
    (-(pool₀ + cutoff * coupling) +
      Real.sqrt ((pool₀ - cutoff * coupling)^2 + 4 * coupling * support)) /
        (2 * coupling)

/-- The two complete-pool response targets in the explicit reference.
The first port is the higher prize, the second the larger sector. Relations,
values, focus contributions and feature supports are static reference data. -/
def responseTargets (baseline prize coupling cutoff total high low contrast : ℝ) : Fin 2 → ℝ :=
  ![max ((baseline + prize * high) / total - cutoff) 0,
    max ((baseline + prize * low + coupling * contrast) / total - cutoff) 0]

/-- AC, CE and AE use the same prize and chance routes. -/
def queryTargets (baseline prize coupling cutoff : ℝ) (total contrast : Fin 3 → ℝ)
    (q : Fin 3) : Fin 2 → ℝ :=
  responseTargets baseline prize coupling cutoff (total q)
    (![5, 9 / 2, 5] q) (![9 / 2, 4, 4] q) (contrast q)

/-- PC1.5 retains the full common pool and both positive branches. -/
theorem target_difference (baseline prize coupling cutoff total high low contrast : ℝ)
    (hpool : 0 < total)
    (hhigh : 0 < (baseline + prize * high) / total - cutoff)
    (hlow : 0 < (baseline + prize * low + coupling * contrast) / total - cutoff) :
    responseTargets baseline prize coupling cutoff total high low contrast 0 -
      responseTargets baseline prize coupling cutoff total high low contrast 1 =
        (prize * (high - low) - coupling * contrast) / total := by
  simp only [responseTargets, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, max_eq_left hhigh.le, max_eq_left hlow.le]
  field_simp
  ring

/-- PC1.4's strict-cycle inequalities are equivalent to the three
strict response-target advantages. Pools retain all background support.
The contrast arguments may in particular be contrastEquilibrium at each
pair's complete pool₀; no actual noisy state is held fixed here. -/
theorem reference_iff (baseline prize coupling cutoff : ℝ)
    (total contrast : Fin 3 → ℝ) (hcoupling : 0 < coupling)
    (hpool : ∀ q, 0 < total q)
    (hpositive : ∀ q i, 0 < responseTargets baseline prize coupling cutoff
      (total q) (![5, 9 / 2, 5] q) (![9 / 2, 4, 4] q) (contrast q) i) :
    (responseTargets baseline prize coupling cutoff (total 0) 5 (9 / 2) (contrast 0) 1 <
        responseTargets baseline prize coupling cutoff (total 0) 5 (9 / 2) (contrast 0) 0 ∧
      responseTargets baseline prize coupling cutoff (total 1) (9 / 2) 4 (contrast 1) 1 <
        responseTargets baseline prize coupling cutoff (total 1) (9 / 2) 4 (contrast 1) 0 ∧
      responseTargets baseline prize coupling cutoff (total 2) 5 4 (contrast 2) 0 <
        responseTargets baseline prize coupling cutoff (total 2) 5 4 (contrast 2) 1) ↔
      max (2 * contrast 0) (2 * contrast 1) < prize / coupling ∧
        prize / coupling < contrast 2 := by
  have posraw (q : Fin 3) (i : Fin 2) :
      0 < (![ (baseline + prize * (![5, 9 / 2, 5] q)) / total q - cutoff,
        (baseline + prize * (![9 / 2, 4, 4] q) + coupling * contrast q) /
          total q - cutoff] : Fin 2 → ℝ) i := by
    have h := hpositive q i
    fin_cases i <;> simpa [responseTargets, lt_max_iff] using h
  have hd (q : Fin 3) := target_difference baseline prize coupling cutoff
    (total q) (![5, 9 / 2, 5] q) (![9 / 2, 4, 4] q) (contrast q) (hpool q)
      (by simpa using posraw q 0) (by simpa using posraw q 1)
  have h0 := hd 0
  have h1 := hd 1
  have h2 := hd 2
  norm_num [Matrix.cons_val] at h0 h1 h2
  rw [max_lt_iff, lt_div_iff₀ hcoupling, lt_div_iff₀ hcoupling,
    div_lt_iff₀ hcoupling]
  have hp0 := hpool 0
  have hp1 := hpool 1
  have hp2 := hpool 2
  constructor
  · rintro ⟨ha,hb,hc⟩
    have a : 0 < (prize * (1/2) - coupling * contrast 0) :=
      (div_pos_iff_of_pos_right hp0).mp (by rw [← h0]; linarith)
    have b : 0 < (prize * (1/2) - coupling * contrast 1) :=
      (div_pos_iff_of_pos_right hp1).mp (by rw [← h1]; linarith)
    have cc : (prize - coupling * contrast 2) / total 2 < 0 := by
      rw [← h2]; linarith
    have c := (div_lt_iff₀ hp2).mp cc
    exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith⟩
  · rintro ⟨⟨ha,hb⟩,hc⟩
    have a : 0 < (prize * (1/2) - coupling * contrast 0) /
        total 0 := div_pos (by nlinarith) hp0
    have b : 0 < (prize * (1/2) - coupling * contrast 1) /
        total 1 := div_pos (by nlinarith) hp1
    have c : (prize - coupling * contrast 2) / total 2 < 0 :=
      div_neg_of_neg_of_pos (by nlinarith) hp2
    rw [← h0] at a
    rw [← h1] at b
    rw [← h2] at c
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The strict reference branch of the existing equal-start race test.
Nonzero target gaps exclude priority-only wins. Equal positive requirements
and the actual deadline test are retained explicitly. -/
theorem equal_requirement_first_iff {N : ℕ} (target : Fin N → ℝ)
    (w : Fin N) {need ν H : ℝ} (hneed : 0 < need) (hν : 0 < ν)
    (hH : 0 ≤ H) (hT : ∀ j, 0 < target j)
    (hseparated : ∀ j, j ≠ w → target j ≠ target w)
    (hdeadline : need ≤ referenceActivity ν (target w) 0 H) :
    (∃ t ≤ H, FirstAt (fun j ↦ referenceActivity ν (target j) 0)
      (fun _ ↦ need) t w) ↔ ∀ j, j ≠ w → target j < target w := by
  rw [Choice.held_first_iff target (fun _ ↦ need) hν hH (fun _ ↦ hneed) w]
  constructor
  · rintro ⟨_,hp⟩ j hj
    have h := (hp j (hT j)).1
    exact lt_of_le_of_ne (by nlinarith) (hseparated j hj)
  · intro h
    refine ⟨hdeadline, fun j _ ↦ ?_⟩
    by_cases hj : j = w
    · subst j
      exact ⟨le_rfl, fun _ ↦ le_rfl⟩
    · have hs := h j hj
      have hm : need * target j < need * target w := mul_lt_mul_of_pos_left hs hneed
      exact ⟨hm.le, fun he ↦ False.elim (hm.ne he)⟩

/-- PC1.4's exact first-choice equivalence on its strict reference branch.
The source's tie boundary is explicit: equal response targets use priority
instead, and are excluded by hseparated. Starts are zero by definition,
requirements are equal positive need, and each deadline is actually tested. -/
theorem first_choices_iff (baseline prize coupling cutoff : ℝ)
    (total contrast deadline : Fin 3 → ℝ) {need ν : ℝ}
    (hcoupling : 0 < coupling) (hpool : ∀ q, 0 < total q)
    (hpositive : ∀ q i, 0 < queryTargets baseline prize coupling cutoff total contrast q i)
    (hneed : 0 < need) (hν : 0 < ν) (hH : ∀ q, 0 ≤ deadline q)
    (hseparated : ∀ q, queryTargets baseline prize coupling cutoff total contrast q 0 ≠
      queryTargets baseline prize coupling cutoff total contrast q 1)
    (hdeadline : ∀ q, need ≤ referenceActivity ν
      (queryTargets baseline prize coupling cutoff total contrast q (![0, 0, 1] q))
      0 (deadline q)) :
    (∀ q, ∃ t ≤ deadline q, FirstAt
      (fun j ↦ referenceActivity ν
        (queryTargets baseline prize coupling cutoff total contrast q j) 0)
      (fun _ ↦ need) t (![0, 0, 1] q)) ↔
      max (2 * contrast 0) (2 * contrast 1) < prize / coupling ∧
        prize / coupling < contrast 2 := by
  have hs (q : Fin 3) (j : Fin 2) (hj : j ≠ (![0, 0, 1] : Fin 3 → Fin 2) q) :
      queryTargets baseline prize coupling cutoff total contrast q j ≠
        queryTargets baseline prize coupling cutoff total contrast q (![0, 0, 1] q) := by
    have h := hseparated q
    fin_cases q <;> fin_cases j <;> simp_all [eq_comm]
  calc
    _ ↔ ∀ q, ∀ j, j ≠ (![0, 0, 1] : Fin 3 → Fin 2) q →
        queryTargets baseline prize coupling cutoff total contrast q j <
          queryTargets baseline prize coupling cutoff total contrast q (![0, 0, 1] q) :=
      forall_congr' fun q ↦ equal_requirement_first_iff _ _ hneed hν (hH q)
        (hpositive q) (hs q) (hdeadline q)
    _ ↔ _ := by
      have h := reference_iff baseline prize coupling cutoff total contrast
        hcoupling hpool hpositive
      simpa [Fin.forall_fin_succ,queryTargets] using h
end
end MindFormal.ChanceCycle
