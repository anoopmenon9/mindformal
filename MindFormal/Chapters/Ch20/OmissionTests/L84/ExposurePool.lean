import MindFormal.Chapters.Ch20.OmissionTests.L84.ExposureRows

set_option linter.style.header false

/-! Full one-pool algebra for a strong known-question exposure. In
particular the predicted answer is suppressed by the same pool as the cue. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set
open scoped BigOperators

def exposureScale (g a : ℝ) : ℝ := (a + g) / (1 - a - g)

def exposureLoads (g a σ w : ℝ) (i : Fin 6) : ℝ :=
  if i = 0 then w * a else if i = 2 then exposureScale g a * (σ + w * a) else 0

theorem exposureLoads_nonneg {g a σ w : ℝ}
    (hg : 0 ≤ g) (ha : 0 ≤ a) (hσ : 0 < σ) (hw : 0 ≤ w)
    (hmass : a + g < 1) (i : Fin 6) : 0 ≤ exposureLoads g a σ w i := by
  have hd : 0 < 1 - a - g := by linarith
  unfold exposureLoads exposureScale
  split_ifs <;> positivity

theorem exposure_pool {g a σ w : ℝ} (hmass : a + g < 1) :
    pool σ (exposureLoads g a σ w) = (σ + w * a) / (1 - a - g) := by
  norm_num [pool, exposureLoads, Fin.sum_univ_succ]
  unfold exposureScale
  have hd : 1 - a - g ≠ 0 := ne_of_gt (by linarith)
  field_simp
  ring

theorem exposure_cue_target {g a σ w : ℝ}
    (ha : 0 ≤ a) (hσ : 0 < σ) (hw : 0 ≤ w) (hmass : a + g < 1) :
    normalizedTarget σ g (exposureLoads g a σ w) 2 = a := by
  have hload : 0 < σ + w * a := add_pos_of_pos_of_nonneg hσ (mul_nonneg hw ha)
  have hd : 1 - a - g ≠ 0 := ne_of_gt (by linarith)
  rw [normalizedTarget, exposure_pool hmass]
  norm_num only [exposureLoads, reduceIte, Fin.reduceEq]
  have he : exposureScale g a * (σ + w * a) / ((σ + w * a) / (1 - a - g)) = a + g := by
    unfold exposureScale
    field_simp
  rw [he, add_sub_cancel_right, max_eq_left ha]

/-- The answer's transformed input is positive, yet its complete share
is below the floor. This is omission rather than zero prediction. -/
theorem exposure_answer_target {g a σ w : ℝ}
    (hg : 0 ≤ g) (ha : 0 ≤ a) (hσ : 0 < σ) (hw : 0 ≤ w)
    (hmass : a + g < 1) (hstrong : 1 ≤ a + 2 * g) :
    normalizedTarget σ g (exposureLoads g a σ w) 0 = 0 := by
  have hd : 0 < 1 - a - g := by linarith
  have hP : 0 < (σ + w * a) / (1 - a - g) :=
    div_pos (add_pos_of_pos_of_nonneg hσ (mul_nonneg hw ha)) hd
  have hshare : w * a / ((σ + w * a) / (1 - a - g)) ≤ g := by
    rw [div_le_iff₀ hP]
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hd).mpr
    have hgap : 1 - a - g ≤ g := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hgap (mul_nonneg hw ha), mul_nonneg hg hσ.le]
  rw [normalizedTarget, exposure_pool hmass]
  norm_num only [exposureLoads, reduceIte, Fin.reduceEq]
  exact max_eq_right (sub_nonpos.mpr hshare)

theorem exposure_other_target {g a σ w : ℝ} (hg : 0 ≤ g)
    (i : Fin 6) (hi0 : i ≠ 0) (hi2 : i ≠ 2) :
    normalizedTarget σ g (exposureLoads g a σ w) i = 0 := by
  simp [normalizedTarget, exposureLoads, hi0, hi2, hg]

/-- The actual finite state includes the unused route, the cue's own
learned feedback, all six activities and every value and trace coordinate. -/
def exposureState (a w W v : ℝ) : MindState (Fin 6) 1 Unit Unit :=
  Sum.elim
    (fun ij ↦ if ij = (0, 2) then w else if ij = (1, 3) then v
      else if ij = (2, 2) then W else 0)
    (Sum.elim (fun i ↦ if i = 2 then a else 0)
      (Sum.elim (fun _ ↦ 0) (fun il ↦ if il.1 = 2 then a else 0)))

theorem exposureState_physical {a : ℝ} (ha : 0 ≤ a) (w W v : ℝ) :
    PhysicalMindState (exposureState a w W v) := by
  constructor
  · intro i
    simp only [mindActivity, exposureState, Sum.elim_inr, Sum.elim_inl]
    split_ifs <;> positivity
  · intro i l
    simp only [mindTrace, exposureState, Sum.elim_inr]
    split_ifs <;> positivity

theorem exposureState_prediction (a w W v : ℝ) (i : Fin 6) :
    (∑ j, mindRelation (exposureState a w W v) i j *
      mindActivity (exposureState a w W v) j) =
      if i = 0 then w * a else if i = 2 then W * a else 0 := by
  fin_cases i <;> norm_num [mindRelation, mindActivity, exposureState, Fin.sum_univ_succ]

def exposureInput (g a σ residue w W : ℝ) (i : Fin 6) : ℝ :=
  if i = 2 then exposureScale g a * (σ + w * a) - W * a - residue * a else 0

/-- The cue input required to maintain its activity is a known
time-dependent presentation; it never supplies an answer or a primary return. -/
theorem exposureInput_answers (g a σ residue w W : ℝ) :
    exposureInput g a σ residue w W 0 = 0 ∧
    exposureInput g a σ residue w W 1 = 0 ∧
    exposureInput g a σ residue w W 5 = 0 := by
  norm_num [exposureInput]

theorem exposureInput_nonneg {g a σ residue w W : ℝ}
    (hbudget : W * a + residue * a ≤ exposureScale g a * (σ + w * a)) :
    0 ≤ exposureInput g a σ residue w W := by
  intro i
  change 0 ≤ exposureInput g a σ residue w W i
  unfold exposureInput
  split_ifs <;> linarith

/-- Primitive drive and residue contracts give every raw and transformed
input, including the answer's nonzero prediction. -/
theorem exposure_assembledInputs (d : MindDriftData (Fin 6) 1 Unit Unit)
    {g a σ residue w W v : ℝ}
    (htransform : ∀ z, d.transform.ψ z = max z 0)
    (hdrive : ∀ i, d.drive (exposureInput g a σ residue w W i) 0 0 =
      exposureInput g a σ residue w W i)
    (hresidue : ∀ i, d.residue (fun _ ↦ if i = (2 : Fin 6) then a else 0) =
      if i = 2 then residue * a else 0)
    (hg : 0 ≤ g) (ha : 0 ≤ a) (hσ : 0 < σ) (hw : 0 ≤ w)
    (hmass : a + g < 1) :
    assembledInputs d (exposureInput g a σ residue w W) 0 (exposureState a w W v) =
      exposureLoads g a σ w := by
  funext i
  have hp := exposureState_prediction a w W v i
  have hn := exposureLoads_nonneg hg ha hσ hw hmass i
  change d.transform.ψ
    (d.drive (exposureInput g a σ residue w W i) 0 0 +
      d.residue (fun _ ↦ if i = 2 then a else 0) +
        ∑ j, mindRelation (exposureState a w W v) i j *
          mindActivity (exposureState a w W v) j) = _
  rw [hdrive, hresidue, hp, htransform]
  have hraw : exposureInput g a σ residue w W i +
      (if i = 2 then residue * a else 0) +
        (if i = 0 then w * a else if i = 2 then W * a else 0) =
      exposureLoads g a σ w i := by
    fin_cases i <;> norm_num [exposureInput, exposureLoads]
  rw [hraw, max_eq_left hn]

end
end MindFormal.OmissionTests.L84
