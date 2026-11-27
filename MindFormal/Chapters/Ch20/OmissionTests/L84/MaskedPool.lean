import MindFormal.Chapters.Ch20.OmissionTests.L84.MaskedRows

set_option linter.style.header false

/-! Complete pool and state for the continued branch while the two
worlds receive the same decaying instruction. Only the known cue input
compensates that instruction; no answer or primary return is supplied. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set
open scoped BigOperators

def maskedLoads (g a σ w Q z : ℝ) (i : Fin 6) : ℝ :=
  if i = 0 then w * a else if i = 2 then exposureScale g a * (σ + w * a + Q + z * a)
  else if i = 4 then Q + z * a else 0

theorem maskedLoads_nonneg {g a σ w Q z : ℝ}
    (hg : 0 ≤ g) (ha : 0 ≤ a) (hσ : 0 < σ) (hw : 0 ≤ w)
    (hQ : 0 ≤ Q) (hz : 0 ≤ z) (hmass : a + g < 1) (i : Fin 6) :
    0 ≤ maskedLoads g a σ w Q z i := by
  have hd : 0 < 1-a-g := by linarith
  unfold maskedLoads exposureScale
  split_ifs <;> positivity

theorem masked_pool {g a σ w Q z : ℝ} (hmass : a + g < 1) :
    pool σ (maskedLoads g a σ w Q z) = (σ + w * a + Q + z * a)/(1-a-g) := by
  norm_num [pool,maskedLoads,Fin.sum_univ_succ]
  unfold exposureScale
  have hd : 1-a-g ≠ 0 := ne_of_gt (by linarith)
  field_simp
  ring

theorem masked_cue_target {g a σ w Q z : ℝ}
    (ha : 0 ≤ a) (hσ : 0 < σ) (hw : 0 ≤ w) (hQ : 0 ≤ Q) (hz : 0 ≤ z)
    (hmass : a + g < 1) :
    normalizedTarget σ g (maskedLoads g a σ w Q z) 2 = a := by
  have hb : 0 < σ + w * a + Q + z * a := by positivity
  have hd : 1-a-g ≠ 0 := ne_of_gt (by linarith)
  rw [normalizedTarget,masked_pool hmass]
  norm_num only [maskedLoads,reduceIte,Fin.reduceEq]
  have he : exposureScale g a * (σ + w * a + Q + z * a)/
      ((σ + w * a + Q + z * a)/(1-a-g)) = a + g := by
    unfold exposureScale
    field_simp
  rw [he,add_sub_cancel_right,max_eq_left ha]

/-- Both the predicted answer and the common instruction remain below
the floor under continued cue compensation. Their loads are not deleted. -/
theorem masked_other_target {g a σ w Q z : ℝ}
    (hg : 0 ≤ g) (ha : 0 ≤ a) (hσ : 0 < σ) (hw : 0 ≤ w)
    (hQ : 0 ≤ Q) (hz : 0 ≤ z) (hmass : a + g < 1)
    (hstrong : 1 ≤ a + 2 * g) (i : Fin 6) (hi : i ≠ 2) :
    normalizedTarget σ g (maskedLoads g a σ w Q z) i = 0 := by
  have hd : 0 < 1-a-g := by linarith
  have hb : 0 < σ + w * a + Q + z * a := by positivity
  have hP : 0 < (σ + w * a + Q + z * a)/(1-a-g) := div_pos hb hd
  have hl : maskedLoads g a σ w Q z i ≤ w * a + Q + z * a := by
    unfold maskedLoads
    split_ifs <;> first | contradiction | positivity | nlinarith [mul_nonneg hw ha,mul_nonneg hz ha]
  have hshare : maskedLoads g a σ w Q z i/((σ + w * a + Q + z * a)/(1-a-g)) ≤ g := by
    rw [div_le_iff₀ hP,← mul_div_assoc]
    apply (le_div_iff₀ hd).mpr
    have hgap : 1-a-g ≤ g := by linarith
    have h1 := mul_le_mul_of_nonneg_right hl hd.le
    have h2 := mul_le_mul_of_nonneg_right hgap (show 0 ≤ w * a + Q + z * a by positivity)
    have h3 := mul_nonneg hg hσ.le
    nlinarith
  rw [normalizedTarget,masked_pool hmass]
  exact max_eq_right (sub_nonpos.mpr hshare)

def maskedState (a w W r z : ℝ) : MindState (Fin 6) 1 Unit Unit :=
  Sum.elim
    (fun ij ↦ if ij = (0,2) then w else if ij = (1,3) then r
      else if ij = (2,2) then W else if ij = (4,2) then z else 0)
    (Sum.elim (fun i ↦ if i = 2 then a else 0)
      (Sum.elim (fun _ ↦ 0) (fun il ↦ if il.1 = 2 then a else 0)))

theorem maskedState_physical {a : ℝ} (ha : 0 ≤ a) (w W r z : ℝ) :
    PhysicalMindState (maskedState a w W r z) := by
  constructor
  · intro i
    simp only [mindActivity,maskedState,Sum.elim_inr,Sum.elim_inl]
    split_ifs <;> positivity
  · intro i l
    simp only [mindTrace,maskedState,Sum.elim_inr]
    split_ifs <;> positivity

theorem maskedState_prediction (a w W r z : ℝ) (i : Fin 6) :
    (∑ j, mindRelation (maskedState a w W r z) i j * 
      mindActivity (maskedState a w W r z) j) =
      if i = 0 then w * a else if i = 2 then W * a else if i = 4 then z * a else 0 := by
  fin_cases i <;> norm_num [mindRelation,mindActivity,maskedState,Fin.sum_univ_succ]

def maskedInput (g a σ residue w W Q z : ℝ) (i : Fin 6) : ℝ :=
  if i = 2 then exposureScale g a * (σ + w * a + Q + z * a)-W * a-residue * a
  else if i = 4 then Q else 0

theorem maskedInput_answers (g a σ residue w W Q z : ℝ) :
    maskedInput g a σ residue w W Q z 0 = 0 ∧
    maskedInput g a σ residue w W Q z 1 = 0 ∧
    maskedInput g a σ residue w W Q z 5 = 0 := by
  norm_num [maskedInput]

theorem maskedInput_nonneg {g a σ residue w W Q z : ℝ} (hQ : 0 ≤ Q)
    (hbudget : W * a + residue * a ≤ exposureScale g a * (σ + w * a + Q + z * a)) :
    0 ≤ maskedInput g a σ residue w W Q z := by
  intro i
  change 0 ≤ maskedInput g a σ residue w W Q z i
  unfold maskedInput
  split_ifs <;> linarith

/-- The silent instruction prediction is included in the transformed
inputs. This is evaluated with zero reference focus before focus payment. -/
theorem masked_assembledInputs (d : MindDriftData (Fin 6) 1 Unit Unit)
    {g a σ residue w W r Q z : ℝ}
    (htransform : ∀ q, d.transform.ψ q = max q 0)
    (hdrive : ∀ i, d.drive (maskedInput g a σ residue w W Q z i) 0 0 =
      maskedInput g a σ residue w W Q z i)
    (hresidue : ∀ i, d.residue (fun _ ↦ if i = (2 : Fin 6) then a else 0) =
      if i = 2 then residue * a else 0)
    (hg : 0 ≤ g) (ha : 0 ≤ a) (hσ : 0 < σ) (hw : 0 ≤ w)
    (hQ : 0 ≤ Q) (hz : 0 ≤ z) (hmass : a + g < 1) :
    assembledInputs d (maskedInput g a σ residue w W Q z) 0
      (maskedState a w W r z) = maskedLoads g a σ w Q z := by
  funext i
  have hp := maskedState_prediction a w W r z i
  have hn := maskedLoads_nonneg hg ha hσ hw hQ hz hmass i
  change d.transform.ψ
    (d.drive (maskedInput g a σ residue w W Q z i) 0 0 + 
      d.residue (fun _ ↦ if i = 2 then a else 0) + 
        ∑ j, mindRelation (maskedState a w W r z) i j * 
          mindActivity (maskedState a w W r z) j) = _
  rw [hdrive,hresidue,hp,htransform]
  have hraw : maskedInput g a σ residue w W Q z i + 
      (if i = 2 then residue * a else 0) + 
        (if i = 0 then w * a else if i = 2 then W * a else if i = 4 then z * a else 0) =
      maskedLoads g a σ w Q z i := by
    fin_cases i <;> norm_num [maskedInput,maskedLoads]
  rw [hraw,max_eq_left hn]

end
end MindFormal.OmissionTests.L84
