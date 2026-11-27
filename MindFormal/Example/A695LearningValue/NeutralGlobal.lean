import MindFormal.Example.A695LearningValue.NeutralFace

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Neutral
noncomputable section
open Set MeasureTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

theorem late_bound (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    {T : ℝ} (hT : 2 ≤ T)
    (hW : ∀ s ∈ Icc 0 T, ∀ i j, |w eps winner a i j s| ≤ 2) (i j : Fin 2) :
    |w eps winner a i j T| ≤ 19/10 := by
  have h2 := early_bound eps winner a ha (by norm_num : (0:ℝ) ≤ 2) hT hW i j
  have hs (e : ℝ) (he : |e| ≤ 1) : e*w eps winner a i j T ≤ 19/10 := by
    have hc : Continuous (fun s ↦ e*w eps winner a i j s-19/10) := by
      unfold w mindRelation
      apply Continuous.sub _ continuous_const
      apply continuous_const.mul
      simpa only [Function.comp_def] using
        (continuous_apply (.inl (i,j))).comp (R eps winner a).state.continuous
    have hb := barrier_upper (b := 0) hT
      (fun s ↦ e*w eps winner a i j s-19/10) (fun s ↦ e*wd eps winner a i j s)
      (fun _ ↦ 0) (fun _ ↦ 0) hc.continuousOn
      ((wd_integrable eps winner a i j (by norm_num) hT).const_mul e)
      intervalIntegrable_const (by intros; norm_num) (by intros; norm_num)
      (by
        intro s hs
        have hh := congrArg (e* ·) (w_increment eps winner a i j (by linarith [hs.1]) hs.2)
        rw [intervalIntegral.integral_const_mul]
        simp only [sub_zero,add_zero,mul_sub] at *
        linarith)
      (by
        intro s hs hp
        have hs0 : 0 ≤ s := by linarith [hs.1]
        have hw := hW s ⟨hs0,hs.2⟩
        have hh := signed_writer eps winner a ha hs0 he hw i j
        have hx := (mature_activity eps winner a ha hs.1 hs.2 hW i).1
        have hp' : 19/10 ≤ e*w eps winner a i j s := by linarith
        have hprod := mul_le_mul (show (3/50:ℝ) ≤ x eps winner a i s from hx.le)
          hp' (by norm_num : (0:ℝ) ≤ 19/10) (by linarith : 0 ≤ x eps winner a i s)
        nlinarith)
      (by
        have hh : e*w eps winner a i j 2 ≤ |w eps winner a i j 2| := by
          calc
            _ ≤ |e*w eps winner a i j 2| := le_abs_self _
            _ = |e| * |w eps winner a i j 2| := abs_mul _ _
            _ ≤ 1*|w eps winner a i j 2| :=
              mul_le_mul_of_nonneg_right he (abs_nonneg _)
            _ = _ := one_mul _
        linarith)
    simp only [intervalIntegral.integral_zero,mul_zero,add_zero] at hb
    linarith
  rw [abs_le]
  constructor
  · have hh := hs (-1) (by norm_num)
    linarith
  · simpa only [one_mul] using hs 1 (by norm_num)

/-- A first-contact argument closes the full relation box on every horizon.
No invariant corridor or desired enclosure is an input to this theorem. -/
theorem w_global (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin 2) : |w eps winner a i j t| ≤ 2 := by
  let C : C(HorizonTime t,(Fin 2 × Fin 2) → ℝ) :=
    ⟨fun s ij ↦ (R eps winner a).state s (.inl ij),by
      apply continuous_pi
      intro ij
      exact ((continuous_apply (.inl ij)).comp (R eps winner a).state.continuous).comp
        continuous_subtype_val⟩
  have heq (s : HorizonTime t) (ij : Fin 2 × Fin 2) :
      C s ij = w eps winner a ij.1 ij.2 s := rfl
  have hz : C ⟨0,le_rfl,ht⟩ = 0 := by
    ext ij
    rw [heq,initial_w]
    rfl
  by_contra hbad
  have hex : ∃ s, 2 ≤ ‖C s‖ := by
    refine ⟨⟨t,ht,le_rfl⟩,?_⟩
    exact (le_of_not_ge hbad).trans
      (by simpa only [heq,Real.norm_eq_abs] using norm_le_pi_norm (C ⟨t,ht,le_rfl⟩) (i,j))
  obtain ⟨T,hTpos,hTeq,hprefix⟩ := continuousPath_first_exit ht C
    (by rw [hz,norm_zero]; norm_num) hex
  have hW : ∀ s ∈ Icc 0 (T:ℝ), ∀ i j, |w eps winner a i j s| ≤ 2 := by
    intro s hs k l
    let ss : HorizonTime t := ⟨s,hs.1,hs.2.trans T.property.2⟩
    have hh := hprefix ss hs.2
    have hcoord : |w eps winner a k l s| ≤ ‖C ss‖ := by
      simpa only [heq,Real.norm_eq_abs] using norm_le_pi_norm (C ss) (k,l)
    exact hcoord.trans hh
  have hstrict : ‖C T‖ < 2 := by
    have hall : ∀ ij, ‖C T ij‖ ≤ (19/10:ℝ) := by
      intro ij
      rw [Real.norm_eq_abs,heq]
      by_cases hlate : 2 ≤ (T:ℝ)
      · exact late_bound eps winner a ha hlate hW ij.1 ij.2
      · have hh := early_bound eps winner a ha T.property.1 le_rfl hW ij.1 ij.2
        have hhT : (T:ℝ) ≤ 2 := (not_le.mp hlate).le
        linarith
    exact ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr hall).trans_lt (by norm_num)
  exact (ne_of_lt hstrict) hTeq

theorem saturated (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    {t : ℝ} (ht : 2 ≤ t) (i : Fin 2) : cap (r eps winner a i t) = 1/10 := by
  apply cap_plateau
  exact (mature_activity eps winner a ha ht le_rfl
    (fun s hs k l ↦ w_global eps winner a ha hs.1 k l) i).2.le

end
end MindFormal.A695LearningValue.Neutral
