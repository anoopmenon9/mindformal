import MindFormal.Example.Overlap.ProgramIntegral
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Close the artificial W=4 first exit for the prescribed training,
starting from the actual zero bank. III and native records are unrestricted. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set
attribute [local instance] Classical.propDecidable

theorem writing_from_blank (X : PhysicalGlobalData 18 1 Unit Unit)
    (hx0 : X.state 0 = 0) {t : ℝ} (ht : 0 ≤ t) (l : Fin 324) :
    mindRelation (X.state t) (receiver l) (sender l) = writingIntegral X l 0 t+
      X.driver t.toNNReal (.inl (receiver l,sender l)) := by
  have hh := physicalGlobal_increment X (.inl (receiver l,sender l)) rfl le_rfl ht
  rw [hx0] at hh
  simpa only [mindRelation,writingIntegral,Pi.zero_apply,sub_zero,Real.toNNReal_zero,X.driver_zero] using hh

theorem training_error_given_box (X : PhysicalGlobalData 18 1 Unit Unit)
    (hd : X.data = (mind noise).drift) (hx0 : X.state 0 = 0) (B : Bank)
    {T t : ℝ} (hξ : DriverBound X T) (htT : trainEnd B ≤ T)
    (ht : t ∈ Icc 0 (trainEnd B))
    (hbox : ∀ u ∈ Icc 0 t, teachingBox (X.state u))
    (hin : ∀ u ∈ Ioc 0 t, X.input u = calendarInput (training B) u) (l : Fin 324) :
    |mindRelation (X.state t) (receiver l) (sender l)-partialBank B B.edges t l| ≤ trainingError := by
  have hi := program_integral_error X hd B B.edges l hξ le_rfl ht.1 (ht.2.trans htT) hbox
    (fun u hu ↦ by simpa only [sub_zero,program,training] using hin u hu)
  simp only [sub_zero] at hi
  have hξt := hξ t.toNNReal (by simpa only [Real.coe_toNNReal _ ht.1] using ht.2.trans htT)
    (.inl (receiver l,sender l))
  rw [writing_from_blank X hx0 ht.1]
  have hr : writingIntegral X l 0 t+X.driver t.toNNReal (.inl (receiver l,sender l))-
      partialBank B B.edges t l = (writingIntegral X l 0 t-partialBank B B.edges t l)+
      X.driver t.toNNReal (.inl (receiver l,sender l)) := by ring
  rw [hr]
  apply (abs_add_le _ _).trans
  apply (add_le_add hi hξt).trans
  have hmass : teachingMass B B.edges ≤ 96 := B.total_increment
  have htime : t ≤ Htr := ht.2.trans (training_duration_bounds B).2
  have hδ : 0 ≤ (d0+h0)/p := div_nonneg (add_nonneg d0_pos.le h0_pos.le) (by norm_num [p])
  have h1 := mul_le_mul_of_nonneg_right hmass hδ
  rw [← mul_div_assoc,← mul_div_assoc] at h1
  have h2 := mul_le_mul_of_nonneg_left htime (mul_nonneg m_pos.le Q_pos.le)
  dsimp [trainingError]
  nlinarith

/-- Every row of the complete learned matrix follows the partial desired
bank within the printed bound. The supplied first-exit box in the preceding
lemma is discharged here by continuity and its strict improved estimate. -/
theorem training_rows_error (X : PhysicalGlobalData 18 1 Unit Unit)
    (hd : X.data = (mind noise).drift) (hx0 : X.state 0 = 0) (B : Bank)
    {T : ℝ} (hξ : DriverBound X T) (htT : trainEnd B ≤ T)
    (hin : ∀ u ∈ Ioc 0 (trainEnd B), X.input u = calendarInput (training B) u) :
    ∀ t ∈ Icc 0 (trainEnd B), ∀ l : Fin 324,
      |mindRelation (X.state t) (receiver l) (sender l)-partialBank B B.edges t l| ≤ trainingError := by
  let H : ℝ := trainEnd B
  have hH : 0 ≤ H := (training_duration_bounds B).1.le
  let W : C(HorizonTime H, Fin 324 → ℝ) :=
    ⟨fun t l ↦ mindRelation (X.state t) (receiver l) (sender l),by
      apply continuous_pi
      intro l
      exact (continuous_apply _).comp (X.state.continuous.comp continuous_subtype_val)⟩
  have hW0 : ‖W ⟨0,le_rfl,hH⟩‖ < K := by
    have he : W ⟨0,le_rfl,hH⟩ = 0 := by
      funext l
      change mindRelation (X.state 0) (receiver l) (sender l) = 0
      rw [hx0]
      rfl
    rw [he,norm_zero]
    norm_num [K]
  have hmake (t : HorizonTime H)
      (hp : ∀ u : HorizonTime H, u ≤ t → ‖W u‖ ≤ K) :
      ∀ u ∈ Icc (0 : ℝ) t, teachingBox (X.state u) := by
    intro u hu
    have huH : u ∈ Icc 0 H := ⟨hu.1,hu.2.trans t.property.2⟩
    have hunit := activity_trace_unit_box X hd hx0 hξ ⟨hu.1,huH.2.trans htT⟩
    refine ⟨(X.realPath u).property,hunit.1,hunit.2,fun i j ↦ ?_⟩
    let v : HorizonTime H := ⟨u,huH⟩
    have hb := (norm_le_pi_norm (W v) (edgeIndex i j)).trans (hp v hu.2)
    simpa only [W,ContinuousMap.coe_mk,Real.norm_eq_abs,(edge_decode i j).1,
      (edge_decode i j).2] using hb
  have hstrict : ∀ t : HorizonTime H, ‖W t‖ < K := by
    by_contra hex
    push Not at hex
    obtain ⟨t,_hpos,hcontact,hpre⟩ := continuousPath_first_exit hH W hW0 hex
    have herror := training_error_given_box X hd hx0 B hξ htT t.property (hmake t hpre)
      (fun u hu ↦ hin u ⟨hu.1,hu.2.trans t.property.2⟩)
    have hnorm : ‖W t‖ ≤ 2+trainingError := by
      have hE : 0 ≤ trainingError := by
        have := m_pos; have := Q_pos; have := Htr_pos; have := d0_pos; have := h0_pos; have := bN_pos
        dsimp [trainingError,p]
        positivity
      apply (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ 2+trainingError)).mpr
      intro l
      have he := herror l
      have hpart := partial_bank_capped B B.edges B.edges_nodup t l
      have hb := (abs_sub_le (mindRelation (X.state t) (receiver l) (sender l))
        (partialBank B B.edges t l) 0)
      simp only [sub_zero] at hb
      rw [abs_of_nonneg hpart.1] at hb
      change |mindRelation (X.state t) (receiver l) (sender l)| ≤ 2+trainingError
      linarith [hpart.2]
    have hsmall : 2+trainingError < K := by
      have hh := training_error_small
      have hg := gamma_bounds.2.1
      norm_num [K] at *
      linarith
    linarith
  intro t ht l
  let v : HorizonTime H := ⟨t,ht⟩
  exact training_error_given_box X hd hx0 B hξ htT ht
    (hmake v (fun u _ ↦ (hstrict u).le))
    (fun u hu ↦ hin u ⟨hu.1,hu.2.trans ht.2⟩) l

end
end MindFormal.OverlapSource
